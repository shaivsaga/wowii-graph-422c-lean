"""Verify standalone package integrity, axiom cleanliness, pp.all parity, and Comparator kernels."""
from pathlib import Path
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import tomllib

root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/verification").resolve()
out.mkdir(parents=True, exist_ok=True)
if any(out.iterdir()):
    raise SystemExit("Choose an empty receipt directory.")

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
modules = ("Challenge", "Solution")
standard = ["propext", "Classical.choice", "Quot.sound"]
kernels = {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}
if (cfg["challenge_module"], cfg["solution_module"]) != modules:
    raise SystemExit("Unexpected Comparator modules")
expected_keys = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
}
if set(cfg) != expected_keys:
    raise SystemExit(f"Unexpected Comparator fields: {sorted(cfg)}")
if cfg["permitted_axioms"] != standard:
    raise SystemExit("Unexpected Comparator axiom allowlist")

names = list(cfg["theorem_names"]) + list(cfg.get("definition_names", []))
if not cfg["theorem_names"] or not all(
    re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:[.][A-Za-z_][A-Za-z0-9_']*)*", n) for n in names
):
    raise SystemExit("Invalid verification targets")

ch_text = Path("Challenge.lean").read_text(encoding="utf-8")
ch_imports = re.findall(r"(?m)^(?:public |meta )?import (.*)$", ch_text)
if not ch_imports or not all(imp == "Mathlib" or imp.startswith("Mathlib.") for imp in ch_imports):
    raise SystemExit(f"Challenge.lean must import only Mathlib; got {ch_imports}")
if len(ch_text.splitlines()) >= 1000 or len(ch_text.encode("utf-8")) >= 100 * 1024:
    raise SystemExit("Challenge.lean exceeds size limits")

project = tomllib.loads(Path("lakefile.toml").read_text(encoding="utf-8"))
lib_names = [m["name"] for m in project.get("lean_lib", [])]
solution_files = [Path(f"{m}.lean") for m in lib_names if m != "Challenge"]

version = Path("lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
if version not in {"4.33.1", "4.35.0"}:
    raise SystemExit("Unexpected toolchain: " + version)

bin_dir = Path(
    os.environ.get(
        "COMPARATOR_BIN",
        str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"),
    )
).resolve(strict=True)
exporter = (
    Path(os.environ["LEAN4EXPORT"]) if version == "4.33.1" else bin_dir / "leanexport"
).resolve(strict=True)
env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", NO_COLOR="1")
judge_env = dict(env, PATH=str(bin_dir) + os.pathsep + env["PATH"])
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "ELAN_TOOLCHAIN"):
    judge_env.pop(key, None)


def sha(p: Path) -> str:
    with p.open("rb") as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
        return digest.hexdigest()


def inputs() -> dict[str, str]:
    files = [p for p in root.iterdir() if p.is_file()] + list(Path("audit").glob("*"))
    return {str(p.resolve().relative_to(root)): sha(p) for p in sorted(files) if p.is_file()}


initial = inputs()
for p in solution_files:
    text = p.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler)\b", text):
        raise SystemExit("Disallowed construct in " + p.name)
if re.search(r"(?m)^.*import .*Challenge\b", Path("Solution.lean").read_text(encoding="utf-8")):
    raise SystemExit("Solution.lean must not import Challenge")
(out / "inputs.json").write_text(json.dumps(initial, sort_keys=True, indent=2) + "\n", encoding="utf-8")

sensitive = re.compile(
    r"(?i)bearer\s|authorization\s*[:=]|cookie\s*:|password\s*[:=]|"
    r"[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}|[?&](?:sig|token|key|secret)=|"
    r"(?:gh[pousr]_|github_pat_|sk-)[\w-]{8,}|/subscriptions/|https?://\S*[@?]"
)


def record(message: str) -> None:
    stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    print(stamp, message, flush=True)
    with (out / "status.txt").open("a", encoding="utf-8") as f:
        print(stamp, message, file=f)


def run(log: str, *args: str, judge: bool = False, binary_output=None) -> str:
    record("start " + log)
    target = out / log
    begin = time.monotonic()
    with target.open("wb") as f:
        with subprocess.Popen(
            args,
            env=judge_env if judge else env,
            stdout=subprocess.PIPE if binary_output is None else binary_output,
            stderr=subprocess.STDOUT if binary_output is None else subprocess.PIPE,
        ) as proc:
            stream = proc.stdout if binary_output is None else proc.stderr
            assert stream is not None
            for line in stream:
                if sensitive.search(line.decode("utf-8", "replace")):
                    line = b"[sensitive diagnostic withheld]\n"
                f.write(line)
            rc = proc.wait()
    record(f"{log} exit={rc} elapsed={time.monotonic() - begin:.2f}s")
    text = target.read_text(errors="replace")
    if rc:
        print(text[-16000:], flush=True)
        raise SystemExit(rc)
    if "[sensitive diagnostic withheld]" in text and log.endswith(".pp.all"):
        raise SystemExit("Incomplete statement dump")
    return text


if ("version " + version) not in run("lean-version.txt", "lean", "--version"):
    raise SystemExit("Project toolchain mismatch")
if "4.35.0" not in run("judge-version.txt", str(bin_dir / "lean"), "--version", judge=True):
    raise SystemExit("Use the v4.35.0 Comparator")

for module in modules:
    log = run(module + ".build.log", "lake", "build", module)
    if module == "Solution":
        if re.search(r"(?i)\bwarning:|declaration uses", log):
            print(log[-8000:], flush=True)
            raise SystemExit("Solution build emitted warnings or sorry diagnostics")

axioms: dict[str, dict[str, list[str]]] = {"Solution": {}}
raw_sol = run("Solution.axioms.txt", "lake", "env", "lean", "audit/SolutionAxioms.lean")
for name in names:
    match = re.search(
        "'" + re.escape(name) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        raw_sol,
    )
    if not match:
        raise SystemExit("Missing axiom report for " + name)
    used = [x.strip() for x in (match.group(1) or "").split(",") if x.strip()]
    if not set(used) <= set(standard):
        raise SystemExit("Unexpected axiom for " + name)
    axioms["Solution"][name] = used

if cfg.get("definition_names"):
    axioms["ChallengeDefs"] = {}
    raw_ch = run("ChallengeDefs.axioms.txt", "lake", "env", "lean", "audit/ChallengeDefAxioms.lean")
    for name in cfg["definition_names"]:
        match = re.search(
            "'" + re.escape(name) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            raw_ch,
        )
        if not match:
            raise SystemExit("Missing Challenge definition axiom report for " + name)
        used = [x.strip() for x in (match.group(1) or "").split(",") if x.strip()]
        if not set(used) <= set(standard):
            raise SystemExit("Unexpected axiom in Challenge definition " + name)
        axioms["ChallengeDefs"][name] = used

(out / "axioms.json").write_text(json.dumps(axioms, indent=2) + "\n", encoding="utf-8")

dumps: dict[str, list[str]] = {}
for module in ("Reference", *modules):
    path = "audit/" + module + ("" if module == "Reference" else "Type") + ".lean"
    data = run(module + ".pp.all", "lake", "env", "lean", path)
    if not all(n + " : " in data for n in names):
        raise SystemExit("Missing name in " + module + " statement dump")
    dumps[module] = data.splitlines(keepends=True)

diff = "".join(
    line
    for m in modules
    for line in difflib.unified_diff(dumps["Reference"], dumps[m], "Reference", m)
)
(out / "pp.all.diff").write_text(diff, encoding="utf-8")
if diff:
    print(diff[:4000], flush=True)
    raise SystemExit("Statement or definition mismatch")
record("Reference, Challenge and Solution agree")

targets = (
    ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
    + cfg["theorem_names"]
    + standard
    + [
        "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
        "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
        "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
        "Nat", "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam",
        "outParam",
    ]
    + cfg.get("definition_names", [])
)
evidence = {
    "targets": targets,
    "exporter_sha256": sha(exporter),
    "comparator_sha256": sha(bin_dir / "lake"),
}
with tempfile.TemporaryDirectory(prefix="verification-", dir=root / ".lake") as temp:
    exports: dict[str, str] = {}
    for module in modules:
        path = Path(temp) / (module + ".ndjson")
        with path.open("wb") as f:
            run(
                module + ".export.log",
                "lake",
                "env",
                str(exporter),
                module,
                "--",
                *targets,
                binary_output=f,
            )
        with path.open("rb") as f:
            meta = json.loads(f.readline())["meta"]
        if meta["lean"]["version"] != version or meta["format"]["version"] != "3.1.0":
            raise SystemExit("Unexpected export format or compiler")
        evidence[module] = {"sha256": sha(path), "size": path.stat().st_size, "meta": meta}
        exports[module] = str(path)
    (out / "exports.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    runtime = out / "kernel-config.json"
    runtime.write_text(json.dumps(dict(cfg, external_kernels=kernels), indent=2) + "\n", encoding="utf-8")
    args = ["--config", str(runtime)]
    if version == "4.33.1":
        args += ["--challenge-from-export", exports["Challenge"], "--solution-from-export", exports["Solution"]]
    log = run("comparator.log", str(bin_dir / "lake"), "comparator", *args, judge=True)
    for label in ("con-ron", "nanoda", "Lean default"):
        verdict = label + " kernel accepts the solution"
        if verdict not in log:
            raise SystemExit("Missing kernel acceptance for " + label)
        record(verdict)
    if "Your solution is okay!" not in log:
        raise SystemExit("Missing Comparator acceptance")

if initial != inputs():
    raise SystemExit("Input files changed during verification")
record("PASS")
