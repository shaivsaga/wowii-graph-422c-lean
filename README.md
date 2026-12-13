# Formalization of Zixuan He's counterexample to WOWII Conjecture 422c

This repository provides a compact, self-contained Lean 4 / Mathlib formalization of **Zixuan He's 162-vertex algebraic counterexample** ([doi:10.5281/zenodo.24670208](https://doi.org/10.5281/zenodo.24670208), cited in `FormalConjectures/WrittenOnTheWallII/GraphConjecture422c.lean`), proving `WrittenOnTheWallII.GraphConjecture422c.conjecture422c`.

In this 162-vertex complete join of two $K_9$ cliques with 8 pendant leaves on each clique vertex, every vertex has degree $82$ or $97$, so the low-degree set $A$ is empty, $\alpha(G[A]) + 2 \lfloor \Delta(G[V \setminus A]) / 3 \rfloor \le 64$, and every independent dominating set has size at least $65$.

## Formalized declarations

| Kind | Declaration |
| --- | --- |
| Theorem | `WrittenOnTheWallII.GraphConjecture422c.conjecture422c` |
| Definitions | `SimpleGraph.IsDominating`, `SimpleGraph.IsIndepDominating`, `SimpleGraph.indepDominationNumber` |

## Verification

Run `./verify.sh` at root (`v4.33.1`) or inside `palomar/` (`v4.35.0`) after `lake exe cache get`. Licensed under the Apache License, Version 2.0.
