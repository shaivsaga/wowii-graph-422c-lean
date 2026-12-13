module

import Challenge
meta import Lean

set_option pp.all true

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.IsDominating
  Lean.logInfo m!"SimpleGraph.IsDominating : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.IsIndepDominating
  Lean.logInfo m!"SimpleGraph.IsIndepDominating : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfoDefn `SimpleGraph.indepDominationNumber
  Lean.logInfo m!"SimpleGraph.indepDominationNumber : {info.type} := {info.value}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo `WrittenOnTheWallII.GraphConjecture422c.conjecture422c
  Lean.logInfo m!"WrittenOnTheWallII.GraphConjecture422c.conjecture422c : {info.type}"
