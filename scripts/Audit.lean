import Falconer
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := env.constants.fold (fun (names : Array Name) name info =>
    if (`Falconer).isPrefixOf name then
      match info with
      | .thmInfo _ => names.push name
      | _ => names
    else names) #[]
  if targets.isEmpty then
    throwError "No Falconer theorem found in the environment"
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  let sweep : Lean.CollectAxioms.M Unit := targets.forM Lean.CollectAxioms.collect
  let (_, audit) := (sweep.run env).run {}
  let forbidden := audit.axioms.filter fun a => !permitted.contains a
  unless forbidden.isEmpty do
    for name in targets do
      let bad := (← collectAxioms name).filter fun a => !permitted.contains a
      unless bad.isEmpty do
        throwError "{name} depends on unexpected axioms: {bad.toList}"
    throwError "Unexpected Falconer axioms: {forbidden.toList}"
  logInfo m!"Audited {targets.size} Falconer theorem declarations (including generated declarations)."
