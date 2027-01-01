import ScienceOfReality.PathC
import ScienceOfReality.Duality
import ScienceOfReality.Witnesses
import ScienceOfReality.Decomposition
import ScienceOfReality.Dynamic
import ScienceOfReality.Agents
import ScienceOfReality.Simulation
import ScienceOfReality.TwoRotations
import ScienceOfReality.EnvironmentCheck

/-!
# Axiom audit

The build fails if any theorem in the `ScienceOfReality` namespace depends on `sorry` or on any
axiom beyond Lean's three standard ones.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`ScienceOfReality).isPrefixOf modName then
      for name in data.constNames do
        let bad := (← liftCoreM (collectAxioms name)).filter (!allowed.contains ·)
        unless bad.isEmpty do throwError "{name} depends on {bad}"
        if let some (.thmInfo _) := env.find? name then
          unless name.isInternal do count := count + 1
  if count < 40 then throwError "audit saw only {count} theorems"
  logInfo m!"axiom audit passed: {count} theorems"
