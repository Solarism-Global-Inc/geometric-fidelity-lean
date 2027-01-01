import ScienceOfReality

/-! Lists every theorem of the library with its module, statement and axioms.
`written` theorems appear in the source; `generated` ones are produced by Lean from definitions
and structures. Run from the package root: `lake env lean verification/ListTheorems.lean` -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let isGenerated (n : Name) : Bool :=
    let parent := n.getPrefix
    let last := n.componentsRev.head!.toString
    last == "eq_1" || parent.componentsRev.head!.toString == "mk" ||
      (env.isProjectionFn n)
  let mut written := 0
  let mut generated := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`ScienceOfReality).isPrefixOf modName then
      for name in data.constNames.qsort (fun a b => a.toString < b.toString) do
        if let some (.thmInfo _) := env.find? name then
          unless name.isInternal do
            let axs := (← liftCoreM (collectAxioms name)).qsort (fun a b => a.toString < b.toString)
            if isGenerated name then
              generated := generated + 1
              IO.println s!"[generated] {name}  ({modName})"
            else
              written := written + 1
              let sig ← liftTermElabM (PrettyPrinter.ppSignature name)
              IO.println s!"[written] ({modName})\n{sig.fmt.pretty 100}\n  axioms: {axs.toList}\n"
  IO.println s!"written: {written}, generated: {generated}, total: {written + generated}"
