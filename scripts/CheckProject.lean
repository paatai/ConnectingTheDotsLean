import ConnectingTheDots

/-!
Run with `lake env lean scripts/CheckProject.lean` after `lake build`.

Checks every constant in the `ConnectingTheDots` namespace: none may be an `axiom`, and none may
depend on `sorryAx`.  Prints the number of constants checked.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut axiomsFound : Array Name := #[]
  let mut sorryUsers : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (`ConnectingTheDots).isPrefixOf name then
      count := count + 1
      if info matches .axiomInfo _ then
        axiomsFound := axiomsFound.push name
      let axs ← liftCoreM (collectAxioms name)
      if axs.contains ``sorryAx then
        sorryUsers := sorryUsers.push name
  logInfo m!"checked {count} constants in namespace ConnectingTheDots"
  logInfo m!"axioms declared in the project: {axiomsFound}"
  logInfo m!"constants depending on sorryAx: {sorryUsers}"
