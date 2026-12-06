import ConnectingTheDots

/-!
Run with `lake env lean scripts/CheckProject.lean` after `lake build`.

Checks every constant in the `ConnectingTheDots` namespace. Exits with an error if any constant
is an `axiom`, depends on `sorryAx` (`sorry` or `admit`), or depends on any axiom other than
`propext`, `Classical.choice` and `Quot.sound`. The last case includes `Lean.ofReduceBool`,
which is what `native_decide` adds. Prints the number of constants checked.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut axiomsFound : Array Name := #[]
  let mut sorryUsers : Array Name := #[]
  let mut otherUsers : Array Name := #[]
  let mut badAxioms : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (`ConnectingTheDots).isPrefixOf name then
      count := count + 1
      if info matches .axiomInfo _ then
        axiomsFound := axiomsFound.push name
      let axs ← liftCoreM (collectAxioms name)
      if axs.contains ``sorryAx then
        sorryUsers := sorryUsers.push name
      let unexpected := axs.filter fun ax =>
        ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound && ax != ``sorryAx
      if !unexpected.isEmpty then
        otherUsers := otherUsers.push name
        for ax in unexpected do
          if !badAxioms.contains ax then
            badAxioms := badAxioms.push ax
  logInfo m!"checked {count} constants in namespace ConnectingTheDots"
  logInfo m!"axioms declared in the project: {axiomsFound}"
  logInfo m!"constants depending on sorryAx: {sorryUsers}"
  logInfo m!"nonstandard axioms: {badAxioms}"
  if count == 0 then
    throwError "no constants found in namespace ConnectingTheDots"
  if !axiomsFound.isEmpty then
    throwError m!"project declares axioms: {axiomsFound}"
  if !sorryUsers.isEmpty then
    throwError m!"constants depending on sorryAx: {sorryUsers}"
  if !badAxioms.isEmpty then
    throwError m!"constants depend on nonstandard axioms {badAxioms}: {otherUsers}"
