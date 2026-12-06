import ConnectingTheDots

/-!
Run with `lake env lean scripts/PrintAxioms.lean` after `lake build`.
Prints the axioms used by the main theorems; the expected output lists only
`propext`, `Classical.choice` and `Quot.sound`.
-/

open ConnectingTheDots

#print axioms theorem_II_1_1
#print axioms theorem_II_1_1_limsup
#print axioms theorem_II_1_1_limsup'
#print axioms partI_theorem
#print axioms partI_D_isLittleO
#print axioms DE_eq_D
