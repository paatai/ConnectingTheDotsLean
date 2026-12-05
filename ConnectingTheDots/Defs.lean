module

public import Mathlib

/-!
# Basic definitions

We model the Euclidean plane `ℝ²` as `Fin 2 → ℝ`.  The product topology on this type is the
Euclidean topology, so connected components below are the usual (Euclidean) ones.
Real polynomials in two variables are `MvPolynomial (Fin 2) ℝ`, with `x = X 0`, `y = X 1`,
and "degree" always means `MvPolynomial.totalDegree`.

* `zeroSet P` is the real affine zero set `Z(P) = {z ∈ ℝ² | P(z) = 0}`.
* `OnOneComponent P S` says that `S` lies in a single connected component of `Z(P)`.
* `D n` is the least `D` such that every set of `n` points of `ℝ²` lies in a single connected
  component of `Z(P)` for some nonzero `P` of total degree at most `D`.
-/

@[expose] public section

open MvPolynomial Set

namespace ConnectingTheDots

/-- The Euclidean plane `ℝ²`, modelled as `Fin 2 → ℝ` (product topology = Euclidean topology). -/
abbrev Plane := Fin 2 → ℝ

/-- Real polynomials in the two variables `x = X 0` and `y = X 1`. -/
abbrev Poly := MvPolynomial (Fin 2) ℝ

/-- The real affine zero set `Z(P) = {z ∈ ℝ² | P(z) = 0}`. -/
def zeroSet (P : Poly) : Set Plane := {z | eval z P = 0}

/-- `S` lies in a single connected component of the zero set `Z(P)`: there is a point `x ∈ Z(P)`
whose connected component in `Z(P)` contains `S`. -/
def OnOneComponent (P : Poly) (S : Set Plane) : Prop :=
  ∃ x ∈ zeroSet P, S ⊆ connectedComponentIn (zeroSet P) x

/-- The set of degrees `D` such that every `n`-point subset of `ℝ²` lies in a single connected
component of `Z(P)` for some nonzero `P` with `totalDegree P ≤ D`. -/
def AdmissibleDegrees (n : ℕ) : Set ℕ :=
  {D | ∀ S : Finset Plane, S.card = n →
      ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D ∧ OnOneComponent P S}

/-- `D(n)`: the least integer `D` such that every set of `n` points in `ℝ²` lies in a single
connected component of `Z(P)` for some nonzero `P ∈ ℝ[x,y]` of total degree at most `D`
(reducible `P` allowed).  The set `AdmissibleDegrees n` is nonempty (`admissibleDegrees_nonempty`),
so this infimum is a minimum. -/
noncomputable def D (n : ℕ) : ℕ := sInf (AdmissibleDegrees n)

end ConnectingTheDots

end
