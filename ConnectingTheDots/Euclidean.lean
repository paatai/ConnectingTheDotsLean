import ConnectingTheDots.Main

/-!
# The definition of `D(n)` does not depend on the model of the plane

The main development models `ℝ²` as `Fin 2 → ℝ` (product topology, sup norm).  Here we define the
same quantity on Mathlib's Euclidean plane `EuclideanSpace ℝ (Fin 2)` (Euclidean norm) and show
that it coincides with `D n` (`DE_eq_D`): the coordinate identification is a homeomorphism, and
homeomorphisms map connected components to connected components.
-/

open MvPolynomial Set

namespace ConnectingTheDots

/-- The Euclidean plane `ℝ²` with the Euclidean norm. -/
abbrev EPlane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate identification `EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ)`. -/
noncomputable def toPlane : EPlane ≃ₜ Plane := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph

/-- The real affine zero set in the Euclidean plane. -/
def zeroSetE (P : Poly) : Set EPlane := {z | eval (toPlane z) P = 0}

/-- `S` lies in a single connected component of `zeroSetE P`. -/
def OnOneComponentE (P : Poly) (S : Set EPlane) : Prop :=
  ∃ x ∈ zeroSetE P, S ⊆ connectedComponentIn (zeroSetE P) x

/-- `D(n)` defined with the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def DE (n : ℕ) : ℕ :=
  sInf {D | ∀ S : Finset EPlane, S.card = n →
    ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D ∧ OnOneComponentE P S}

lemma zeroSetE_eq (P : Poly) : zeroSetE P = toPlane.symm '' zeroSet P := by
  rw [Homeomorph.image_symm]
  rfl

lemma onOneComponentE_image_iff (P : Poly) (S : Set Plane) :
    OnOneComponentE P (toPlane.symm '' S) ↔ OnOneComponent P S := by
  constructor
  · rintro ⟨x', hx', hS⟩
    refine ⟨toPlane x', hx', ?_⟩
    have himg := toPlane.image_connectedComponentIn hx'
    have hZ : toPlane '' zeroSetE P = zeroSet P := by
      rw [zeroSetE_eq, ← Set.image_comp, Homeomorph.self_comp_symm, Set.image_id]
    rw [hZ] at himg
    rw [← himg]
    intro s hs
    refine ⟨toPlane.symm s, hS ⟨s, hs, rfl⟩, by simp⟩
  · rintro ⟨x, hx, hS⟩
    refine ⟨toPlane.symm x, ?_, ?_⟩
    · rw [zeroSetE_eq]; exact ⟨x, hx, rfl⟩
    · have himg := toPlane.symm.image_connectedComponentIn hx
      rw [zeroSetE_eq, ← himg]
      exact Set.image_mono hS

/-- `D(n)` is the same whether `ℝ²` is modelled as `Fin 2 → ℝ` or as
`EuclideanSpace ℝ (Fin 2)`. -/
theorem DE_eq_D (n : ℕ) : DE n = D n := by
  unfold DE D
  congr 1
  ext D'
  constructor
  · intro h S hS
    have hS' : (S.map toPlane.symm.toEquiv.toEmbedding).card = n := by rw [Finset.card_map, hS]
    obtain ⟨P, hP0, hPd, hP⟩ := h _ hS'
    refine ⟨P, hP0, hPd, ?_⟩
    rw [Finset.coe_map] at hP
    exact (onOneComponentE_image_iff P S).mp hP
  · intro h S hS
    set T : Finset Plane := S.map toPlane.toEquiv.toEmbedding with hT
    have hTcard : T.card = n := by rw [hT, Finset.card_map, hS]
    obtain ⟨P, hP0, hPd, hP⟩ := h T hTcard
    refine ⟨P, hP0, hPd, ?_⟩
    have hST : (S : Set EPlane) = toPlane.symm '' (T : Set Plane) := by
      rw [hT, Finset.coe_map, ← Set.image_comp]
      simp
    rw [hST]
    exact (onOneComponentE_image_iff P T).mpr hP

end ConnectingTheDots
