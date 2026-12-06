import ConnectingTheDots.Defs

/-!
# Elementary facts about zero sets and `D(n)`
-/

open MvPolynomial Set Filter Topology

namespace ConnectingTheDots

lemma mem_zeroSet {P : Poly} {z : Plane} : z ∈ zeroSet P ↔ eval z P = 0 := Iff.rfl

lemma isClosed_zeroSet (P : Poly) : IsClosed (zeroSet P) :=
  isClosed_eq (MvPolynomial.continuous_eval P) continuous_const

lemma zeroSet_mul (P Q : Poly) : zeroSet (P * Q) = zeroSet P ∪ zeroSet Q := by
  ext z; simp [zeroSet, mul_eq_zero]

lemma zeroSet_C_mul {c : ℝ} (hc : c ≠ 0) (P : Poly) : zeroSet (C c * P) = zeroSet P := by
  ext z; simp [zeroSet, hc]

lemma zeroSet_neg (P : Poly) : zeroSet (-P) = zeroSet P := by
  ext z; simp [zeroSet]

/-- Characterisation of `OnOneComponent` through connected subsets of the zero set. -/
lemma onOneComponent_iff {P : Poly} {S : Set Plane} :
    OnOneComponent P S ↔ ∃ K, IsConnected K ∧ K ⊆ zeroSet P ∧ S ⊆ K := by
  constructor
  · rintro ⟨x, hx, hS⟩
    exact ⟨connectedComponentIn (zeroSet P) x, isConnected_connectedComponentIn_iff.mpr hx,
      connectedComponentIn_subset _ _, hS⟩
  · rintro ⟨K, hK, hKZ, hSK⟩
    obtain ⟨x, hx⟩ := hK.nonempty
    exact ⟨x, hKZ hx, hSK.trans (hK.isPreconnected.subset_connectedComponentIn hx hKZ)⟩

lemma onOneComponent_of_isPreconnected {P : Poly} {S K : Set Plane} (hS : S.Nonempty)
    (hK : IsPreconnected K) (hKZ : K ⊆ zeroSet P) (hSK : S ⊆ K) : OnOneComponent P S :=
  onOneComponent_iff.mpr ⟨K, ⟨hS.mono hSK, hK⟩, hKZ, hSK⟩

lemma mem_admissibleDegrees_mono {n D₁ D₂ : ℕ} (h : D₁ ∈ AdmissibleDegrees n) (hle : D₁ ≤ D₂) :
    D₂ ∈ AdmissibleDegrees n := fun S hS => by
  obtain ⟨P, hP0, hPd, hP⟩ := h S hS
  exact ⟨P, hP0, hPd.trans hle, hP⟩

lemma D_le {n D' : ℕ} (h : D' ∈ AdmissibleDegrees n) : D n ≤ D' := Nat.sInf_le h

lemma le_D {n d : ℕ} (hne : (AdmissibleDegrees n).Nonempty)
    (h : ∀ D' ∈ AdmissibleDegrees n, d ≤ D') : d ≤ D n :=
  le_csInf hne h

/-- A finite union of preconnected sets sharing a common point is preconnected. -/
lemma isPreconnected_finset_biUnion_of_mem {ι : Type*} (t : Finset ι) (f : ι → Set Plane)
    (x : Plane) (h1 : ∀ i ∈ t, x ∈ f i) (h2 : ∀ i ∈ t, IsPreconnected (f i)) :
    IsPreconnected (⋃ i ∈ t, f i) := by
  have : (⋃ i ∈ t, f i) = ⋃₀ (f '' (t : Set ι)) := by
    rw [sUnion_image]; simp
  rw [this]
  exact isPreconnected_sUnion x _ (by rintro s ⟨i, hi, rfl⟩; exact h1 i hi)
    (by rintro s ⟨i, hi, rfl⟩; exact h2 i hi)

/-! ### Lines -/

/-- A polynomial of degree at most one vanishing on the line through `a` and `b`. -/
noncomputable def linePoly (a b : Plane) : Poly :=
  C (b 1 - a 1) * (X 0 - C (a 0)) - C (b 0 - a 0) * (X 1 - C (a 1))

lemma eval_linePoly (a b z : Plane) :
    eval z (linePoly a b) = (b 1 - a 1) * (z 0 - a 0) - (b 0 - a 0) * (z 1 - a 1) := by
  simp [linePoly]

lemma linePoly_ne_zero {a b : Plane} (h : a ≠ b) : linePoly a b ≠ 0 := by
  intro h0
  set z : Plane := fun i => if i = 0 then a 0 - (b 1 - a 1) else a 1 + (b 0 - a 0) with hz
  have h1 : eval z (linePoly a b) = 0 := by rw [h0]; simp
  rw [eval_linePoly] at h1
  simp only [hz, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false] at h1
  have hsq : (b 1 - a 1) ^ 2 + (b 0 - a 0) ^ 2 = 0 := by linarith
  have h0' : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 1 - a 1), sq_nonneg (b 0 - a 0)]
  have h1' : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 1 - a 1), sq_nonneg (b 0 - a 0)]
  apply h
  funext i
  fin_cases i <;> simp <;> linarith

lemma totalDegree_linePoly_le (a b : Plane) : (linePoly a b).totalDegree ≤ 1 := by
  unfold linePoly
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))

lemma segment_subset_zeroSet_linePoly (a b : Plane) : segment ℝ a b ⊆ zeroSet (linePoly a b) := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_zeroSet, eval_linePoly]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : s = 1 - t := by linarith
  subst this
  ring

/-- Trivial construction: lines through every point of `S` and a common auxiliary point.
The union of the segments is a connected subset of the zero set of a nonzero polynomial of degree
at most `|S|`. -/
lemma exists_poly_lines (S : Finset Plane) :
    ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ S.card ∧
      ∃ K : Set Plane, IsPreconnected K ∧ (S : Set Plane) ⊆ K ∧ K ⊆ zeroSet P := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset S
  refine ⟨∏ p ∈ S, linePoly c p, ?_, ?_, ⋃ p ∈ S, segment ℝ c p, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact linePoly_ne_zero (fun h => hc (h ▸ hp))
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ p ∈ S, (linePoly c p).totalDegree ≤ ∑ _p ∈ S, 1 :=
          Finset.sum_le_sum fun p _ => totalDegree_linePoly_le c p
      _ = S.card := by simp
  · exact isPreconnected_finset_biUnion_of_mem S _ c (fun p _ => left_mem_segment ℝ c p)
      (fun p _ => (convex_segment c p).isPreconnected)
  · intro p hp
    exact mem_biUnion hp (right_mem_segment ℝ c p)
  · intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [mem_zeroSet, eval_prod]
    exact Finset.prod_eq_zero hp (segment_subset_zeroSet_linePoly c p hz)

lemma mem_admissibleDegrees_self {n : ℕ} (hn : 1 ≤ n) : n ∈ AdmissibleDegrees n := by
  intro S hS
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := exists_poly_lines S
  have hSne : (S : Set Plane).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]; omega
  exact ⟨P, hP0, hS ▸ hPd, onOneComponent_of_isPreconnected hSne hK hKZ hSK⟩

lemma one_mem_admissibleDegrees_zero : 1 ∈ AdmissibleDegrees 0 := by
  intro S hS
  refine ⟨X 0, X_ne_zero _, (totalDegree_X _).le, 0, by simp [zeroSet], ?_⟩
  rw [Finset.card_eq_zero] at hS
  subst hS
  simp

lemma admissibleDegrees_nonempty (n : ℕ) : (AdmissibleDegrees n).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_mem_admissibleDegrees_zero⟩
  · exact ⟨n, mem_admissibleDegrees_self hn⟩

/-- `D(n) ≤ n` for `n ≥ 1`. -/
lemma D_le_self {n : ℕ} (hn : 1 ≤ n) : D n ≤ n := D_le (mem_admissibleDegrees_self hn)

lemma D_zero_le : D 0 ≤ 1 := D_le one_mem_admissibleDegrees_zero

/-- The defining property of `D(n)`. -/
lemma D_spec (n : ℕ) : D n ∈ AdmissibleDegrees n := Nat.sInf_mem (admissibleDegrees_nonempty n)

/-- To bound `D(n)` from above it suffices to treat every `n`-point set with a connected set. -/
lemma D_le_of_forall {n D' : ℕ} (hn : 1 ≤ n)
    (h : ∀ S : Finset Plane, S.card = n → ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D' ∧
      ∃ K : Set Plane, IsPreconnected K ∧ (S : Set Plane) ⊆ K ∧ K ⊆ zeroSet P) :
    D n ≤ D' := by
  apply D_le
  intro S hS
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := h S hS
  have hSne : (S : Set Plane).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]; omega
  exact ⟨P, hP0, hPd, onOneComponent_of_isPreconnected hSne hK hKZ hSK⟩

end ConnectingTheDots
