import ConnectingTheDots.Poly

/-!
# The space `𝒱_d` of polynomials of total degree at most `d`

`Vd d` is Mathlib's `restrictTotalDegree (Fin 2) ℝ d`.  We show that it is finite dimensional
with `finrank ℝ (Vd d) = (d+1)(d+2)/2 = binom(d+2, 2)`.
-/

open MvPolynomial Set Finset

namespace ConnectingTheDots

/-- `𝒱_d`: real polynomials in two variables of total degree at most `d`. -/
noncomputable abbrev Vd (d : ℕ) : Submodule ℝ Poly := restrictTotalDegree (Fin 2) ℝ d

lemma mem_Vd {d : ℕ} {P : Poly} : P ∈ Vd d ↔ P.totalDegree ≤ d := mem_restrictTotalDegree _ _ _

/-- Exponent pairs `(a, b)` with `a + b ≤ d`. -/
def triangle (d : ℕ) : Finset (ℕ × ℕ) := (Finset.range (d + 1)).biUnion fun s => antidiagonal s

lemma mem_triangle {d : ℕ} {p : ℕ × ℕ} : p ∈ triangle d ↔ p.1 + p.2 ≤ d := by
  simp [triangle]

lemma card_triangle_mul_two (d : ℕ) : (triangle d).card * 2 = (d + 1) * (d + 2) := by
  rw [triangle, card_biUnion]
  · simp only [Finset.Nat.card_antidiagonal]
    rw [Finset.sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul,
      sum_range_id_mul_two]
    simp only [Nat.add_sub_cancel]
    ring
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpa hpb
    exact hab (hpa.symm.trans hpb)

lemma card_triangle (d : ℕ) : (triangle d).card = (d + 1) * (d + 2) / 2 := by
  have := card_triangle_mul_two d
  omega

/-- Exponents of monomials in two variables, identified with pairs of naturals. -/
noncomputable def expEquiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ := Finsupp.equivFunOnFinite.trans (piFinTwoEquiv fun _ => ℕ)

lemma expEquiv_apply (n : Fin 2 →₀ ℕ) : expEquiv n = (n 0, n 1) := rfl

lemma sum_exp (n : Fin 2 →₀ ℕ) : (n.sum fun _ e => e) = n 0 + n 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

/-- The exponent set of `𝒱_d` is in bijection with `triangle d`. -/
noncomputable def expSetEquiv (d : ℕ) :
    {n : Fin 2 →₀ ℕ // (n.sum fun _ e => e) ≤ d} ≃ {p : ℕ × ℕ // p ∈ triangle d} :=
  expEquiv.subtypeEquiv fun n => by rw [sum_exp, mem_triangle, expEquiv_apply]

instance (d : ℕ) : Finite ↥{n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d} :=
  Finite.of_equiv _ (expSetEquiv d).symm

instance (d : ℕ) : FiniteDimensional ℝ (Vd d) :=
  Module.Finite.of_basis (basisRestrictSupport ℝ {n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d})

/-- `dim 𝒱_d = (d+1)(d+2)/2`. -/
theorem finrank_Vd (d : ℕ) : Module.finrank ℝ (Vd d) = (d + 1) * (d + 2) / 2 := by
  change Module.finrank ℝ (restrictSupport ℝ {n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d}) = _
  rw [Module.finrank_eq_nat_card_basis
    (basisRestrictSupport ℝ {n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d}), ← card_triangle,
    ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (expSetEquiv d)

/-- `N_d = dim 𝒱_d = binom(d+2,2)`. -/
def Nd (d : ℕ) : ℕ := (d + 1) * (d + 2) / 2

/-- `k_d = N_d - 1 = d(d+3)/2`. -/
def kd (d : ℕ) : ℕ := Nd d - 1

lemma Nd_mul_two (d : ℕ) : Nd d * 2 = (d + 1) * (d + 2) := by
  have := card_triangle_mul_two d
  rw [card_triangle] at this
  exact this

lemma kd_mul_two (d : ℕ) : kd d * 2 = d * (d + 3) := by
  have h := Nd_mul_two d
  unfold kd
  have hpos : 1 ≤ Nd d := by nlinarith
  zify [hpos] at h ⊢
  linarith

lemma kd_add_one (d : ℕ) : kd d + 1 = Nd d := by
  have h := Nd_mul_two d
  have hpos : 1 ≤ Nd d := by nlinarith
  unfold kd; omega

lemma finrank_Vd_eq_Nd (d : ℕ) : Module.finrank ℝ (Vd d) = Nd d := finrank_Vd d

lemma Nd_eq_choose (d : ℕ) : Nd d = (d + 2).choose 2 := by
  rw [Nat.choose_two_right]
  unfold Nd
  congr 1
  rw [show d + 2 - 1 = d + 1 by omega]
  ring

end ConnectingTheDots
