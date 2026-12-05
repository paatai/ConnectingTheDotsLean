import ConnectingTheDots.Basic

/-!
# Polynomial calculus on the plane

* `polyDeriv P z` is the derivative of `w ↦ P(w)` at `z`, written with formal partial
  derivatives; `hasFDerivAt_eval` identifies it with the Fréchet derivative.
* `totalDegree_pderiv_le`: formal partial derivatives do not increase the total degree.
* `eq_zero_of_eval_eq_zero_on_open`: a polynomial vanishing on a nonempty open set is zero
  (via Mathlib's combinatorial Nullstellensatz).
* `exists_eq_C_mul_of_wronskian`: if `Q₂ ∇Q₁ = Q₁ ∇Q₂` and `Q₂ ≠ 0`, then `Q₁ ∈ ℝ ⋅ Q₂`.
-/

open MvPolynomial Set Filter Topology

namespace ConnectingTheDots

/-- The gradient of `P` at `z`, computed with formal partial derivatives. -/
noncomputable def grad (P : Poly) (z : Plane) : Plane := fun i => eval z (pderiv i P)

/-- The derivative of polynomial evaluation at `z`, written with formal partial derivatives. -/
noncomputable def polyDeriv (P : Poly) (z : Plane) : Plane →L[ℝ] ℝ :=
  ∑ i : Fin 2, eval z (pderiv i P) • ContinuousLinearMap.proj i

lemma polyDeriv_apply (P : Poly) (z h : Plane) :
    polyDeriv P z h = ∑ i : Fin 2, eval z (pderiv i P) * h i := by
  simp [polyDeriv]

/-- Formal and analytic derivatives of polynomials agree. -/
theorem hasFDerivAt_eval (P : Poly) (z : Plane) :
    HasFDerivAt (fun w => eval w P) (polyDeriv P z) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : polyDeriv (C a) z = 0 := by ext h; simp [polyDeriv_apply]
    rw [this]
    simpa using hasFDerivAt_const a z
  | add p q hp hq =>
    have hsum := hp.add hq
    have : polyDeriv (p + q) z = polyDeriv p z + polyDeriv q z := by
      ext h; simp [polyDeriv_apply, add_mul, Finset.sum_add_distrib]
    have hfun : (fun w => eval w (p + q)) = (fun w => eval w p) + (fun w => eval w q) := by
      funext w; simp
    rw [hfun, this]
    exact hsum
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun w : Plane => w i) (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ) z :=
      (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
    have hmul := hp.mul hX
    have : polyDeriv (p * X i) z =
        eval z p • (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ) + z i • polyDeriv p z := by
      ext h
      simp only [polyDeriv_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring
    have hfun : (fun w => eval w (p * X i)) = (fun w => eval w p) * (fun w : Plane => w i) := by
      funext w; simp
    rw [hfun, this]
    exact hmul

lemma differentiable_eval (P : Poly) : Differentiable ℝ (fun w : Plane => eval w P) :=
  fun z => (hasFDerivAt_eval P z).differentiableAt

/-- `t ↦ 1 / g(t)` has the expected derivative. -/
lemma hasFDerivAt_inv_real {g : Plane → ℝ} {g' : Plane →L[ℝ] ℝ} {z : Plane}
    (hg : HasFDerivAt g g' z) (hz : g z ≠ 0) :
    HasFDerivAt (fun w => (g w)⁻¹) (-(g z ^ 2)⁻¹ • g') z :=
  (hasDerivAt_inv hz).comp_hasFDerivAt z hg

/-! ### Degrees -/

lemma totalDegree_pderiv_le (P : Poly) (i : Fin 2) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have key : ∀ t : Fin 2 →₀ ℕ, (t.sum fun _ => id) = t 0 + t 1 := by
    intro t
    rw [Finsupp.sum_fintype t (fun _ => id) (fun _ => rfl)]
    simp [Fin.sum_univ_two]
  calc ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ => id := by
        rw [key, key]
        simp only [Finsupp.tsub_apply]
        omega
    _ ≤ P.totalDegree := by
        have := le_totalDegree hs
        simpa [Finsupp.sum] using this

/-! ### Polynomials vanishing on open sets -/

/-- A real polynomial in two variables vanishing on a nonempty open set is zero. -/
theorem eq_zero_of_eval_eq_zero_on_open {P : Poly} {U : Set Plane} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ z ∈ U, eval z P = 0) : P = 0 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  set N := P.totalDegree + 1 with hN
  let pts : Fin 2 → Finset ℝ := fun i =>
    (Finset.range N).image (fun j : ℕ => z i + δ * (j : ℝ) / (2 * (N : ℝ)))
  have hNpos : (0 : ℝ) < N := by positivity
  have hinj : ∀ i, Function.Injective (fun j : ℕ => z i + δ * (j : ℝ) / (2 * (N : ℝ))) := by
    intro i a b hab
    simp only [add_right_inj] at hab
    have : δ * (a : ℝ) = δ * (b : ℝ) := (div_left_inj₀ (by positivity)).mp hab
    exact_mod_cast mul_left_cancel₀ hδ.ne' this
  apply eq_zero_of_eval_zero_at_prod_finset P pts
  · intro i
    rw [Finset.card_image_of_injective _ (hinj i), Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P i)
  · intro x hx
    apply h
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp (hx i)
    rw [← hjx, Real.dist_eq]
    have hj' : (j : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have : δ * (j : ℝ) / (2 * (N : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h0 : 0 ≤ δ * (j : ℝ) / (2 * (N : ℝ)) := by positivity
    rw [show z i + δ * (j : ℝ) / (2 * (N : ℝ)) - z i = δ * (j : ℝ) / (2 * (N : ℝ)) by ring,
      abs_of_nonneg h0]
    exact this

/-- A nonzero polynomial does not vanish identically on a nonempty open set. -/
theorem exists_eval_ne_zero_of_isOpen {P : Poly} (hP : P ≠ 0) {U : Set Plane} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ z ∈ U, eval z P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hP (eq_zero_of_eval_eq_zero_on_open hU hne hcon)

/-- The zero set of a nonzero polynomial has empty interior. -/
lemma interior_zeroSet_eq_empty {P : Poly} (hP : P ≠ 0) : interior (zeroSet P) = ∅ := by
  by_contra hne
  obtain ⟨z, hz, hz'⟩ := exists_eval_ne_zero_of_isOpen hP isOpen_interior
    (Set.nonempty_iff_ne_empty.mpr hne)
  exact hz' (interior_subset hz)

/-- Every ball contains a point outside the zero set of a nonzero polynomial. -/
lemma exists_mem_ball_not_mem_zeroSet {P : Poly} (hP : P ≠ 0) (z : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, dist w z < ε ∧ eval w P ≠ 0 := by
  obtain ⟨w, hw, hw'⟩ := exists_eval_ne_zero_of_isOpen hP Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hε)
  exact ⟨w, hw, hw'⟩

/-! ### Proportionality from a vanishing Wronskian -/

/-- If `Q₂ ∂ᵢQ₁ = Q₁ ∂ᵢQ₂` for `i = 0, 1` and `Q₂ ≠ 0`, then `Q₁` is a constant multiple of `Q₂`. -/
theorem exists_eq_C_mul_of_wronskian {Q₁ Q₂ : Poly} (hQ₂ : Q₂ ≠ 0)
    (h : ∀ i : Fin 2, Q₂ * pderiv i Q₁ - Q₁ * pderiv i Q₂ = 0) : ∃ c : ℝ, Q₁ = C c * Q₂ := by
  obtain ⟨z₀, -, hz₀⟩ := exists_eval_ne_zero_of_isOpen hQ₂ isOpen_univ univ_nonempty
  have hUopen : IsOpen {z : Plane | eval z Q₂ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Q₂) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀
  set f : Plane → ℝ := fun z => eval z Q₁ / eval z Q₂ with hf
  have hderiv : ∀ z ∈ Metric.ball z₀ δ, HasFDerivAt f (0 : Plane →L[ℝ] ℝ) z := by
    intro z hz
    have hz2 : eval z Q₂ ≠ 0 := hball hz
    have hQ1 : HasFDerivAt (fun w : Plane => eval w Q₁) (polyDeriv Q₁ z) z := hasFDerivAt_eval Q₁ z
    have hQ2inv : HasFDerivAt (fun w : Plane => (eval w Q₂)⁻¹)
        (-(eval z Q₂ ^ 2)⁻¹ • polyDeriv Q₂ z) z :=
      hasFDerivAt_inv_real (hasFDerivAt_eval Q₂ z) hz2
    have h1 := hQ1.mul hQ2inv
    have hfun : f = (fun w : Plane => eval w Q₁) * (fun w : Plane => (eval w Q₂)⁻¹) := by
      funext w; simp [hf, div_eq_mul_inv]
    rw [hfun]
    convert h1 using 1
    ext v
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, polyDeriv_apply, Fin.sum_univ_two]
    have h0 := congrArg (eval z) (h 0)
    have h1' := congrArg (eval z) (h 1)
    simp only [map_sub, map_mul, map_zero] at h0 h1'
    field_simp
    linear_combination (-(v 0)) * h0 - v 1 * h1'
  have hconst : ∀ z ∈ Metric.ball z₀ δ, f z = f z₀ := by
    intro z hz
    refine (convex_ball z₀ δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hz
      (Metric.mem_ball_self hδ)
    · intro w hw; exact (hderiv w hw).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw)
        (hderiv w hw).differentiableAt]
      exact (hderiv w hw).fderiv
  refine ⟨f z₀, ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_eq_zero_on_open Metric.isOpen_ball (Metric.nonempty_ball.mpr hδ)
  intro z hz
  have hz2 : eval z Q₂ ≠ 0 := hball hz
  have := hconst z hz
  simp only [map_sub, map_mul, eval_C]
  rw [← this, hf]
  field_simp
  ring

end ConnectingTheDots
