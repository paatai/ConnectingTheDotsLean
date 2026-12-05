import ConnectingTheDots.Dim

/-!
# A Bézout-type bound for plane curves

* `card_le_of_isRelPrime`: two coprime nonzero `P₁, P₂ ∈ ℝ[x,y]` have at most
  `deg P₁ * deg P₂` common real zeros.
* `card_nonsingular_le`: if `deg P₁, deg P₂ ≤ D`, then `P₁, P₂` have at most `D²` common real
  zeros at which the Jacobian determinant is nonzero (the form of Bézout's theorem used in
  Lemma II.3.1).

The proof of the first statement is the classical Hilbert-function argument.  For `t` large,
the polynomials `P₁ A + P₂ B` with `deg A ≤ t - deg P₁`, `deg B ≤ t - deg P₂` form a subspace of
`𝒱_t` of dimension at least `N(t - a) + N(t - b) - N(t - a - b)` (coprimality controls the
kernel), they vanish on the common zeros, and evaluation `𝒱_t → ℝ^Z` is onto (Lagrange
interpolation), so `|Z| ≤ N(t) - N(t-a) - N(t-b) + N(t-a-b) = a b`.
For the second statement one first cancels a common divisor of maximal degree; a nonsingular
common zero cannot lie on a common factor.
-/

open MvPolynomial Set Finset Module

namespace ConnectingTheDots

/-! ### Lagrange interpolation -/

/-- For `z ≠ w`, a polynomial of degree at most one with value `1` at `z` and `0` at `w`. -/
noncomputable def sepPoly (z w : Plane) : Poly :=
  if h : z = w then 1 else
    C (1 / (z (Classical.choose (Function.ne_iff.mp h)) - w (Classical.choose (Function.ne_iff.mp h))))
      * (X (Classical.choose (Function.ne_iff.mp h)) - C (w (Classical.choose (Function.ne_iff.mp h))))

lemma totalDegree_sepPoly_le (z w : Plane) : (sepPoly z w).totalDegree ≤ 1 := by
  unfold sepPoly
  split_ifs with h
  · simp
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))

lemma eval_sepPoly_left {z w : Plane} (h : z ≠ w) : eval z (sepPoly z w) = 1 := by
  unfold sepPoly
  rw [dite_eq_right h]
  have hi := Classical.choose_spec (Function.ne_iff.mp h)
  simp only [map_mul, eval_C, map_sub, eval_X]
  field_simp [sub_ne_zero.mpr hi]

lemma eval_sepPoly_right {z w : Plane} (h : z ≠ w) : eval w (sepPoly z w) = 0 := by
  unfold sepPoly
  rw [dite_eq_right h]
  simp

/-- Lagrange basis polynomial for the point `z` of the finite set `Z`. -/
noncomputable def lagrangePoly (Z : Finset Plane) (z : Plane) : Poly :=
  ∏ w ∈ Z.erase z, sepPoly z w

lemma totalDegree_lagrangePoly_le (Z : Finset Plane) (z : Plane) :
    (lagrangePoly Z z).totalDegree ≤ Z.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ w ∈ Z.erase z, (sepPoly z w).totalDegree ≤ ∑ _w ∈ Z.erase z, 1 :=
        Finset.sum_le_sum fun w _ => totalDegree_sepPoly_le z w
    _ = (Z.erase z).card := by simp
    _ ≤ Z.card := Finset.card_erase_le

lemma eval_lagrangePoly_self (Z : Finset Plane) (z : Plane) : eval z (lagrangePoly Z z) = 1 := by
  rw [lagrangePoly, eval_prod]
  exact Finset.prod_eq_one fun w hw => eval_sepPoly_left (Finset.ne_of_mem_erase hw).symm

lemma eval_lagrangePoly_of_ne {Z : Finset Plane} {z w : Plane} (hw : w ∈ Z) (hne : w ≠ z) :
    eval w (lagrangePoly Z z) = 0 := by
  rw [lagrangePoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hw⟩) (eval_sepPoly_right hne.symm)

/-! ### The arithmetic identity -/

lemma Nd_identity (M a b : ℕ) : Nd (M + a + b) + Nd M = Nd (M + b) + Nd (M + a) + a * b := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  simp only [add_mul, Nd_mul_two]
  ring

/-! ### Coprime pairs -/

/-- **Bézout bound for coprime pairs.**  Two coprime real polynomials in two variables, the second
one nonzero, have at most `deg P₁ * deg P₂` common real zeros. -/
theorem card_le_of_isRelPrime {P₁ P₂ : Poly} (h₂ : P₂ ≠ 0) (hcop : IsRelPrime P₁ P₂) (Z : Finset Plane)
    (hZ : ∀ z ∈ Z, eval z P₁ = 0 ∧ eval z P₂ = 0) :
    Z.card ≤ P₁.totalDegree * P₂.totalDegree := by
  classical
  set a := P₁.totalDegree with ha
  set b := P₂.totalDegree with hb
  set M := Z.card with hM
  set t := M + a + b with ht
  have hta : t - a = M + b := by omega
  have htb : t - b = M + a := by omega
  have htab : t - a - b = M := by omega
  -- the map `(A, B) ↦ P₁ A + P₂ B`
  let Φ₀ : Vd (t - a) × Vd (t - b) →ₗ[ℝ] Poly :=
    (LinearMap.mulLeft ℝ P₁ ∘ₗ (Vd (t - a)).subtype ∘ₗ LinearMap.fst ℝ _ _) +
    (LinearMap.mulLeft ℝ P₂ ∘ₗ (Vd (t - b)).subtype ∘ₗ LinearMap.snd ℝ _ _)
  have hΦ₀ : ∀ x, Φ₀ x = P₁ * (x.1 : Poly) + P₂ * (x.2 : Poly) := fun x => rfl
  have hΦ₀mem : ∀ x, Φ₀ x ∈ Vd t := by
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    rw [hΦ₀, mem_Vd]
    rw [mem_Vd] at hA hB
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simp only; omega)
    · exact (totalDegree_mul _ _).trans (by simp only; omega)
  let Φ : Vd (t - a) × Vd (t - b) →ₗ[ℝ] Vd t := Φ₀.codRestrict (Vd t) hΦ₀mem
  -- evaluation on `Z`
  let ev : Vd t →ₗ[ℝ] (Z → ℝ) :=
    LinearMap.pi fun z : Z => (aeval (z : Plane)).toLinearMap ∘ₗ (Vd t).subtype
  have hev : ∀ (P : Vd t) (z : Z), ev P z = eval (z : Plane) (P : Poly) := by
    intro P z
    simp [ev]
  have hrange : LinearMap.range Φ ≤ LinearMap.ker ev := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    funext z
    rw [hev]
    obtain ⟨hz1, hz2⟩ := hZ z z.2
    change eval (z : Plane) (Φ₀ x) = 0
    rw [hΦ₀, map_add, map_mul, map_mul, hz1, hz2]
    ring
  have hsurj : Function.Surjective ev := by
    intro f
    refine ⟨⟨∑ z : Z, C (f z) * lagrangePoly Z z, ?_⟩, ?_⟩
    · rw [mem_Vd]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_lagrangePoly_le Z z).trans (by omega)
    · funext z
      rw [hev]
      simp only [map_sum, map_mul, eval_C]
      rw [Finset.sum_eq_single z]
      · rw [eval_lagrangePoly_self, mul_one]
      · intro w _ hwz
        rw [eval_lagrangePoly_of_ne z.2 (fun h => hwz (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ z) h
  -- the kernel of `Φ` is the image of `C ↦ (P₂ C, -P₁ C)`
  have hψ₁ : ∀ C : Vd (t - a - b), P₂ * (C : Poly) ∈ Vd (t - a) := by
    rintro ⟨C, hC⟩
    rw [mem_Vd] at hC ⊢
    exact (totalDegree_mul _ _).trans (by simp only; omega)
  have hψ₂ : ∀ C : Vd (t - a - b), -P₁ * (C : Poly) ∈ Vd (t - b) := by
    rintro ⟨C, hC⟩
    rw [mem_Vd] at hC ⊢
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    simp only; omega
  let ψ : Vd (t - a - b) →ₗ[ℝ] Vd (t - a) × Vd (t - b) :=
    LinearMap.prod ((LinearMap.mulLeft ℝ P₂ ∘ₗ (Vd (t - a - b)).subtype).codRestrict (Vd (t - a)) hψ₁)
      ((LinearMap.mulLeft ℝ (-P₁) ∘ₗ (Vd (t - a - b)).subtype).codRestrict (Vd (t - b)) hψ₂)
  have hker : LinearMap.ker Φ ≤ LinearMap.range ψ := by
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ hx
    rw [LinearMap.mem_ker] at hx
    have hx' : P₁ * A + P₂ * B = 0 := by
      have := congrArg Subtype.val hx
      exact this
    have hdvd : P₂ ∣ A := by
      apply hcop.symm.dvd_of_dvd_mul_left
      exact ⟨-B, by linear_combination hx'⟩
    obtain ⟨C₀, rfl⟩ := hdvd
    have hB' : B = -P₁ * C₀ := by
      have : P₂ * (P₁ * C₀ + B) = 0 := by linear_combination hx'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h₂
      · linear_combination h
    have hC₀ : C₀ ∈ Vd (t - a - b) := by
      rw [mem_Vd] at hA ⊢
      by_cases hC0 : C₀ = 0
      · rw [hC0, totalDegree_zero]; exact Nat.zero_le _
      · rw [totalDegree_mul_of_isDomain h₂ hC0] at hA
        omega
    refine ⟨⟨C₀, hC₀⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext hB'.symm)⟩
  -- dimension count
  have e1 := LinearMap.finrank_range_add_finrank_ker Φ
  have e2 := LinearMap.finrank_range_add_finrank_ker ev
  have e3 : finrank ℝ (LinearMap.range ev) = M := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  have e4 : finrank ℝ (LinearMap.range Φ) ≤ finrank ℝ (LinearMap.ker ev) :=
    Submodule.finrank_mono hrange
  have e5 : finrank ℝ (LinearMap.ker Φ) ≤ finrank ℝ (Vd (t - a - b)) :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le ψ)
  rw [Module.finrank_prod, finrank_Vd_eq_Nd, finrank_Vd_eq_Nd] at e1
  rw [finrank_Vd_eq_Nd] at e2 e5
  have hNa : Nd (t - a) = Nd (M + b) := congrArg Nd hta
  have hNb : Nd (t - b) = Nd (M + a) := congrArg Nd htb
  have hNab : Nd (t - a - b) = Nd M := congrArg Nd htab
  rw [hNa, hNb] at e1
  rw [hNab] at e5
  have key := Nd_identity M a b
  rw [← ht] at key
  omega

/-! ### Nonsingular common zeros -/

/-- The Jacobian determinant of `(P₁, P₂)` at `z`, with formal partial derivatives. -/
noncomputable def jacDet (P₁ P₂ : Poly) (z : Plane) : ℝ :=
  eval z (pderiv 0 P₁) * eval z (pderiv 1 P₂) - eval z (pderiv 1 P₁) * eval z (pderiv 0 P₂)

lemma totalDegree_le_of_dvd {h P : Poly} (hP : P ≠ 0) (hd : h ∣ P) :
    h.totalDegree ≤ P.totalDegree := by
  obtain ⟨k, rfl⟩ := hd
  have hh : h ≠ 0 := left_ne_zero_of_mul hP
  have hk : k ≠ 0 := right_ne_zero_of_mul hP
  rw [totalDegree_mul_of_isDomain hh hk]
  exact Nat.le_add_right _ _

lemma isUnit_of_totalDegree_eq_zero {e : Poly} (he : e ≠ 0) (hdeg : e.totalDegree = 0) :
    IsUnit e := by
  rw [totalDegree_eq_zero_iff_eq_C] at hdeg
  have : e.coeff 0 ≠ 0 := fun h => he (by rw [hdeg, h, C_0])
  exact isUnit_iff_eq_C_of_isReduced.mpr ⟨e.coeff 0, Ne.isUnit this, hdeg⟩

/-- **Bézout bound for nonsingular common zeros.**  If `deg P₁ ≤ D` and `deg P₂ ≤ D`, then
`P₁, P₂` have at most `D²` common real zeros with nonzero Jacobian determinant. -/
theorem card_nonsingular_le {P₁ P₂ : Poly} {D : ℕ} (hd₁ : P₁.totalDegree ≤ D)
    (hd₂ : P₂.totalDegree ≤ D) (Z : Finset Plane)
    (hZ : ∀ z ∈ Z, eval z P₁ = 0 ∧ eval z P₂ = 0 ∧ jacDet P₁ P₂ z ≠ 0) :
    Z.card ≤ D ^ 2 := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hP₁ : P₁ ≠ 0 := by
    rintro rfl
    exact (hZ z₀ hz₀).2.2 (by simp [jacDet])
  have hP₂ : P₂ ≠ 0 := by
    rintro rfl
    exact (hZ z₀ hz₀).2.2 (by simp [jacDet])
  -- a common divisor of maximal degree
  let Pd : ℕ → Prop := fun e => ∃ h : Poly, h ∣ P₁ ∧ h ∣ P₂ ∧ h.totalDegree = e
  have hPd0 : Pd 0 := ⟨1, one_dvd _, one_dvd _, totalDegree_one⟩
  set e := Nat.findGreatest Pd P₁.totalDegree with he
  obtain ⟨h, hh₁, hh₂, hhdeg⟩ : Pd e := Nat.findGreatest_spec (Nat.zero_le _) hPd0
  have hmax : ∀ g : Poly, g ∣ P₁ → g ∣ P₂ → g.totalDegree ≤ e := fun g hg₁ hg₂ =>
    Nat.le_findGreatest (totalDegree_le_of_dvd hP₁ hg₁) ⟨g, hg₁, hg₂, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ := hh₁
  obtain ⟨Q₂, hQ₂⟩ := hh₂
  have hh0 : h ≠ 0 := by rintro rfl; rw [zero_mul] at hQ₁; exact hP₁ hQ₁
  have hQ₁0 : Q₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hQ₁; exact hP₁ hQ₁
  have hQ₂0 : Q₂ ≠ 0 := by rintro rfl; rw [mul_zero] at hQ₂; exact hP₂ hQ₂
  have hcop : IsRelPrime Q₁ Q₂ := by
    intro g hg₁ hg₂
    have hg0 : g ≠ 0 := by rintro rfl; exact hQ₁0 (zero_dvd_iff.mp hg₁)
    have h1 : h * g ∣ P₁ := hQ₁ ▸ mul_dvd_mul_left h hg₁
    have h2 : h * g ∣ P₂ := hQ₂ ▸ mul_dvd_mul_left h hg₂
    have := hmax _ h1 h2
    rw [totalDegree_mul_of_isDomain hh0 hg0, hhdeg] at this
    exact isUnit_of_totalDegree_eq_zero hg0 (by omega)
  -- nonsingular common zeros are zeros of `Q₁` and `Q₂`
  have hZ' : ∀ z ∈ Z, eval z Q₁ = 0 ∧ eval z Q₂ = 0 := by
    intro z hz
    obtain ⟨hz1, hz2, hzJ⟩ := hZ z hz
    have hhz : eval z h ≠ 0 := by
      intro hhz
      apply hzJ
      simp only [jacDet, hQ₁, hQ₂, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hhz]
      ring
    rw [hQ₁, map_mul] at hz1
    rw [hQ₂, map_mul] at hz2
    exact ⟨(mul_eq_zero.mp hz1).resolve_left hhz, (mul_eq_zero.mp hz2).resolve_left hhz⟩
  have hbound := card_le_of_isRelPrime hQ₂0 hcop Z hZ'
  have hdQ₁ : Q₁.totalDegree ≤ D :=
    (totalDegree_le_of_dvd hP₁ (Dvd.intro_left _ hQ₁.symm)).trans hd₁
  have hdQ₂ : Q₂.totalDegree ≤ D :=
    (totalDegree_le_of_dvd hP₂ (Dvd.intro_left _ hQ₂.symm)).trans hd₂
  calc Z.card ≤ Q₁.totalDegree * Q₂.totalDegree := hbound
    _ ≤ D * D := Nat.mul_le_mul hdQ₁ hdQ₂
    _ = D ^ 2 := (sq D).symm

end ConnectingTheDots
