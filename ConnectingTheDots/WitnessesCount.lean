import ConnectingTheDots.WitnessesGeom
import ConnectingTheDots.Bezout

/-!
# Two witnesses: counting exceptional points (Lemma II.3.1)

Let `F, G ∈ 𝒱_d`, `r = F/G`, and let `V` be a finite set of regular points of `r` in `{G ≠ 0}`
with distinct values of `r`.  We show that at most `(3d+1)²` points of `V` are *exceptional from
below* (their lower component `W_v` contains no point of `V`), and conclude that all but at most
`b_d = 2(3d+1)²` points of `V` have two witnesses.

Following the paper: the lower components of exceptional points are pairwise disjoint; with
`T < min r(V)` the barrier function
`H_c(z) = (r(z) - T)² + ε/G(z)² + ε‖z - c‖²`
has compact sublevel sets in `{G ≠ 0}`, so it attains a local minimum inside each exceptional
`W_v`.  By Sard's theorem (Mathlib's
`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), for a suitable `c` all these
critical points are nondegenerate; they are nonsingular common zeros of the two polynomials
`G³ ∂ᵢH_c / 2` of degree `≤ 3d + 1`, so there are at most `(3d+1)²` of them by
`card_nonsingular_le`.
-/

open MvPolynomial Set Filter Topology MeasureTheory

namespace ConnectingTheDots

/-- `E = F - T G`. -/
noncomputable def shiftPoly (F G : Poly) (T : ℝ) : Poly := F - C T * G

lemma eval_shiftPoly (F G : Poly) (T : ℝ) (z : Plane) :
    eval z (shiftPoly F G T) = eval z F - T * eval z G := by
  simp [shiftPoly]

lemma ratio_sub_eq {F G : Poly} {T : ℝ} {z : Plane} (hz : eval z G ≠ 0) :
    ratio F G z - T = eval z (shiftPoly F G T) / eval z G := by
  rw [eval_shiftPoly, ratio]; field_simp

/-- The squared Euclidean distance to `c`. -/
def sqDist (c z : Plane) : ℝ := (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2

lemma sqDist_nonneg (c z : Plane) : 0 ≤ sqDist c z := by unfold sqDist; positivity

/-- The barrier function `H_c(z) = (r(z) - T)² + ε / G(z)² + ε ‖z - c‖²` (on `{G ≠ 0}`). -/
noncomputable def barrier (F G : Poly) (T ε : ℝ) (c z : Plane) : ℝ :=
  (eval z (shiftPoly F G T) ^ 2 + ε) / eval z G ^ 2 + ε * sqDist c z

lemma barrier_eq {F G : Poly} {T ε : ℝ} {c z : Plane} (hz : eval z G ≠ 0) :
    barrier F G T ε c z = (ratio F G z - T) ^ 2 + ε / eval z G ^ 2 + ε * sqDist c z := by
  rw [ratio_sub_eq hz, barrier]
  field_simp

lemma sq_le_barrier {F G : Poly} {T ε : ℝ} {c z : Plane} (hε : 0 ≤ ε) (hz : eval z G ≠ 0) :
    (ratio F G z - T) ^ 2 ≤ barrier F G T ε c z := by
  rw [barrier_eq hz]
  have h1 : 0 ≤ ε / eval z G ^ 2 := div_nonneg hε (sq_nonneg _)
  have h2 : 0 ≤ ε * sqDist c z := mul_nonneg hε (sqDist_nonneg c z)
  linarith

/-- The polynomial vector `G³ ∇H_c / 2 = E G ∇E - (E² + ε) ∇G + ε G³ (z - c)`. -/
noncomputable def critPoly (F G : Poly) (T ε : ℝ) (c : Plane) (i : Fin 2) : Poly :=
  shiftPoly F G T * G * pderiv i (shiftPoly F G T) - (shiftPoly F G T ^ 2 + C ε) * pderiv i G
    + C ε * G ^ 3 * (X i - C (c i))

lemma totalDegree_shiftPoly_le {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hG : G.totalDegree ≤ d) (T : ℝ) : (shiftPoly F G T).totalDegree ≤ d := by
  unfold shiftPoly
  refine (totalDegree_sub _ _).trans (max_le hF ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]; exact hG

lemma totalDegree_critPoly_le {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hG : G.totalDegree ≤ d) (T ε : ℝ) (c : Plane) (i : Fin 2) :
    (critPoly F G T ε c i).totalDegree ≤ 3 * d + 1 := by
  have hE := totalDegree_shiftPoly_le hF hG T
  have hdE := (totalDegree_pderiv_le (shiftPoly F G T) i).trans hE
  have hdG := (totalDegree_pderiv_le G i).trans hG
  unfold critPoly
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_mul (shiftPoly F G T) G).trans (Nat.add_le_add hE hG)
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have h2 : (shiftPoly F G T ^ 2 + C ε).totalDegree ≤ 2 * d := by
      refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
      exact (totalDegree_pow _ _).trans (by omega)
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have h3 : (C ε * G ^ 3).totalDegree ≤ 3 * d := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by omega)
    have h4 : (X i - C (c i) : Poly).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega))
    omega

/-- The map `Φ(z) = z + (E G ∇E - (E² + ε) ∇G)(z) / (ε G(z)³)`, whose fibre over `c` is the set
of critical points of `H_c`. -/
noncomputable def critMap (F G : Poly) (T ε : ℝ) (z : Plane) : Plane := fun i =>
  z i + (eval z (shiftPoly F G T) * eval z G * eval z (pderiv i (shiftPoly F G T))
    - (eval z (shiftPoly F G T) ^ 2 + ε) * eval z (pderiv i G)) / (ε * eval z G ^ 3)

lemma eval_critPoly_eq {F G : Poly} {T ε : ℝ} {c z : Plane} (hε : ε ≠ 0) (hz : eval z G ≠ 0)
    (i : Fin 2) :
    eval z (critPoly F G T ε c i) = ε * eval z G ^ 3 * (critMap F G T ε z i - c i) := by
  simp only [critPoly, critMap, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  field_simp
  ring

lemma differentiableAt_critMap (F G : Poly) {T ε : ℝ} {z : Plane} (hε : ε ≠ 0)
    (hz : eval z G ≠ 0) : DifferentiableAt ℝ (critMap F G T ε) z := by
  rw [differentiableAt_pi]
  intro i
  have hP : ∀ P : Poly, DifferentiableAt ℝ (fun w : Plane => eval w P) z := fun P =>
    (hasFDerivAt_eval P z).differentiableAt
  set E := shiftPoly F G T
  show DifferentiableAt ℝ (fun w : Plane => w i + (eval w E * eval w G * eval w (pderiv i E)
    - (eval w E ^ 2 + ε) * eval w (pderiv i G)) / (ε * eval w G ^ 3)) z
  have hnum : DifferentiableAt ℝ (fun w : Plane => eval w E * eval w G * eval w (pderiv i E)
      - (eval w E ^ 2 + ε) * eval w (pderiv i G)) z :=
    (((hP _).mul (hP _)).mul (hP _)).sub ((((hP _).pow 2).add_const ε).mul (hP _))
  have hden : DifferentiableAt ℝ (fun w : Plane => ε * eval w G ^ 3) z :=
    ((hP G).pow 3).const_mul ε
  have hinv : DifferentiableAt ℝ (fun w : Plane => (ε * eval w G ^ 3)⁻¹) z :=
    hden.inv (mul_ne_zero hε (pow_ne_zero 3 hz))
  simp only [div_eq_mul_inv]
  exact (differentiableAt_apply i z).add (hnum.mul hinv)

/-! ### The derivative of the barrier function -/

lemma hasFDerivAt_barrier (F G : Poly) (T ε : ℝ) (c : Plane) {z : Plane} (hz : eval z G ≠ 0) :
    HasFDerivAt (barrier F G T ε c)
      ((2 / eval z G ^ 3) • ∑ i : Fin 2,
        eval z (critPoly F G T ε c i) • (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)) z := by
  set E := shiftPoly F G T with hEdef
  have hE : HasFDerivAt (fun w : Plane => eval w E) (polyDeriv E z) z := hasFDerivAt_eval E z
  have hG : HasFDerivAt (fun w : Plane => eval w G) (polyDeriv G z) z := hasFDerivAt_eval G z
  have h1 := (hE.pow 2).add_const ε
  have h2 := hasFDerivAt_inv_real (hG.pow 2) (pow_ne_zero 2 hz)
  have h0 : HasFDerivAt (fun w : Plane => w 0 - c 0) (ContinuousLinearMap.proj 0) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 z).sub_const (c 0)
  have h1' : HasFDerivAt (fun w : Plane => w 1 - c 1) (ContinuousLinearMap.proj 1) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 z).sub_const (c 1)
  have h3 := ((h0.pow 2).add (h1'.pow 2)).const_mul ε
  have hH := (h1.mul h2).add h3
  have hfun : barrier F G T ε c =
      ((fun w : Plane => eval w E ^ 2 + ε) * fun w : Plane => (eval w G ^ 2)⁻¹) +
        fun w : Plane => ε * sqDist c w := by
    funext w; simp [barrier, hEdef, div_eq_mul_inv]
  have hfun' : barrier F G T ε c = (((fun x : Plane => eval x E ^ 2 + ε) *
      fun w : Plane => (eval w G ^ 2)⁻¹) + fun y : Plane => ε * ((fun x : Plane => (x 0 - c 0) ^ 2) +
        fun x : Plane => (x 1 - c 1) ^ 2) y) := by
    funext w; simp [barrier, sqDist, div_eq_mul_inv, hEdef]
  rw [hfun']
  refine hH.congr_fderiv ?_
  ext h
  simp only [critPoly, ← hEdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, nsmul_eq_mul, polyDeriv_apply, Fin.sum_univ_two, ContinuousLinearMap.proj_apply,
    map_add, map_sub, map_mul, map_pow, eval_C, eval_X, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, Pi.add_apply]
  field_simp
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- At a local minimum of `H_c` in `{G ≠ 0}`, the polynomials `critPoly` vanish. -/
lemma critPoly_eq_zero_of_isLocalMin {F G : Poly} {T ε : ℝ} {c z : Plane} (hz : eval z G ≠ 0)
    (hmin : IsLocalMin (barrier F G T ε c) z) (i : Fin 2) :
    eval z (critPoly F G T ε c i) = 0 := by
  have h := hmin.hasFDerivAt_eq_zero (hasFDerivAt_barrier F G T ε c hz)
  have h' := DFunLike.congr_fun h (Pi.single i 1)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply, Fin.sum_univ_two] at h'
  have hG3 : 2 / eval z G ^ 3 ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero 3 hz)
  fin_cases i <;> simpa [hG3] using h'

/-! ### Determinants -/

lemma det_eq_two (A : Plane →L[ℝ] Plane) :
    A.det = A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 - A (Pi.single 1 1) 0 * A (Pi.single 0 1) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe]

lemma det_pi_polyDeriv (P : Fin 2 → Poly) (z : Plane) :
    (ContinuousLinearMap.pi fun i => polyDeriv (P i) z).det = jacDet (P 0) (P 1) z := by
  rw [det_eq_two]
  simp only [ContinuousLinearMap.pi_apply, polyDeriv_apply, Fin.sum_univ_two, jacDet]
  simp

/-- At a critical point with `Φ(z) = c` and `det DΦ(z) ≠ 0`, the Jacobian determinant of the two
polynomials `critPoly` is nonzero. -/
lemma jacDet_critPoly_ne_zero {F G : Poly} {T ε : ℝ} {c z : Plane} (hε : ε ≠ 0)
    (hz : eval z G ≠ 0) (hcrit : critMap F G T ε z = c)
    (hdet : (fderiv ℝ (critMap F G T ε) z).det ≠ 0) :
    jacDet (critPoly F G T ε c 0) (critPoly F G T ε c 1) z ≠ 0 := by
  set Φ := critMap F G T ε with hΦdef
  set A := fderiv ℝ Φ z with hAdef
  have hΦ : HasFDerivAt Φ A z := (differentiableAt_critMap F G hε hz).hasFDerivAt
  have hP : HasFDerivAt (fun w (i : Fin 2) => eval w (critPoly F G T ε c i))
      (ContinuousLinearMap.pi fun i => polyDeriv (critPoly F G T ε c i) z) z :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_eval _ z
  have hs : HasFDerivAt (fun w : Plane => ε * eval w G ^ 3)
      (ε • ((3 • eval z G ^ (3 - 1)) • polyDeriv G z)) z :=
    ((hasFDerivAt_eval G z).pow 3).const_mul ε
  have hQ := hs.smul (hΦ.sub_const c)
  have heq : (fun w (i : Fin 2) => eval w (critPoly F G T ε c i)) =ᶠ[𝓝 z]
      ((fun w : Plane => ε * eval w G ^ 3) • fun w => Φ w - c) := by
    have hopen : IsOpen {w : Plane | eval w G ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval G) continuous_const
    filter_upwards [hopen.mem_nhds hz] with w hw
    funext i
    rw [eval_critPoly_eq hε hw]
    rfl
  have hP' := hQ.congr_of_eventuallyEq heq
  have huniq := hP.unique hP'
  rw [hcrit, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at huniq
  have hdetP := congrArg ContinuousLinearMap.det huniq
  rw [det_pi_polyDeriv] at hdetP
  rw [hdetP]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_smul, LinearMap.det_smul,
    Module.finrank_fin_fun]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hε (pow_ne_zero 3 hz))) hdet

/-! ### A regular value via Sard's theorem -/

/-- By Sard's theorem there is `c` with `|cᵢ| < 1` which is a regular value of `Φ` on `{G ≠ 0}`. -/
lemma exists_regular_value (F G : Poly) (T : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ c : Plane, (∀ i, |c i| < 1) ∧
      ∀ z, eval z G ≠ 0 → critMap F G T ε z = c → (fderiv ℝ (critMap F G T ε) z).det ≠ 0 := by
  set Φ := critMap F G T ε with hΦdef
  set S : Set Plane := {z | eval z G ≠ 0 ∧ (fderiv ℝ Φ z).det = 0} with hSdef
  have hSard : volume (Φ '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    · intro z hz
      exact (differentiableAt_critMap F G hε hz.1).hasFDerivAt.hasFDerivWithinAt
    · intro z hz; exact hz.2
  set box : Set Plane := Set.univ.pi fun _ => Ioo (-1 : ℝ) 1 with hboxdef
  have hbox : volume box ≠ 0 := by
    rw [hboxdef, Real.volume_pi_Ioo]
    simp
  obtain ⟨c, hcbox, hcS⟩ : (box \ Φ '' S).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at h
    exact hbox (measure_mono_null h hSard)
  refine ⟨c, fun i => ?_, fun z hz hzc hdet0 => hcS ⟨z, ⟨hz, hdet0⟩, hzc⟩⟩
  have := hcbox i (Set.mem_univ i)
  exact abs_lt.mpr ⟨this.1, this.2⟩

/-! ### A local minimum of the barrier inside each exceptional component -/

lemma continuous_sqDist (c : Plane) : Continuous (sqDist c) := by unfold sqDist; fun_prop

lemma continuousAt_barrier {F G : Poly} {T ε : ℝ} {c z : Plane} (hz : eval z G ≠ 0) :
    ContinuousAt (barrier F G T ε c) z :=
  (hasFDerivAt_barrier F G T ε c hz).continuousAt

/-- If `H_c` takes, somewhere in `W_v`, a value below `(r(v) - T)²`, then `H_c` has a local
minimum in `W_v`. -/
lemma exists_isLocalMin_mem_lowerComp {F G : Poly} {T ε : ℝ} (hε : 0 < ε) {c v z₀ : Plane}
    (hz₀ : z₀ ∈ lowerComp F G v) (hlt : barrier F G T ε c z₀ < (ratio F G v - T) ^ 2) :
    ∃ z ∈ lowerComp F G v, IsLocalMin (barrier F G T ε c) z := by
  set W := lowerComp F G v with hWdef
  set H := barrier F G T ε c with hHdef
  set E := shiftPoly F G T with hEdef
  set lam := H z₀ with hlamdef
  have hz₀G : eval z₀ G ≠ 0 := (lowerComp_subset F G v hz₀).1
  set K : Set Plane :=
    {z | eval z E ^ 2 + ε + ε * sqDist c z * eval z G ^ 2 ≤ lam * eval z G ^ 2} with hKdef
  have hKclosed : IsClosed K := by
    apply isClosed_le
    · exact (((MvPolynomial.continuous_eval E).pow 2).add continuous_const).add
        ((continuous_const.mul (continuous_sqDist c)).mul ((MvPolynomial.continuous_eval G).pow 2))
    · exact continuous_const.mul ((MvPolynomial.continuous_eval G).pow 2)
  have hKG : ∀ z ∈ K, eval z G ≠ 0 := by
    intro z hz hG0
    simp only [hKdef, mem_setOf_eq, hG0] at hz
    norm_num at hz
    nlinarith [sq_nonneg (eval z E)]
  have hHmul : ∀ z, eval z G ≠ 0 →
      H z * eval z G ^ 2 = eval z E ^ 2 + ε + ε * sqDist c z * eval z G ^ 2 := by
    intro z hz
    simp only [hHdef, barrier, hEdef]
    field_simp
  have hK_iff : ∀ z, eval z G ≠ 0 → (z ∈ K ↔ H z ≤ lam) := by
    intro z hz
    have hG2 : 0 < eval z G ^ 2 := by positivity
    simp only [hKdef, mem_setOf_eq]
    rw [← hHmul z hz]
    exact mul_le_mul_iff_left₀ hG2
  have hKbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨Real.sqrt (lam / ε), fun z hz => ?_⟩
    have hG := hKG z hz
    have hG2 : 0 < eval z G ^ 2 := by positivity
    have hz' : eval z E ^ 2 + ε + ε * sqDist c z * eval z G ^ 2 ≤ lam * eval z G ^ 2 := hz
    have h1 : ε * sqDist c z ≤ lam := by
      have : ε * sqDist c z * eval z G ^ 2 ≤ lam * eval z G ^ 2 := by
        nlinarith [sq_nonneg (eval z E)]
      exact le_of_mul_le_mul_right this hG2
    have h2 : sqDist c z ≤ lam / ε := by rw [le_div_iff₀ hε]; linarith
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    rw [Real.dist_eq]
    apply Real.abs_le_sqrt
    simp only [sqDist] at h2
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (z 1 - c 1)]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg (z 0 - c 0)]
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd
  set M := closure W ∩ K with hMdef
  have hMc : IsCompact M := hKc.inter_left isClosed_closure
  have hz₀M : z₀ ∈ M := ⟨subset_closure hz₀, (hK_iff z₀ hz₀G).mpr le_rfl⟩
  have hHcont : ContinuousOn H M := fun z hz =>
    (continuousAt_barrier (hKG z hz.2)).continuousWithinAt
  obtain ⟨zs, hzsM, hzsmin⟩ := hMc.exists_isMinOn ⟨z₀, hz₀M⟩ hHcont
  have hzsG : eval zs G ≠ 0 := hKG zs hzsM.2
  have hzsW : zs ∈ W := by
    by_contra hnot
    have hle : ratio F G zs ≤ ratio F G v := by
      haveI : (nhdsWithin zs (lowerComp F G v)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hzsM.1
      refine le_of_tendsto ((continuousAt_ratio F G hzsG).tendsto.mono_left
        (nhdsWithin_le_nhds (s := lowerComp F G v))) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (lowerComp_subset F G v hy).2.le
    have hge : ratio F G v ≤ ratio F G zs := by
      by_contra hlt'
      push Not at hlt'
      have hzs_sub : zs ∈ sublevel F G v := ⟨hzsG, hlt'⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_sublevel F G _) zs hzs_sub
      obtain ⟨y, hyW, hyd⟩ := Metric.mem_closure_iff.mp hzsM.1 δ hδ
      have hyb : y ∈ Metric.ball zs δ := by rw [Metric.mem_ball, dist_comm]; exact hyd
      have hWeq : W = connectedComponentIn (sublevel F G v) y := connectedComponentIn_eq hyW
      have hsub : Metric.ball zs δ ⊆ W := by
        rw [hWeq]
        exact (convex_ball zs δ).isPreconnected.subset_connectedComponentIn hyb hball
      exact hnot (hsub (Metric.mem_ball_self hδ))
    have heq : ratio F G zs = ratio F G v := le_antisymm hle hge
    have h1 : (ratio F G v - T) ^ 2 ≤ H zs := heq ▸ sq_le_barrier hε.le hzsG
    have h2 : H zs ≤ H z₀ := hzsmin hz₀M
    linarith
  refine ⟨zs, hzsW, ?_⟩
  filter_upwards [(isOpen_lowerComp F G v).mem_nhds hzsW] with y hyW
  by_cases hyK : y ∈ K
  · exact hzsmin ⟨subset_closure hyW, hyK⟩
  · have hyG : eval y G ≠ 0 := (lowerComp_subset F G v hyW).1
    have h1 : lam < H y := by rw [hK_iff y hyG] at hyK; exact not_le.mp hyK
    have h2 : H zs ≤ lam := hzsmin hz₀M
    linarith

/-- Points of `W_v` arbitrarily close to `v` (so with `r` as close to `r(v)` as desired). -/
lemma exists_mem_lowerComp_gt {F G : Poly} {v : Plane} (hGv : eval v G ≠ 0)
    (hJv : wron F G v ≠ 0) {T : ℝ} (hT : T < ratio F G v) :
    ∃ z ∈ lowerComp F G v, T < ratio F G z := by
  obtain ⟨hpos, -⟩ := sideStep_spec hGv hJv
  have hcont : ContinuousAt (ratio F G ∘ fun τ : ℝ => v - τ • wron F G v) 0 :=
    (continuousAt_ratio F G hGv).comp_of_eq (f := fun τ : ℝ => v - τ • wron F G v)
      (by fun_prop) (by simp)
  have htend : Tendsto (fun τ : ℝ => ratio F G (v - τ • wron F G v)) (𝓝[>] 0)
      (𝓝 (ratio F G v)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Function.comp_def] using this
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), T < ratio F G (v - τ • wron F G v) :=
    htend.eventually (lt_mem_nhds hT)
  have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (sideStep F G v) := Ioo_mem_nhdsGT hpos
  obtain ⟨τ, hτ1, hτ2⟩ := (h1.and h2).exists
  exact ⟨_, lowerSeg_mem_lowerComp hGv hJv hτ2.1 hτ2.2.le, hτ1⟩

/-! ### Counting exceptional points -/

open scoped Classical in
/-- At most `(3d+1)²` points of `V` are exceptional from below. -/
theorem card_exceptional_le {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hGd : G.totalDegree ≤ d) (V : Finset Plane) (hVG : ∀ v ∈ V, eval v G ≠ 0)
    (hVJ : ∀ v ∈ V, wron F G v ≠ 0) (hinj : Set.InjOn (ratio F G) V) :
    (V.filter fun v => Disjoint (lowerComp F G v) (V : Set Plane)).card ≤ (3 * d + 1) ^ 2 := by
  classical
  set Ex := V.filter fun v => Disjoint (lowerComp F G v) (V : Set Plane) with hExdef
  rcases Ex.eq_empty_or_nonempty with hE | hE
  · rw [hE]; simp
  have hExV : ∀ v ∈ Ex, v ∈ V := fun v hv => (Finset.mem_filter.mp hv).1
  have hVne : V.Nonempty := hE.mono (Finset.filter_subset _ _)
  set T := (V.image (ratio F G)).min' (hVne.image _) - 1 with hTdef
  have hT : ∀ v ∈ V, T < ratio F G v := by
    intro v hv
    have := Finset.min'_le (V.image (ratio F G)) _ (Finset.mem_image_of_mem _ hv)
    rw [hTdef]; linarith
  -- points `z_v ∈ W_v` with `T < r(z_v)`
  have hzv : ∀ v ∈ Ex, ∃ z ∈ lowerComp F G v, T < ratio F G z := fun v hv =>
    exists_mem_lowerComp_gt (hVG v (hExV v hv)) (hVJ v (hExV v hv)) (hT v (hExV v hv))
  choose! zv hzvW hzvT using hzv
  have hzvG : ∀ v ∈ Ex, eval (zv v) G ≠ 0 := fun v hv => (lowerComp_subset F G v (hzvW v hv)).1
  have hzvlt : ∀ v ∈ Ex, ratio F G (zv v) < ratio F G v := fun v hv =>
    (lowerComp_subset F G v (hzvW v hv)).2
  -- choice of `ε`
  set gap : Plane → ℝ := fun v => (ratio F G v - T) ^ 2 - (ratio F G (zv v) - T) ^ 2 with hgapdef
  set bnd : Plane → ℝ := fun v => 1 / eval (zv v) G ^ 2 + (|zv v 0| + 1) ^ 2 + (|zv v 1| + 1) ^ 2
    with hbnddef
  have hgap : ∀ v ∈ Ex, 0 < gap v := by
    intro v hv
    have h1 := hzvT v hv
    have h2 := hzvlt v hv
    simp only [hgapdef]
    nlinarith
  have hbnd : ∀ v ∈ Ex, 0 < bnd v := by
    intro v hv
    have := hzvG v hv
    simp only [hbnddef]
    positivity
  set ε := Ex.inf' hE (fun v => gap v / (2 * bnd v)) with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    intro v hv
    exact div_pos (hgap v hv) (by linarith [hbnd v hv])
  have hεle : ∀ v ∈ Ex, ε ≤ gap v / (2 * bnd v) := fun v hv => Finset.inf'_le _ hv
  -- choice of `c`
  obtain ⟨c, hc, hreg⟩ := exists_regular_value F G T hε.ne'
  have hbarrier_lt : ∀ v ∈ Ex, barrier F G T ε c (zv v) < (ratio F G v - T) ^ 2 := by
    intro v hv
    have hG := hzvG v hv
    rw [barrier_eq hG]
    have hd0 : (zv v 0 - c 0) ^ 2 ≤ (|zv v 0| + 1) ^ 2 := by
      have : |zv v 0 - c 0| ≤ |zv v 0| + 1 := (abs_sub _ _).trans (by linarith [hc 0])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hd1 : (zv v 1 - c 1) ^ 2 ≤ (|zv v 1| + 1) ^ 2 := by
      have : |zv v 1 - c 1| ≤ |zv v 1| + 1 := (abs_sub _ _).trans (by linarith [hc 1])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hsq : ε / eval (zv v) G ^ 2 + ε * sqDist c (zv v) ≤ ε * bnd v := by
      simp only [hbnddef, sqDist]
      rw [div_eq_mul_one_div]
      nlinarith [hε]
    have hεb : ε * bnd v ≤ gap v / 2 := by
      have := hεle v hv
      have hb := hbnd v hv
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    have := hgap v hv
    simp only [hgapdef] at this hεb
    linarith
  -- a local minimum in each exceptional component
  have hmin : ∀ v ∈ Ex, ∃ z ∈ lowerComp F G v, IsLocalMin (barrier F G T ε c) z := fun v hv =>
    exists_isLocalMin_mem_lowerComp hε (hzvW v hv) (hbarrier_lt v hv)
  choose! zs hzsW hzsmin using hmin
  have hzsG : ∀ v ∈ Ex, eval (zs v) G ≠ 0 := fun v hv => (lowerComp_subset F G v (hzsW v hv)).1
  -- these are nonsingular common zeros of the two polynomials `critPoly`
  have hzs : ∀ z ∈ Ex.image zs, eval z (critPoly F G T ε c 0) = 0 ∧
      eval z (critPoly F G T ε c 1) = 0 ∧ jacDet (critPoly F G T ε c 0) (critPoly F G T ε c 1) z ≠ 0 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    have hG := hzsG v hv
    have h0 := critPoly_eq_zero_of_isLocalMin hG (hzsmin v hv) 0
    have h1 := critPoly_eq_zero_of_isLocalMin hG (hzsmin v hv) 1
    have hcrit : critMap F G T ε (zs v) = c := by
      funext i
      have := critPoly_eq_zero_of_isLocalMin hG (hzsmin v hv) i
      rw [eval_critPoly_eq hε.ne' hG] at this
      have hne : ε * eval (zs v) G ^ 3 ≠ 0 := mul_ne_zero hε.ne' (pow_ne_zero 3 hG)
      have := (mul_eq_zero.mp this).resolve_left hne
      linarith
    exact ⟨h0, h1, jacDet_critPoly_ne_zero hε.ne' hG hcrit (hreg _ hG hcrit)⟩
  have hinjzs : Set.InjOn zs Ex := by
    intro v hv v' hv' heq
    by_contra hne
    have hdisj := lowerComp_disjoint (hExV v hv) (hExV v' hv') (hVG v (hExV v hv))
      (hVJ v (hExV v hv)) (hVG v' (hExV v' hv')) (hVJ v' (hExV v' hv'))
      (fun h => hne (hinj (hExV v hv) (hExV v' hv') h))
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
    exact Set.disjoint_left.mp hdisj (hzsW v hv) (heq ▸ hzsW v' hv')
  have hcount := card_nonsingular_le (totalDegree_critPoly_le hF hGd T ε c 0)
    (totalDegree_critPoly_le hF hGd T ε c 1) (Ex.image zs) hzs
  rwa [Finset.card_image_of_injOn hinjzs] at hcount

/-! ### The two-witnesses lemma -/

open scoped Classical in
/-- **Lemma II.3.1 (two witnesses).**  Let `F, G ∈ 𝒱_d`, `r = F/G`, and let `V` be a finite set
of points of `{G ≠ 0}` at which `r` takes pairwise distinct values and has nonzero gradient.
Then all but at most `b_d = 2(3d+1)²` points `v ∈ V` admit two witnesses `u, w ∈ V \ {v}`. -/
theorem card_not_hasWitnesses_le {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hGd : G.totalDegree ≤ d) (V : Finset Plane) (hVG : ∀ v ∈ V, eval v G ≠ 0)
    (hVJ : ∀ v ∈ V, wron F G v ≠ 0) (hinj : Set.InjOn (ratio F G) V) :
    (V.filter fun v => ¬ HasWitnesses F G V v).card ≤ 2 * (3 * d + 1) ^ 2 := by
  classical
  have hsub : (V.filter fun v => ¬ HasWitnesses F G V v) ⊆
      (V.filter fun v => Disjoint (lowerComp F G v) (V : Set Plane)) ∪
        (V.filter fun v => Disjoint (lowerComp (-F) G v) (V : Set Plane)) := by
    intro v hv
    obtain ⟨hvV, hnot⟩ := Finset.mem_filter.mp hv
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hcon
    exact hnot (hasWitnesses_of_not_exceptional (hVG v hvV) (hVJ v hvV) (hcon.1 hvV) (hcon.2 hvV))
  have h1 := card_exceptional_le hF hGd V hVG hVJ hinj
  have hF' : (-F).totalDegree ≤ d := by rw [totalDegree_neg]; exact hF
  have hVJ' : ∀ v ∈ V, wron (-F) G v ≠ 0 := fun v hv => by
    rw [wron_neg]; exact neg_ne_zero.mpr (hVJ v hv)
  have hinj' : Set.InjOn (ratio (-F) G) V := by
    intro a ha b hb hab
    simp only [ratio_neg, neg_inj] at hab
    exact hinj ha hb hab
  have h2 := card_exceptional_le hF' hGd V hVG hVJ' hinj'
  calc (V.filter fun v => ¬ HasWitnesses F G V v).card
      ≤ ((V.filter fun v => Disjoint (lowerComp F G v) (V : Set Plane)) ∪
          (V.filter fun v => Disjoint (lowerComp (-F) G v) (V : Set Plane))).card :=
        Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (3 * d + 1) ^ 2 + (3 * d + 1) ^ 2 := Nat.add_le_add h1 h2
    _ = 2 * (3 * d + 1) ^ 2 := by ring

end ConnectingTheDots
