import ConnectingTheDots.Dim

/-!
# Generic configurations (repaired Lemma II.2.1)

The paper's genericity lemma asks, for every `k_d`-point subset, for an interpolating curve that
is nonsingular at *all* its real points, and proves density through discriminants and the Fermat
curve.  The argument of Part II only uses two weaker properties, which we call `GenericAt d S`:

* `InterpOK`: every subset `T ⊆ S` with `|T| ≤ N_d` imposes independent conditions on `𝒱_d`
  (interpolation on `T` by polynomials of degree `≤ d` is always solvable);
* `SmoothOK`: for every `T ⊆ S` with `|T| ≤ k_d` and `b ∈ T`, some member of `𝒱_d` vanishing on
  `T` has nonzero gradient at `b`.  For `|T| = k_d` this says that the interpolating curve is
  nonsingular at the marked points.

(Nonsingularity elsewhere on the curve is not needed: our separation lemma does not use it.)

`exists_generic_near`: every labelled configuration can be approximated by injective
configurations that are generic at all degrees `1 ≤ d ≤ dmax`.  The proof adds the points one at
a time: at each step the bad positions for the new point lie in the zero set of a nonzero
polynomial, which has empty interior.
-/

open MvPolynomial Set Finset Module

namespace ConnectingTheDots

/-- Interpolation by `𝒱_d` on `T` is solvable for all data. -/
def InterpOK (d : ℕ) (T : Finset Plane) : Prop :=
  ∀ f : Plane → ℝ, ∃ Q : Poly, Q.totalDegree ≤ d ∧ ∀ t ∈ T, eval t Q = f t

/-- Some member of `𝒱_d` vanishing on `T` has nonzero gradient at `b`. -/
def SmoothOK (d : ℕ) (T : Finset Plane) (b : Plane) : Prop :=
  ∃ Q : Poly, Q.totalDegree ≤ d ∧ (∀ t ∈ T, eval t Q = 0) ∧ grad Q b ≠ 0

/-- Genericity of a finite set of points at degree `d`. -/
def GenericAt (d : ℕ) (S : Finset Plane) : Prop :=
  (∀ T ⊆ S, T.card ≤ Nd d → InterpOK d T) ∧
    (∀ T ⊆ S, T.card ≤ kd d → ∀ b ∈ T, SmoothOK d T b)

lemma GenericAt.mono {d : ℕ} {S S' : Finset Plane} (h : GenericAt d S) (hS : S' ⊆ S) :
    GenericAt d S' :=
  ⟨fun T hT hc => h.1 T (hT.trans hS) hc, fun T hT hc => h.2 T (hT.trans hS) hc⟩

lemma genericAt_empty (d : ℕ) : GenericAt d ∅ := by
  refine ⟨fun T hT _ => ?_, fun T hT _ b hb => ?_⟩
  · rw [Finset.subset_empty] at hT
    subst hT
    exact fun f => ⟨0, by simp, by simp⟩
  · rw [Finset.subset_empty] at hT
    subst hT
    simp at hb

/-! ### Evaluation maps and annihilators -/

/-- Evaluation of `𝒱_d` on a finite set `T`. -/
noncomputable def evalMap (d : ℕ) (T : Finset Plane) : Vd d →ₗ[ℝ] (T → ℝ) :=
  LinearMap.pi fun t : T => (aeval (t : Plane)).toLinearMap ∘ₗ (Vd d).subtype

lemma evalMap_apply (d : ℕ) (T : Finset Plane) (P : Vd d) (t : T) :
    evalMap d T P t = eval (t : Plane) (P : Poly) := by
  simp [evalMap]

lemma mem_ker_evalMap {d : ℕ} {T : Finset Plane} {P : Vd d} :
    P ∈ LinearMap.ker (evalMap d T) ↔ ∀ t ∈ T, eval t (P : Poly) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h t ht
    have := congrFun h ⟨t, ht⟩
    rwa [evalMap_apply] at this
  · intro h
    funext t
    rw [evalMap_apply]
    exact h t t.2

lemma finrank_ker_evalMap_ge (d : ℕ) (T : Finset Plane) :
    Nd d - T.card ≤ finrank ℝ (LinearMap.ker (evalMap d T)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap d T)
  have h2 : finrank ℝ (LinearMap.range (evalMap d T)) ≤ T.card := by
    calc finrank ℝ (LinearMap.range (evalMap d T)) ≤ finrank ℝ (T → ℝ) := Submodule.finrank_le _
      _ = T.card := by rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [finrank_Vd_eq_Nd] at h1
  omega

lemma evalMap_surjective {d : ℕ} {T : Finset Plane} (h : InterpOK d T) :
    Function.Surjective (evalMap d T) := by
  classical
  intro g
  obtain ⟨Q, hQd, hQ⟩ := h (fun z => if hz : z ∈ T then g ⟨z, hz⟩ else 0)
  refine ⟨⟨Q, mem_Vd.mpr hQd⟩, ?_⟩
  funext t
  rw [evalMap_apply, hQ t t.2]
  simp

lemma finrank_ker_evalMap_eq {d : ℕ} {T : Finset Plane} (h : InterpOK d T) :
    finrank ℝ (LinearMap.ker (evalMap d T)) = Nd d - T.card := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalMap d T)
  rw [LinearMap.range_eq_top.mpr (evalMap_surjective h), finrank_top,
    finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_Vd_eq_Nd] at h1
  omega

/-- If `InterpOK d T` and `|T| = N_d - 1`, any two nonzero polynomials of degree `≤ d` vanishing
on `T` are proportional. -/
lemma proportional_of_interpOK {d : ℕ} {T : Finset Plane} (h : InterpOK d T)
    (hcard : T.card + 1 = Nd d) {P Q : Poly} (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hP0 : ∀ t ∈ T, eval t P = 0) (hQ0 : ∀ t ∈ T, eval t Q = 0) (hQne : Q ≠ 0) :
    ∃ c : ℝ, P = C c * Q := by
  have hrank : finrank ℝ (LinearMap.ker (evalMap d T)) = 1 := by
    rw [finrank_ker_evalMap_eq h]; omega
  set Q' : LinearMap.ker (evalMap d T) := ⟨⟨Q, mem_Vd.mpr hQ⟩, mem_ker_evalMap.mpr hQ0⟩
  set P' : LinearMap.ker (evalMap d T) := ⟨⟨P, mem_Vd.mpr hP⟩, mem_ker_evalMap.mpr hP0⟩
  have hQ'ne : Q' ≠ 0 := by
    intro h0
    apply hQne
    have := congrArg (fun x : LinearMap.ker (evalMap d T) => ((x : Vd d) : Poly)) h0
    simpa [Q'] using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' Q' hQ'ne).mp hrank P'
  refine ⟨c, ?_⟩
  have := congrArg (fun x : LinearMap.ker (evalMap d T) => ((x : Vd d) : Poly)) hc
  simp only [SetLike.val_smul, P', Q'] at this
  rw [← this, smul_eq_C_mul]

/-- If `InterpOK d T` and `|T| = N_d`, only the zero polynomial of degree `≤ d` vanishes on `T`. -/
lemma eq_zero_of_interpOK {d : ℕ} {T : Finset Plane} (h : InterpOK d T) (hcard : T.card = Nd d)
    {P : Poly} (hP : P.totalDegree ≤ d) (hP0 : ∀ t ∈ T, eval t P = 0) : P = 0 := by
  have hrank : finrank ℝ (LinearMap.ker (evalMap d T)) = 0 := by
    rw [finrank_ker_evalMap_eq h]; omega
  have hbot := Submodule.finrank_eq_zero.mp hrank
  have hmem : (⟨P, mem_Vd.mpr hP⟩ : Vd d) ∈ LinearMap.ker (evalMap d T) := mem_ker_evalMap.mpr hP0
  rw [hbot, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- A nonzero polynomial of degree `≤ d` vanishing on `T`, when `|T| < N_d`. -/
lemma exists_ne_zero_vanishing {d : ℕ} {T : Finset Plane} (hT : T.card < Nd d) :
    ∃ A : Poly, A ≠ 0 ∧ A.totalDegree ≤ d ∧ ∀ t ∈ T, eval t A = 0 := by
  have hpos : 0 < finrank ℝ (LinearMap.ker (evalMap d T)) :=
    lt_of_lt_of_le (by omega) (finrank_ker_evalMap_ge d T)
  have hne : LinearMap.ker (evalMap d T) ≠ ⊥ := by
    intro h; rw [← Submodule.finrank_eq_zero] at h; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨(x : Poly), fun h0 => hx0 (Subtype.ext h0), mem_Vd.mp x.2, mem_ker_evalMap.mp hx⟩

/-! ### Properties that hold outside the zero set of a nonzero polynomial -/

/-- `P q` holds for every `q` outside the zero set of some nonzero polynomial. -/
def Generically (P : Plane → Prop) : Prop := ∃ R : Poly, R ≠ 0 ∧ ∀ q, eval q R ≠ 0 → P q

lemma Generically.mono {P Q : Plane → Prop} (h : Generically P) (hPQ : ∀ q, P q → Q q) :
    Generically Q := by
  obtain ⟨R, hR, hRP⟩ := h
  exact ⟨R, hR, fun q hq => hPQ q (hRP q hq)⟩

lemma Generically.and {P Q : Plane → Prop} (hP : Generically P) (hQ : Generically Q) :
    Generically fun q => P q ∧ Q q := by
  obtain ⟨R₁, hR₁, h₁⟩ := hP
  obtain ⟨R₂, hR₂, h₂⟩ := hQ
  refine ⟨R₁ * R₂, mul_ne_zero hR₁ hR₂, fun q hq => ?_⟩
  rw [map_mul] at hq
  exact ⟨h₁ q (left_ne_zero_of_mul hq), h₂ q (right_ne_zero_of_mul hq)⟩

lemma generically_true : Generically fun _ => True := ⟨1, one_ne_zero, fun _ _ => trivial⟩

lemma generically_finset_forall {ι : Type*} (s : Finset ι) {P : ι → Plane → Prop}
    (h : ∀ i ∈ s, Generically (P i)) : Generically fun q => ∀ i ∈ s, P i q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact generically_true.mono (fun q _ i hi => absurd hi (Finset.notMem_empty i))
  | insert a s ha ih =>
    have hs : Generically fun q => ∀ i ∈ s, P i q :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ((h a (Finset.mem_insert_self a s)).and hs).mono fun q hq i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq.1
    · exact hq.2 i hi

lemma Generically.exists_near {P : Plane → Prop} (h : Generically P) (p : Plane) {ε : ℝ}
    (hε : 0 < ε) : ∃ q, dist q p < ε ∧ P q := by
  obtain ⟨R, hR, hRP⟩ := h
  obtain ⟨q, hq, hqR⟩ := exists_mem_ball_not_mem_zeroSet hR p hε
  exact ⟨q, hq, hRP q hqR⟩

lemma generically_notMem (S : Finset Plane) : Generically fun q => q ∉ S := by
  refine ⟨∏ s ∈ S, (X 0 - C (s 0)), ?_, fun q hq hqS => ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro s _ h0
    have := congrArg (eval (fun i => if i = 0 then s 0 + 1 else 0)) h0
    simp at this
  · rw [eval_prod] at hq
    exact hq (Finset.prod_eq_zero hqS (by simp))

/-! ### The three perturbation lemmas -/

lemma generically_interpOK {d : ℕ} {T : Finset Plane} (h : InterpOK d T) (hT : T.card < Nd d) :
    Generically fun q => InterpOK d (insert q T) := by
  obtain ⟨A, hA0, hAd, hAT⟩ := exists_ne_zero_vanishing hT
  refine ⟨A, hA0, fun q hq f => ?_⟩
  obtain ⟨Q₀, hQ₀d, hQ₀⟩ := h f
  refine ⟨Q₀ + C ((f q - eval q Q₀) / eval q A) * A, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le hQ₀d ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hAd
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp only [map_add, map_mul, eval_C]
      field_simp
      ring
    · simp only [map_add, map_mul, eval_C, hAT t ht, mul_zero, add_zero]
      exact hQ₀ t ht

lemma generically_smoothOK_old {d : ℕ} {T : Finset Plane} {b : Plane} (h : SmoothOK d T b)
    (hT : T.card + 2 ≤ Nd d) : Generically fun q => SmoothOK d (insert q T) b := by
  obtain ⟨Q₀, hQ₀d, hQ₀T, hQ₀b⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, eval b (pderiv i Q₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ₀b (funext fun i => hcon i)
  -- the functional `R ↦ ∂ᵢR(b)` on `𝒱_d`
  set K := LinearMap.ker (evalMap d T) with hKdef
  let ψ : Vd d →ₗ[ℝ] ℝ := (aeval b).toLinearMap ∘ₗ (pderiv i).toLinearMap ∘ₗ (Vd d).subtype
  have hψ : ∀ x : Vd d, ψ x = eval b (pderiv i (x : Poly)) := by intro x; simp [ψ]
  have hK : 2 ≤ finrank ℝ K := le_trans (by omega) (finrank_ker_evalMap_ge d T)
  have hL : Nd d - 1 ≤ finrank ℝ (LinearMap.ker ψ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have h2 : finrank ℝ (LinearMap.range ψ) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    rw [finrank_Vd_eq_Nd] at h1
    omega
  have hsup : finrank ℝ (K ⊔ LinearMap.ker ψ : Submodule ℝ (Vd d)) ≤ Nd d :=
    (Submodule.finrank_le _).trans (finrank_Vd_eq_Nd d).le
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker ψ)
  have hne : (K ⊓ LinearMap.ker ψ) ≠ ⊥ := by
    intro h; rw [← Submodule.finrank_eq_zero] at h; omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set B : Poly := (y : Poly) with hBdef
  have hB0 : B ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
  have hBd : B.totalDegree ≤ d := mem_Vd.mp y.2
  have hBT : ∀ t ∈ T, eval t B = 0 := mem_ker_evalMap.mp (Submodule.mem_inf.mp hy).1
  have hBb : eval b (pderiv i B) = 0 := by
    have := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hy).2
    rwa [hψ] at this
  refine ⟨B, hB0, fun q hq => ⟨Q₀ - C (eval q Q₀ / eval q B) * B, ?_, ?_, ?_⟩⟩
  · refine (totalDegree_sub _ _).trans (max_le hQ₀d ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hBd
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp only [map_sub, map_mul, eval_C]
      field_simp
      ring
    · simp [hQ₀T t ht, hBT t ht]
  · intro h0
    have := congrFun h0 i
    simp only [grad, map_sub, map_mul, pderiv_C, zero_mul, zero_add, Derivation.leibniz,
      smul_eq_mul, eval_C, hBb, mul_zero, sub_zero, add_zero, Pi.zero_apply] at this
    exact hi this

lemma generically_smoothOK_new {d : ℕ} {T : Finset Plane} (hT : T.card + 2 ≤ Nd d) :
    Generically fun q => SmoothOK d (insert q T) q := by
  set K := LinearMap.ker (evalMap d T) with hKdef
  have hK : 2 ≤ finrank ℝ K := le_trans (by omega) (finrank_ker_evalMap_ge d T)
  have hne : K ≠ ⊥ := by intro h; rw [← Submodule.finrank_eq_zero] at h; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnotle : ¬ K ≤ ℝ ∙ x := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx0] at this
    omega
  obtain ⟨y, hyK, hyx⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  set Q₁ : Poly := (y : Poly) with hQ₁def
  set Q₂ : Poly := (x : Poly) with hQ₂def
  have hQ₂0 : Q₂ ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hindep : ¬ ∃ c : ℝ, Q₁ = C c * Q₂ := by
    rintro ⟨c, hc⟩
    apply hyx
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, smul_eq_C_mul, ← hQ₁def, ← hQ₂def, hc]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, Q₂ * pderiv i Q₁ - Q₁ * pderiv i Q₂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hindep (exists_eq_C_mul_of_wronskian hQ₂0 hcon)
  have hQ₁d : Q₁.totalDegree ≤ d := mem_Vd.mp y.2
  have hQ₂d : Q₂.totalDegree ≤ d := mem_Vd.mp x.2
  have hQ₁T : ∀ t ∈ T, eval t Q₁ = 0 := mem_ker_evalMap.mp hyK
  have hQ₂T : ∀ t ∈ T, eval t Q₂ = 0 := mem_ker_evalMap.mp hx
  refine ⟨_, hi, fun q hq => ⟨C (eval q Q₂) * Q₁ - C (eval q Q₁) * Q₂, ?_, ?_, ?_⟩⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]; exact hQ₁d
    · refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]; exact hQ₂d
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp only [map_sub, map_mul, eval_C]; ring
    · simp [hQ₁T t ht, hQ₂T t ht]
  · intro h0
    apply hq
    have := congrFun h0 i
    simp only [grad, map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      map_mul, eval_C, Pi.zero_apply] at this
    simp only [map_sub, map_mul]
    linear_combination this

/-! ### Adding one generic point -/

lemma generically_genericAt_insert {d : ℕ} {S : Finset Plane} (hS : GenericAt d S) :
    Generically fun q => GenericAt d (insert q S) := by
  classical
  have hNk : kd d + 1 = Nd d := kd_add_one d
  have h1 : Generically fun q => ∀ T' ∈ S.powerset, T'.card < Nd d → InterpOK d (insert q T') := by
    refine generically_finset_forall _ fun T' hT' => ?_
    by_cases hc : T'.card < Nd d
    · exact (generically_interpOK (hS.1 T' (Finset.mem_powerset.mp hT') hc.le) hc).mono
        fun q hq _ => hq
    · exact generically_true.mono fun q _ h => absurd h hc
  have h2 : Generically fun q => ∀ T' ∈ S.powerset, T'.card < kd d →
      SmoothOK d (insert q T') q ∧ ∀ b ∈ T', SmoothOK d (insert q T') b := by
    refine generically_finset_forall _ fun T' hT' => ?_
    by_cases hc : T'.card < kd d
    · have hc2 : T'.card + 2 ≤ Nd d := by omega
      have hnew := generically_smoothOK_new (d := d) hc2
      have hold : Generically fun q => ∀ b ∈ T', SmoothOK d (insert q T') b :=
        generically_finset_forall _ fun b hb =>
          generically_smoothOK_old (hS.2 T' (Finset.mem_powerset.mp hT') hc.le b hb) hc2
      exact (hnew.and hold).mono fun q hq _ => hq
    · exact generically_true.mono fun q _ h => absurd h hc
  refine ((generically_notMem S).and (h1.and h2)).mono fun q ⟨hqS, hI, hSm⟩ => ⟨?_, ?_⟩
  · intro T hT hcard
    by_cases hqT : q ∈ T
    · have hT' : T.erase q ∈ S.powerset := by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨hxq, hxT⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hT hxT) with h | h
        · exact absurd h hxq
        · exact h
      have hc : (T.erase q).card < Nd d := by
        rw [Finset.card_erase_of_mem hqT]; omega
      have := hI _ hT' hc
      rwa [Finset.insert_erase hqT] at this
    · have hTS : T ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp (hT hx) with h | h
        · exact absurd (h ▸ hx) hqT
        · exact h
      exact hS.1 T hTS hcard
  · intro T hT hcard b hb
    by_cases hqT : q ∈ T
    · have hT' : T.erase q ∈ S.powerset := by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨hxq, hxT⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hT hxT) with h | h
        · exact absurd h hxq
        · exact h
      have hc : (T.erase q).card < kd d := by
        rw [Finset.card_erase_of_mem hqT]
        have : 0 < T.card := Finset.card_pos.mpr ⟨q, hqT⟩
        omega
      obtain ⟨hnew, hold⟩ := hSm _ hT' hc
      rw [Finset.insert_erase hqT] at hnew hold
      by_cases hbq : b = q
      · rw [hbq]; exact hnew
      · exact hold b (Finset.mem_erase.mpr ⟨hbq, hb⟩)
    · have hTS : T ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp (hT hx) with h | h
        · exact absurd (h ▸ hx) hqT
        · exact h
      exact hS.2 T hTS hcard b hb

/-- Genericity at all degrees `1 ≤ d ≤ dmax`. -/
def GenericUpTo (dmax : ℕ) (S : Finset Plane) : Prop := ∀ d, 1 ≤ d → d ≤ dmax → GenericAt d S

lemma GenericUpTo.mono {dmax : ℕ} {S S' : Finset Plane} (h : GenericUpTo dmax S) (hS : S' ⊆ S) :
    GenericUpTo dmax S' := fun d h1 h2 => (h d h1 h2).mono hS

lemma GenericUpTo.of_le {dmax dmax' : ℕ} {S : Finset Plane} (h : GenericUpTo dmax S)
    (hle : dmax' ≤ dmax) : GenericUpTo dmax' S := fun d h1 h2 => h d h1 (h2.trans hle)

lemma exists_generic_insert {dmax : ℕ} {S : Finset Plane} (hS : GenericUpTo dmax S) (p : Plane)
    {ε : ℝ} (hε : 0 < ε) : ∃ q, q ∉ S ∧ dist q p < ε ∧ GenericUpTo dmax (insert q S) := by
  have hall : Generically fun q => q ∉ S ∧ ∀ d ∈ Finset.Icc 1 dmax, GenericAt d (insert q S) :=
    (generically_notMem S).and (generically_finset_forall _ fun d hd =>
      generically_genericAt_insert (hS d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2))
  obtain ⟨q, hqp, hqS, hq⟩ := hall.exists_near p hε
  exact ⟨q, hqS, hqp, fun d h1 h2 => hq d (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

/-- **Density of generic configurations.**  Every labelled `n`-point configuration is approximated
within `ε` by an injective configuration that is generic at all degrees `1 ≤ d ≤ dmax`. -/
theorem exists_generic_near (dmax : ℕ) : ∀ {n : ℕ} (p : Fin n → Plane) {ε : ℝ}, 0 < ε →
    ∃ q : Fin n → Plane, Function.Injective q ∧ (∀ i, dist (q i) (p i) < ε) ∧
      GenericUpTo dmax (Finset.univ.image q) := by
  intro n
  induction n with
  | zero =>
    intro p ε hε
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro d _ _
    have : (Finset.univ.image (Fin.elim0 : Fin 0 → Plane)) = ∅ := by simp
    rw [this]
    exact genericAt_empty d
  | succ n ih =>
    intro p ε hε
    obtain ⟨q', hq'inj, hq'p, hq'gen⟩ := ih (fun i => p (Fin.castSucc i)) hε
    obtain ⟨r, hrS, hrp, hrgen⟩ := exists_generic_insert hq'gen (p (Fin.last n)) hε
    refine ⟨Fin.snoc q' r, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij ▸ Finset.mem_image_of_mem q' (Finset.mem_univ j)) hrS
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij ▸ Finset.mem_image_of_mem q' (Finset.mem_univ i)) hrS
        | cast j =>
          simp only [Fin.snoc_castSucc] at hij
          rw [hq'inj hij]
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hrp
      | cast i => simpa using hq'p i
    · have himg : Finset.univ.image (Fin.snoc q' r : Fin (n + 1) → Plane) =
          insert r (Finset.univ.image q') := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last => left; simp
          | cast i => right; exact ⟨i, by simp⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨Fin.last n, by simp⟩
          · exact ⟨Fin.castSucc i, by simp⟩
      rw [himg]
      exact hrgen

end ConnectingTheDots
