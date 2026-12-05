import ConnectingTheDots.Generic
import ConnectingTheDots.WitnessesCount
import ConnectingTheDots.Separation

/-!
# One removal step (Proposition II.4.1)

Let `S` be generic at degree `d` with `m = |S| ≥ k + 1`, `k = k_d`.  There are `S' ⊆ S` and a
nonzero `Q ∈ 𝒱_d` with
`m - |S'| ≥ k (1 - 2(3d+1)² / (m - k + 1))`
such that whenever a preconnected set `K` contains `S'`, some preconnected `K' ⊆ K ∪ Z(Q)`
contains `S`.

For each `(k-1)`-subset `B` we choose a basis `F, G` of the pencil of curves through `B` with `G`
nonzero at every other point; the two-witnesses lemma applies to `r = F/G` on `S \ B`.  Averaging
over `k`-subsets `A` gives one `A` with many *good* points `v ∈ A`: some path between two points of
`S \ A` crosses the interpolating curve `Z(Q_A)` only at `v`, changing sign there.  By the
separation lemma every preconnected set containing `S \ A` meets the component of `Z(Q_A)`
through each good point.
-/

open MvPolynomial Set Finset Module

namespace ConnectingTheDots

/-- A continuous nonvanishing function along a path has constant sign. -/
lemma path_sign_const {x y : Plane} (γ : Path x y) {f : Plane → ℝ} (hf : Continuous f)
    (hne : ∀ t, f (γ t) ≠ 0) (t t' : unitInterval) : 0 < f (γ t) * f (γ t') := by
  by_contra hcon
  push Not at hcon
  have hcont : Continuous fun τ => f (γ τ) := hf.comp γ.continuous
  rcases lt_or_gt_of_ne (hne t) with h1 | h1
  · have h2 : 0 < f (γ t') := by
      rcases lt_or_gt_of_ne (hne t') with h | h
      · nlinarith
      · exact h
    obtain ⟨τ, hτ⟩ := intermediate_value_univ t t' hcont ⟨h1.le, h2.le⟩
    exact hne τ hτ
  · have h2 : f (γ t') < 0 := by
      rcases lt_or_gt_of_ne (hne t') with h | h
      · exact h
      · nlinarith
    obtain ⟨τ, hτ⟩ := intermediate_value_univ t' t hcont ⟨h2.le, h1.le⟩
    exact hne τ hτ

/-! ### Pencils of curves through `k - 1` generic points -/

/-- A basis `F, G` of the pencil through `B` with `G` nonzero at the other points of `S`. -/
lemma exists_pencil {d : ℕ} {S B : Finset Plane} (hBS : B ⊆ S) (hgen : GenericAt d S)
    (hB : B.card + 1 = kd d) :
    ∃ F G : Poly, F.totalDegree ≤ d ∧ G.totalDegree ≤ d ∧
      (∀ b ∈ B, eval b F = 0) ∧ (∀ b ∈ B, eval b G = 0) ∧
      (∀ v ∈ S \ B, eval v G ≠ 0) ∧ (∀ a c : ℝ, C a * F + C c * G = 0 → a = 0 ∧ c = 0) := by
  classical
  have hNk := kd_add_one d
  have hBI : InterpOK d B := hgen.1 B hBS (by omega)
  set K := LinearMap.ker (evalMap d B) with hKdef
  have hK : finrank ℝ K = 2 := by rw [finrank_ker_evalMap_eq hBI]; omega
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
  have hQ₁d : Q₁.totalDegree ≤ d := mem_Vd.mp y.2
  have hQ₂d : Q₂.totalDegree ≤ d := mem_Vd.mp x.2
  have hQ₁B : ∀ b ∈ B, eval b Q₁ = 0 := mem_ker_evalMap.mp hyK
  have hQ₂B : ∀ b ∈ B, eval b Q₂ = 0 := mem_ker_evalMap.mp hx
  have hQ₂0 : Q₂ ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hind : ∀ a c : ℝ, C a * Q₁ + C c * Q₂ = 0 → a = 0 ∧ c = 0 := by
    intro a c hac
    have ha : a = 0 := by
      by_contra ha
      apply hyx
      rw [Submodule.mem_span_singleton]
      refine ⟨-c / a, Subtype.ext ?_⟩
      rw [Submodule.coe_smul, smul_eq_C_mul, ← hQ₁def, ← hQ₂def]
      have : C a * Q₁ = -(C c * Q₂) := by linear_combination hac
      have hQ₁ : Q₁ = C (-c / a) * Q₂ := by
        have hCa : C a * Q₁ = C a * (C (-c / a) * Q₂) := by
          rw [this, ← mul_assoc, ← C_mul]
          field_simp
          simp [C_neg]
        exact mul_left_cancel₀ (by simpa using ha) hCa
      exact hQ₁.symm
    subst ha
    refine ⟨rfl, ?_⟩
    simp only [C_0, zero_mul, zero_add, mul_eq_zero, hQ₂0, or_false] at hac
    exact MvPolynomial.C_eq_zero.mp hac
  -- no point of `S \ B` is a base point of the whole pencil
  have hnotboth : ∀ v ∈ S \ B, ¬ (eval v Q₁ = 0 ∧ eval v Q₂ = 0) := by
    intro v hv ⟨h1, h2⟩
    obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv
    have hI : InterpOK d (insert v B) :=
      hgen.1 _ (Finset.insert_subset hvS hBS) (by rw [Finset.card_insert_of_notMem hvB]; omega)
    have hc : (insert v B).card + 1 = Nd d := by rw [Finset.card_insert_of_notMem hvB]; omega
    obtain ⟨c, hc'⟩ := proportional_of_interpOK hI hc hQ₁d hQ₂d
      (fun t ht => by rcases Finset.mem_insert.mp ht with rfl | ht; exacts [h1, hQ₁B t ht])
      (fun t ht => by rcases Finset.mem_insert.mp ht with rfl | ht; exacts [h2, hQ₂B t ht]) hQ₂0
    have := hind 1 (-c) (by rw [C_1, one_mul, hc', C_neg]; ring)
    exact one_ne_zero this.1
  -- choose `t` avoiding finitely many values
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S \ B).image fun v => -eval v Q₂ / eval v Q₁)
  refine ⟨Q₁, Q₂ + C t * Q₁, hQ₁d, ?_, hQ₁B, ?_, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le hQ₂d ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hQ₁d
  · intro b hb; simp [hQ₁B b hb, hQ₂B b hb]
  · intro v hv h0
    simp only [map_add, map_mul, eval_C] at h0
    by_cases h1 : eval v Q₁ = 0
    · rw [h1, mul_zero, add_zero] at h0
      exact hnotboth v hv ⟨h1, h0⟩
    · apply ht
      refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
      field_simp
      linarith
  · intro a c hac
    have h := hind (a + c * t) c (by rw [C_add, C_mul]; linear_combination hac)
    have hc : c = 0 := h.2
    refine ⟨?_, hc⟩
    have := h.1
    rw [hc, zero_mul, add_zero] at this
    exact this

/-! ### Good points -/

/-- `v` is a good point for the `k`-subset `A` with interpolating polynomial `QA`: a path between
two points of `S \ A` crosses `Z(QA)` only at `v`, where `QA` changes sign. -/
def Good (S A : Finset Plane) (QA : Poly) (v : Plane) : Prop :=
  ∃ u ∈ S, u ∉ A ∧ ∃ w ∈ S, w ∉ A ∧ ∃ γ : Path u w, ∃ s : unitInterval, γ s = v ∧
    (((∀ t, t < s → eval (γ t) QA < 0) ∧ (∀ t, s < t → 0 < eval (γ t) QA)) ∨
     ((∀ t, t < s → 0 < eval (γ t) QA) ∧ (∀ t, s < t → eval (γ t) QA < 0)))

/-- Witnesses for `v` in the pencil through `B` make `v` a good point of `A = B ∪ {v}`. -/
lemma good_of_hasWitnesses {d : ℕ} {S B : Finset Plane} {F G QA : Poly} {v : Plane}
    (hvS : v ∈ S) (hvB : v ∉ B) (hGv : eval v G ≠ 0)
    (hprop : ∃ c : ℝ, c ≠ 0 ∧ QA = C c * (F - C (ratio F G v) * G))
    (hw : HasWitnesses F G (S \ B) v) : Good S (insert v B) QA v := by
  obtain ⟨c, hc0, hQA⟩ := hprop
  obtain ⟨u, huV, huv, w, hwV, hwv, γ, s, hγs, hlt, hgt⟩ := hw
  obtain ⟨huS, huB⟩ := Finset.mem_sdiff.mp huV
  obtain ⟨hwS, hwB⟩ := Finset.mem_sdiff.mp hwV
  have hGγ : ∀ t, eval (γ t) G ≠ 0 := by
    intro t
    rcases lt_trichotomy t s with h | h | h
    · exact (hlt t h).1
    · rw [h, hγs]; exact hGv
    · exact (hgt t h).1
  have hsign : ∀ t, 0 < eval (γ t) G * eval v G := by
    intro t
    have := path_sign_const γ (MvPolynomial.continuous_eval G) hGγ t s
    rwa [hγs] at this
  have hval : ∀ t, eval (γ t) QA = c * eval (γ t) G * (ratio F G (γ t) - ratio F G v) := by
    intro t
    rw [hQA]
    simp only [map_mul, map_sub, eval_C, ratio]
    field_simp [hGγ t]
  refine ⟨u, huS, ?_, w, hwS, ?_, γ, s, hγs, ?_⟩
  · intro h; rcases Finset.mem_insert.mp h with h | h; exacts [huv h, huB h]
  · intro h; rcases Finset.mem_insert.mp h with h | h; exacts [hwv h, hwB h]
  · have hc2 : 0 < c ^ 2 := by positivity
    have hprod : ∀ t, 0 < (c * eval (γ t) G) * (c * eval v G) := by
      intro t
      have := mul_pos hc2 (hsign t)
      nlinarith
    rcases lt_or_gt_of_ne (mul_ne_zero hc0 hGv) with hneg | hpos
    · have ha : ∀ t, c * eval (γ t) G < 0 := fun t =>
        ((pos_and_pos_or_neg_and_neg_of_mul_pos (hprod t)).resolve_left
          (fun h => absurd h.2 (not_lt.mpr hneg.le))).1
      right
      constructor
      · intro t ht
        rw [hval]
        exact mul_pos_of_neg_of_neg (ha t) (by linarith [(hlt t ht).2])
      · intro t ht
        rw [hval]
        exact mul_neg_of_neg_of_pos (ha t) (by linarith [(hgt t ht).2])
    · have ha : ∀ t, 0 < c * eval (γ t) G := fun t =>
        ((pos_and_pos_or_neg_and_neg_of_mul_pos (hprod t)).resolve_right
          (fun h => absurd h.2 (not_lt.mpr hpos.le))).1
      left
      constructor
      · intro t ht
        rw [hval]
        exact mul_neg_of_pos_of_neg (ha t) (by linarith [(hlt t ht).2])
      · intro t ht
        rw [hval]
        exact mul_pos (ha t) (by linarith [(hgt t ht).2])

/-! ### Double counting -/

lemma sum_card_filter_powersetCard {S : Finset Plane} {k : ℕ} (hk : 1 ≤ k)
    (P : Finset Plane → Plane → Prop) [∀ A v, Decidable (P A v)] :
    ∑ A ∈ S.powersetCard k, (A.filter (P A)).card =
      ∑ B ∈ S.powersetCard (k - 1), ((S \ B).filter fun v => P (insert v B) v).card := by
  classical
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun y _ => ⟨insert y.2 y.1, y.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨A, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx ⊢
    obtain ⟨⟨hAS, hAk⟩, hvA, hP⟩ := hx
    refine ⟨⟨(Finset.erase_subset v A).trans hAS, by rw [Finset.card_erase_of_mem hvA, hAk]⟩,
      Finset.mem_sdiff.mpr ⟨hAS hvA, Finset.notMem_erase v A⟩, ?_⟩
    rwa [Finset.insert_erase hvA]
  · rintro ⟨B, v⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hy ⊢
    obtain ⟨⟨hBS, hBk⟩, hv, hP⟩ := hy
    obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv
    exact ⟨⟨Finset.insert_subset hvS hBS, by rw [Finset.card_insert_of_notMem hvB, hBk]; omega⟩,
      Finset.mem_insert_self v B, hP⟩
  · rintro ⟨A, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter] at hx
    simp [Finset.insert_erase hx.2.1]
  · rintro ⟨B, v⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff] at hy
    simp [Finset.erase_insert hy.2.1.2]

/-! ### The removal step -/

/-- **Proposition II.4.1 (one removal step).** -/
theorem removal_step {d : ℕ} (hd : 1 ≤ d) {S : Finset Plane} (hgen : GenericAt d S)
    (hm : kd d + 1 ≤ S.card) :
    ∃ S' ⊆ S, ∃ Q : Poly, Q ≠ 0 ∧ Q.totalDegree ≤ d ∧
      (kd d : ℝ) * (1 - 2 * (3 * d + 1 : ℝ) ^ 2 / ((S.card : ℝ) - kd d + 1)) ≤
        (S.card : ℝ) - S'.card ∧
      ∀ K : Set Plane, IsPreconnected K → (S' : Set Plane) ⊆ K →
        ∃ K' : Set Plane, IsPreconnected K' ∧ (S : Set Plane) ⊆ K' ∧ K' ⊆ K ∪ zeroSet Q := by
  classical
  set k := kd d with hkdef
  set m := S.card with hmdef
  have hNk : k + 1 = Nd d := kd_add_one d
  have hk2 : 2 ≤ k := by
    have := kd_mul_two d
    rw [← hkdef] at this
    nlinarith
  -- an interpolating polynomial for every `k`-subset
  have hQA : ∀ A : Finset Plane, ∃ QA : Poly, A.card = k →
      QA ≠ 0 ∧ QA.totalDegree ≤ d ∧ ∀ a ∈ A, eval a QA = 0 := by
    intro A
    by_cases hA : A.card = k
    · obtain ⟨QA, h1, h2, h3⟩ := exists_ne_zero_vanishing (d := d) (T := A) (by omega)
      exact ⟨QA, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hA⟩
  choose QA hQA using hQA
  -- for each `(k-1)`-subset, few points of `S \ B` fail to be good
  set b : ℕ := 2 * (3 * d + 1) ^ 2 with hbdef
  have hbad : ∀ B ∈ S.powersetCard (k - 1),
      (S \ B).card ≤ ((S \ B).filter fun v => Good S (insert v B) (QA (insert v B)) v).card + b := by
    intro B hB
    obtain ⟨hBS, hBk⟩ := Finset.mem_powersetCard.mp hB
    obtain ⟨F, G, hFd, hGd, hFB, hGB, hGv, hind⟩ := exists_pencil hBS hgen (by omega)
    set V := S \ B with hVdef
    -- the curves `Q_v = F - r(v) G`
    have hQv0 : ∀ v ∈ V, F - C (ratio F G v) * G ≠ 0 := by
      intro v _ h0
      have := hind 1 (-ratio F G v) (by rw [C_1, one_mul, C_neg]; linear_combination h0)
      exact one_ne_zero this.1
    have hQvd : ∀ v, (F - C (ratio F G v) * G).totalDegree ≤ d := by
      intro v
      refine (totalDegree_sub _ _).trans (max_le hFd ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact hGd
    have hQvvan : ∀ v ∈ V, ∀ a ∈ insert v B, eval a (F - C (ratio F G v) * G) = 0 := by
      intro v hv a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp only [map_sub, map_mul, eval_C, ratio]
        field_simp [hGv a hv]
        ring
      · simp [hFB a ha, hGB a ha]
    have hcardvB : ∀ v ∈ V, (insert v B).card = k := by
      intro v hv
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2]; omega
    have hIvB : ∀ v ∈ V, InterpOK d (insert v B) := fun v hv =>
      hgen.1 _ (Finset.insert_subset (Finset.mem_sdiff.mp hv).1 hBS) (by rw [hcardvB v hv]; omega)
    -- distinct values of `r`
    have hinj : Set.InjOn (ratio F G) V := by
      intro v hv v' hv' heq
      by_contra hne
      have hv'notin : v' ∉ insert v B := by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hne h.symm
        · exact (Finset.mem_sdiff.mp hv').2 h
      have hcard : (insert v' (insert v B)).card = Nd d := by
        rw [Finset.card_insert_of_notMem hv'notin, hcardvB v hv]; omega
      have hI : InterpOK d (insert v' (insert v B)) := hgen.1 _
        (Finset.insert_subset (Finset.mem_sdiff.mp hv').1
          (Finset.insert_subset (Finset.mem_sdiff.mp hv).1 hBS)) hcard.le
      apply hQv0 v hv
      apply eq_zero_of_interpOK hI hcard (hQvd v)
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have := hQvvan a hv' a (Finset.mem_insert_self a B)
        rwa [← heq] at this
      · exact hQvvan v hv a ha
    -- regularity
    have hJ : ∀ v ∈ V, wron F G v ≠ 0 := by
      intro v hv
      have hsm : SmoothOK d (insert v B) v :=
        hgen.2 _ (Finset.insert_subset (Finset.mem_sdiff.mp hv).1 hBS) (by rw [hcardvB v hv])
          v (Finset.mem_insert_self v B)
      obtain ⟨Q, hQd, hQvan, hQgrad⟩ := hsm
      obtain ⟨c, hc⟩ := proportional_of_interpOK (hIvB v hv) (by rw [hcardvB v hv]; omega)
        hQd (hQvd v) hQvan (hQvvan v hv) (hQv0 v hv)
      intro hw
      apply hQgrad
      funext i
      have hwi := congrFun hw i
      simp only [wron, Pi.zero_apply] at hwi
      have hG := hGv v hv
      have key : eval v (pderiv i Q) = c / eval v G *
          (eval v G * eval v (pderiv i F) - eval v F * eval v (pderiv i G)) := by
        rw [hc]
        simp only [pderiv_mul, pderiv_C, map_sub, zero_mul, zero_add, map_mul, eval_C, ratio]
        field_simp
      simp only [grad, Pi.zero_apply]
      rw [key, hwi, mul_zero]
    -- the witnesses lemma
    have hcount := card_not_hasWitnesses_le hFd hGd V hGv hJ hinj
    have hsub : V.filter (fun v => ¬ Good S (insert v B) (QA (insert v B)) v) ⊆
        V.filter fun v => ¬ HasWitnesses F G V v := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, fun hw => hv.2 ?_⟩
      obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv.1
      obtain ⟨hQA0, hQAd, hQAvan⟩ := hQA (insert v B) (hcardvB v hv.1)
      obtain ⟨c, hc⟩ := proportional_of_interpOK (hIvB v hv.1) (by rw [hcardvB v hv.1]; omega)
        hQAd (hQvd v) hQAvan (hQvvan v hv.1) (hQv0 v hv.1)
      have hc0 : c ≠ 0 := by rintro rfl; rw [C_0, zero_mul] at hc; exact hQA0 hc
      exact good_of_hasWitnesses (d := d) hvS hvB (hGv v hv.1) ⟨c, hc0, hc⟩ hw
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := V) (fun v => Good S (insert v B) (QA (insert v B)) v)
    have := Finset.card_le_card hsub
    omega
  -- double counting and averaging
  set 𝒜 := S.powersetCard k with h𝒜def
  set ℬ := S.powersetCard (k - 1) with hℬdef
  have hdouble := sum_card_filter_powersetCard (S := S) (k := k) (by omega)
    (fun A v => Good S A (QA A) v)
  have hℬcard : ∀ B ∈ ℬ, (S \ B).card = m - (k - 1) := by
    intro B hB
    obtain ⟨hBS, hBk⟩ := Finset.mem_powersetCard.mp hB
    rw [Finset.card_sdiff_of_subset hBS, hBk]
  have hsumℬ : ∑ B ∈ ℬ, ((m - (k - 1) : ℕ) : ℝ) - ∑ _B ∈ ℬ, (b : ℝ) ≤
      ∑ B ∈ ℬ, (((S \ B).filter fun v => Good S (insert v B) (QA (insert v B)) v).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun B hB => ?_
    have := hbad B hB
    rw [hℬcard B hB] at this
    have h' : ((m - (k - 1) : ℕ) : ℝ) ≤
        (((S \ B).filter fun v => Good S (insert v B) (QA (insert v B)) v).card : ℝ) + b := by
      exact_mod_cast this
    linarith
  have hchoose : (m.choose (k - 1) : ℝ) * ((m : ℝ) - k + 1) = (m.choose k : ℝ) * k := by
    have h := Nat.choose_succ_right_eq m (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have h' : ((m.choose k * k : ℕ) : ℝ) = ((m.choose (k - 1) * (m - (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : k - 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k)] at h'
    linarith
  have h𝒜ne : 𝒜.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  have hmk : (0 : ℝ) < (m : ℝ) - k + 1 := by
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
    linarith
  set X : ℝ := (k : ℝ) * (1 - (b : ℝ) / ((m : ℝ) - k + 1)) with hXdef
  have hsumX : ∑ _A ∈ 𝒜, X ≤ ∑ A ∈ 𝒜, ((A.filter fun v => Good S A (QA A) v).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    have hd' : (∑ A ∈ 𝒜, ((A.filter fun v => Good S A (QA A) v).card : ℝ)) =
        ∑ B ∈ ℬ, (((S \ B).filter fun v => Good S (insert v B) (QA (insert v B)) v).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hd']
    refine le_trans ?_ hsumℬ
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_powersetCard,
      Nat.cast_sub (by omega : k - 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k)]
    rw [hXdef]
    have : (m.choose k : ℝ) * ((k : ℝ) * (1 - (b : ℝ) / ((m : ℝ) - k + 1))) =
        (m.choose k : ℝ) * k - (m.choose (k - 1) : ℝ) * b := by
      field_simp
      rw [show (m.choose k : ℝ) * k = (m.choose (k - 1) : ℝ) * ((m : ℝ) - k + 1) from hchoose.symm]
      ring
    rw [this, ← hchoose]
    push_cast
    ring_nf
    linarith
  obtain ⟨A, hA𝒜, hAX⟩ := Finset.exists_le_of_sum_le h𝒜ne hsumX
  obtain ⟨hAS, hAk⟩ := Finset.mem_powersetCard.mp hA𝒜
  obtain ⟨hQA0, hQAd, hQAvan⟩ := hQA A hAk
  set Gd := A.filter fun v => Good S A (QA A) v with hGddef
  have hGdA : Gd ⊆ A := Finset.filter_subset _ _
  refine ⟨S \ Gd, Finset.sdiff_subset, QA A, hQA0, hQAd, ?_, ?_⟩
  · have hle : Gd.card ≤ S.card := Finset.card_le_card (hGdA.trans hAS)
    have hcard : (S \ Gd).card = S.card - Gd.card := Finset.card_sdiff_of_subset (hGdA.trans hAS)
    have hX : X = (kd d : ℝ) * (1 - 2 * (3 * d + 1 : ℝ) ^ 2 / ((S.card : ℝ) - kd d + 1)) := by
      rw [hXdef, hbdef]; push_cast; ring
    rw [hcard, Nat.cast_sub hle]
    linarith [hAX]
  · intro K hK hS'K
    -- every good point's component meets `K`
    have hmeet : ∀ v ∈ Gd, (K ∩ connectedComponentIn (zeroSet (QA A)) v).Nonempty := by
      intro v hv
      obtain ⟨hvA, hgood⟩ := Finset.mem_filter.mp hv
      obtain ⟨u, huS, huA, w, hwS, hwA, γ, s, hγs, hsign⟩ := hgood
      have huK : u ∈ K := hS'K (Finset.mem_sdiff.mpr ⟨huS, fun h => huA (hGdA h)⟩)
      have hwK : w ∈ K := hS'K (Finset.mem_sdiff.mpr ⟨hwS, fun h => hwA (hGdA h)⟩)
      have hQv : eval v (QA A) = 0 := hQAvan v hvA
      rcases hsign with ⟨hlt, hgt⟩ | ⟨hlt, hgt⟩
      · exact separation (Q := fun z => eval z (QA A)) (MvPolynomial.continuous_eval _) γ s hγs hQv
          hlt hgt hK huK hwK
      · have h := separation (Q := fun z => -eval z (QA A))
          (MvPolynomial.continuous_eval _).neg γ s hγs (by simp [hQv])
          (fun t ht => by simpa using hlt t ht) (fun t ht => by simpa using hgt t ht) hK huK hwK
        have hset : {z : Plane | -eval z (QA A) = 0} = zeroSet (QA A) := by
          ext z; simp [zeroSet]
        rwa [hset] at h
    by_cases hGd0 : Gd = ∅
    · refine ⟨K, hK, ?_, subset_union_left⟩
      intro s hs
      exact hS'K (Finset.mem_sdiff.mpr ⟨hs, by rw [hGd0]; exact Finset.notMem_empty s⟩)
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGd0
    obtain ⟨x, hxK, -⟩ := hmeet v₀ hv₀
    refine ⟨⋃ v ∈ Gd, (K ∪ connectedComponentIn (zeroSet (QA A)) v), ?_, ?_, ?_⟩
    · exact isPreconnected_finset_biUnion_of_mem Gd _ x (fun v _ => Or.inl hxK)
        (fun v hv => hK.union' (hmeet v hv) isPreconnected_connectedComponentIn)
    · intro s hs
      simp only [Set.mem_iUnion]
      by_cases hsGd : s ∈ Gd
      · exact ⟨s, hsGd, Or.inr (mem_connectedComponentIn (hQAvan s (hGdA hsGd)))⟩
      · exact ⟨v₀, hv₀, Or.inl (hS'K (Finset.mem_sdiff.mpr ⟨hs, hsGd⟩))⟩
    · intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨v, -, hz⟩ := hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (connectedComponentIn_subset _ _ hz)

end ConnectingTheDots
