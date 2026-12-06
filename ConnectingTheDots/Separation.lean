import ConnectingTheDots.Basic

/-!
# Separation by a crossed component (repaired Lemma II.2.2)

**Theorem (`separation`).** Let `Q : ℝ² → ℝ` be continuous, `v` a zero of `Q`, and let `γ` be a
path from `u` to `w` passing through `v` at time `s`, with `Q (γ t) < 0` for `t < s` and
`Q (γ t) > 0` for `t > s`.  Then every preconnected set containing `u` and `w` meets the connected
component `C_v` of `v` in `Z(Q) = {Q = 0}`.

The paper (Lemma II.2.2) assumes `Z(Q)` nonsingular and appeals to the Jordan curve theorem.  The
proof below needs neither: if a path `α` from `w` back to `u` avoided `C_v`, then, working inside a
large closed ball `B`, the component of `v` in the compact set `Z(Q) ∩ B` is its quasi-component,
so a relatively clopen piece `Y ∋ v` of `Z(Q) ∩ B` avoids `α`.  Near `Y` we build a continuous
circle-valued map `φ = exp(iπ(1 + clamp(Q/δ)))` that equals `1` away from `Y`.  It lifts to a real
function on the simply connected plane; along the loop `γ * α` the lift would gain exactly one full
turn, which is impossible.
-/

open Set Filter Topology

namespace ConnectingTheDots

/-- The connected component of a point in a closed set is closed. -/
lemma isClosed_connectedComponentIn_of_isClosed {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.mp ?_
    refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) ?_
    exact closure_minimal (connectedComponentIn_subset F x) hF
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/-- A continuous function without zeros on a compact set is bounded away from zero there. -/
lemma exists_pos_le_abs_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (hne : ∀ x ∈ K, f x ≠ 0) :
    ∃ m > 0, ∀ x ∈ K, m ≤ |f x| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hf.abs
  exact ⟨|f x₀|, abs_pos.mpr (hne x₀ hx₀), fun x hx => hmin hx⟩

/-- A continuous integer-valued function on `[0,1]` takes the same value at both ends. -/
lemma intValued_eq {k : unitInterval → ℝ} (hk : Continuous k) (hint : ∀ t, ∃ n : ℤ, k t = n) :
    k 0 = k 1 := by
  obtain ⟨a, ha⟩ := hint 0
  obtain ⟨b, hb⟩ := hint 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hab : a < b := by rw [ha, hb] at hlt; exact_mod_cast hlt
    have hmem : (a : ℝ) + 1 / 2 ∈ Icc (k 0) (k 1) := by
      rw [ha, hb]
      constructor
      · linarith
      · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
        linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hk hmem
    obtain ⟨c, hc⟩ := hint t
    rw [hc] at ht
    have h1 : (2 * c : ℝ) = 2 * a + 1 := by linarith
    have h2 : 2 * c = 2 * a + 1 := by exact_mod_cast h1
    omega
  · have hab : b < a := by rw [ha, hb] at hlt; exact_mod_cast hlt
    have hmem : (b : ℝ) + 1 / 2 ∈ Icc (k 1) (k 0) := by
      rw [ha, hb]
      constructor
      · linarith
      · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
        linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hk hmem
    obtain ⟨c, hc⟩ := hint t
    rw [hc] at ht
    have h1 : (2 * c : ℝ) = 2 * b + 1 := by linarith
    have h2 : 2 * c = 2 * b + 1 := by exact_mod_cast h1
    omega

/-- In a compact set `Z`, a compact subset `L` disjoint from the connected component of `v` in
`Z` is separated from `v` by a relatively clopen subset of `Z` (components are quasi-components
in compact Hausdorff spaces). -/
lemma exists_relClopen_of_disjoint {Z L : Set Plane} (hZ : IsCompact Z) (hL : IsCompact L)
    {v : Plane} (hv : v ∈ Z) (hdisj : Disjoint L (connectedComponentIn Z v)) :
    ∃ Y : Set Plane, Y ⊆ Z ∧ v ∈ Y ∧ IsClosed Y ∧ IsClosed (Z \ Y) ∧ Disjoint Y L := by
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  set x₀ : Z := ⟨v, hv⟩
  set L' : Set Z := Subtype.val ⁻¹' L
  have hL'c : IsCompact L' := (hL.isClosed.preimage continuous_subtype_val).isCompact
  have hL'disj : Disjoint L' (connectedComponent x₀) := by
    rw [Set.disjoint_left]
    intro p hpL hpC
    have : (p : Plane) ∈ connectedComponentIn Z v := by
      rw [connectedComponentIn_eq_image hv]; exact ⟨p, hpC, rfl⟩
    exact Set.disjoint_left.mp hdisj hpL this
  rw [connectedComponent_eq_iInter_isClopen] at hL'disj
  obtain ⟨u, hu⟩ := hL'c.elim_finite_subfamily_closed
    (fun s : {s : Set Z // IsClopen s ∧ x₀ ∈ s} => (s : Set Z)) (fun s => s.2.1.isClosed) hL'disj
  set Y' : Set Z := ⋂ i ∈ u, (i : Set Z) with hY'
  have hY'clopen : IsClopen Y' := isClopen_biInter_finset (fun i _ => i.2.1)
  have hx₀ : x₀ ∈ Y' := mem_iInter₂.mpr (fun i _ => i.2.2)
  have hdiff : Z \ Subtype.val '' Y' = Subtype.val '' Y'ᶜ := by
    ext z
    constructor
    · rintro ⟨hzZ, hzY⟩
      exact ⟨⟨z, hzZ⟩, fun h => hzY ⟨⟨z, hzZ⟩, h, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.2, ?_⟩
      rintro ⟨q, hq, hqp⟩
      rw [Subtype.val_injective hqp] at hq
      exact hp hq
  refine ⟨Subtype.val '' Y', Subtype.coe_image_subset _ _, ⟨x₀, hx₀, rfl⟩, ?_, ?_, ?_⟩
  · exact (hY'clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
  · rw [hdiff]
    exact (hY'clopen.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpL
    exact Set.disjoint_left.mp hu hpL hp

/-- If `δ ≤ |x|` then `(1 + clamp(x/δ))/2 ∈ {0, 1}`, which is `0` on the circle `ℝ/ℤ`. -/
lemma coe_clamp_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    (((1 + max (-1) (min 1 (x / δ))) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have : 1 ≤ x / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [min_eq_left this, max_eq_right (by norm_num)]
    norm_num
  · rw [abs_of_neg h0] at hx
    have : x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    rw [min_eq_right (by linarith), max_eq_left this]
    norm_num

/-- **Separation lemma.**  Let `Q` be continuous, `γ` a path from `u` to `w` through a zero `v`
of `Q` at time `s`, with `Q ∘ γ < 0` before `s` and `Q ∘ γ > 0` after `s`.  Then every
preconnected set containing `u` and `w` meets the connected component of `v` in `{Q = 0}`. -/
theorem separation {Q : Plane → ℝ} (hQ : Continuous Q) {u w v : Plane} (γ : Path u w)
    (s : unitInterval) (hγs : γ s = v) (hQv : Q v = 0)
    (hlt : ∀ t, t < s → Q (γ t) < 0) (hgt : ∀ t, s < t → 0 < Q (γ t))
    {K : Set Plane} (hK : IsPreconnected K) (huK : u ∈ K) (hwK : w ∈ K) :
    (K ∩ connectedComponentIn {z | Q z = 0} v).Nonempty := by
  set Z : Set Plane := {z | Q z = 0} with hZdef
  set C := connectedComponentIn Z v with hCdef
  have hZclosed : IsClosed Z := isClosed_eq hQ continuous_const
  have hvZ : v ∈ Z := hQv
  have hvC : v ∈ C := mem_connectedComponentIn hvZ
  by_contra hKC
  have hKCc : K ⊆ Cᶜ := fun x hx hxC => hKC ⟨x, hx, hxC⟩
  -- `s` is an interior time
  have hs0 : (0 : ℝ) < s := by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · exfalso
      have : s = 0 := Subtype.ext h.symm
      rw [this, γ.source] at hγs
      exact hKCc huK (hγs ▸ hvC)
    · exact h
  have hs1 : (s : ℝ) < 1 := by
    rcases eq_or_lt_of_le s.2.2 with h | h
    · exfalso
      have : s = 1 := Subtype.ext h
      rw [this, γ.target] at hγs
      exact hKCc hwK (hγs ▸ hvC)
    · exact h
  -- a path from `w` to `u` avoiding `C`
  have hCclosed : IsClosed C := isClosed_connectedComponentIn_of_isClosed hZclosed v
  set O := connectedComponentIn Cᶜ u
  have hOopen : IsOpen O := hCclosed.isOpen_compl.connectedComponentIn
  have hOconn : IsConnected O := isConnected_connectedComponentIn_iff.mpr (hKCc huK)
  have hOpath : IsPathConnected O := (hOopen.isConnected_iff_isPathConnected).mp hOconn
  have hKO : K ⊆ O := hK.subset_connectedComponentIn huK hKCc
  have hJ : JoinedIn O w u := hOpath.joinedIn w (hKO hwK) u (hKO huK)
  set α : Path w u := hJ.somePath
  have hαC : ∀ t, α t ∉ C := fun t => connectedComponentIn_subset _ _ (hJ.somePath_mem t)
  -- a large closed ball containing both paths
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp
    ((isCompact_range γ.continuous).union (isCompact_range α.continuous)).isBounded
  set B := Metric.closedBall (0 : Plane) R with hBdef
  have hγB : ∀ t, γ t ∈ B := fun t => hR (Or.inl ⟨t, rfl⟩)
  have hαB : ∀ t, α t ∈ B := fun t => hR (Or.inr ⟨t, rfl⟩)
  have hR0 : 0 ≤ R := by
    have := hγB 0
    rw [hBdef, mem_closedBall_zero_iff] at this
    exact (norm_nonneg _).trans this
  have hBc : IsCompact B := isCompact_closedBall 0 R
  set ZB := Z ∩ B with hZBdef
  have hZBc : IsCompact ZB := hBc.inter_left hZclosed
  set L := range α ∩ ZB with hLdef
  have hLc : IsCompact L := (isCompact_range α.continuous).inter_right hZBc.isClosed
  have hvZB : v ∈ ZB := ⟨hvZ, hγs ▸ hγB s⟩
  have hLdisj : Disjoint L (connectedComponentIn ZB v) := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨t, rfl⟩, -⟩ hz
    exact hαC t (connectedComponentIn_mono v inter_subset_left hz)
  obtain ⟨Y, hYZB, hvY, hYclosed, hY'closed, hYL⟩ :=
    exists_relClopen_of_disjoint hZBc hLc hvZB hLdisj
  set Y' := ZB \ Y with hY'def
  have hYY' : Disjoint Y Y' := disjoint_sdiff_right
  obtain ⟨σ, hσY, hσY', hσ01⟩ := exists_continuous_zero_one_of_isClosed hYclosed hY'closed hYY'
  have hσZB : ∀ z ∈ ZB, σ z = 0 ∨ σ z = 1 := by
    intro z hz
    by_cases hzY : z ∈ Y
    · exact Or.inl (hσY hzY)
    · exact Or.inr (hσY' ⟨hz, hzY⟩)
  -- the clamping retraction onto the ball
  set ρ : Plane → Plane := fun z i => max (-R) (min R (z i)) with hρdef
  have hρcont : Continuous ρ :=
    continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))
  have hρB : ∀ z, ρ z ∈ B := by
    intro z
    rw [hBdef, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hρid : ∀ z ∈ B, ρ z = z := by
    intro z hz
    rw [hBdef, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0] at hz
    funext i
    have := hz i
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [hρdef]
    rw [min_eq_right this.2, max_eq_right this.1]
  -- lower bounds for `|Q|`
  set Fr := B ∩ {z | σ z = 1 / 2} with hFrdef
  have hFrc : IsCompact Fr := hBc.inter_right (isClosed_eq σ.continuous continuous_const)
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_pos_le_abs_of_isCompact hFrc hQ.continuousOn (by
    rintro z ⟨hzB, hzσ⟩ hQz
    rcases hσZB z ⟨hQz, hzB⟩ with h | h
    · rw [mem_ofPred_eq, h] at hzσ; norm_num at hzσ
    · rw [mem_ofPred_eq, h] at hzσ; norm_num at hzσ)
  set Lα := range α ∩ {z | σ z ≤ 1 / 2} with hLαdef
  have hLαc : IsCompact Lα :=
    (isCompact_range α.continuous).inter_right (isClosed_le σ.continuous continuous_const)
  obtain ⟨m₂, hm₂, hm₂le⟩ := exists_pos_le_abs_of_isCompact hLαc hQ.continuousOn (by
    rintro z ⟨⟨t, rfl⟩, hzσ⟩ hQz
    have hzZB : α t ∈ ZB := ⟨hQz, hαB t⟩
    have hzY : α t ∉ Y := fun h => Set.disjoint_left.mp hYL h ⟨⟨t, rfl⟩, hzZB⟩
    have := hσY' ⟨hzZB, hzY⟩
    rw [mem_ofPred_eq, this] at hzσ
    norm_num at hzσ)
  -- near `s`, the path `γ` stays where `σ < 1/2`
  have hσv : σ v = 0 := hσY hvY
  have hcontγ : Continuous fun t => σ (γ t) := σ.continuous.comp γ.continuous
  obtain ⟨η, hη, hησ⟩ : ∃ η > 0, ∀ t : unitInterval, dist t s < η → σ (γ t) < 1 / 2 := by
    have := Metric.continuous_iff.mp hcontγ s (1 / 2) (by norm_num)
    obtain ⟨η, hη, h⟩ := this
    refine ⟨η, hη, fun t ht => ?_⟩
    have := h t ht
    rw [hγs, hσv, Real.dist_eq, sub_zero] at this
    exact lt_of_abs_lt this
  set η' := min η (min s (1 - s)) with hη'def
  have hη' : 0 < η' := lt_min hη (lt_min hs0 (by linarith))
  set Tγ : Set unitInterval := {t | η' / 2 ≤ dist t s} with hTγdef
  have hTγc : IsCompact Tγ :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  obtain ⟨m₃, hm₃, hm₃le⟩ := exists_pos_le_abs_of_isCompact hTγc
    (hQ.comp γ.continuous).continuousOn (by
      intro t ht hQt
      rcases lt_trichotomy t s with h | h | h
      · exact (hlt t h).ne hQt
      · subst h; rw [mem_ofPred_eq, dist_self] at ht; linarith
      · exact (hgt t h).ne' hQt)
  set δ := min m₁ (min m₂ m₃) / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδm₁ : δ < m₁ := by
    have : min m₁ (min m₂ m₃) ≤ m₁ := min_le_left _ _
    rw [hδdef]; linarith
  have hδm₂ : δ < m₂ := by
    have : min m₁ (min m₂ m₃) ≤ m₂ := (min_le_right _ _).trans (min_le_left _ _)
    rw [hδdef]; linarith
  have hδm₃ : δ < m₃ := by
    have : min m₁ (min m₂ m₃) ≤ m₃ := (min_le_right _ _).trans (min_le_right _ _)
    rw [hδdef]; linarith
  -- the circle-valued map
  set clamp : ℝ → ℝ := fun x => max (-1) (min 1 x) with hclampdef
  set ψ : Plane → ℝ := fun z => (1 + clamp (Q (ρ z) / δ)) / 2 with hψdef
  have hψcont : Continuous ψ := by
    simp only [hψdef, hclampdef]
    exact (continuous_const.add (continuous_const.max (continuous_const.min
      ((hQ.comp hρcont).div_const δ)))).div_const 2
  set φ : Plane → AddCircle (1 : ℝ) :=
    fun z => if σ (ρ z) < 1 / 2 then ((ψ z : ℝ) : AddCircle (1 : ℝ)) else 0 with hφdef
  have hφcont : Continuous φ := by
    apply continuous_if
    · intro z hz
      have hz' := frontier_lt_subset_eq (σ.continuous.comp hρcont) continuous_const hz
      have hρFr : ρ z ∈ Fr := ⟨hρB z, hz'⟩
      exact coe_clamp_eq_zero hδ (hδm₁.le.trans (hm₁le _ hρFr))
    · exact (continuous_quotient_mk'.comp hψcont).continuousOn
    · exact continuousOn_const
  -- lift to the real line (the plane is simply connected)
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨φ, hφcont⟩ (0 : Plane) e₀ he₀
  have hgφ : ∀ z, ((g z : ℝ) : AddCircle (1 : ℝ)) = φ z := fun z => congrFun hg z
  -- along `γ` the lift gains one turn
  set h : unitInterval → ℝ := fun t => (1 + clamp (Q (γ t) / δ)) / 2 with hhdef
  have hhcont : Continuous h := by
    simp only [hhdef, hclampdef]
    exact (continuous_const.add (continuous_const.max (continuous_const.min
      ((hQ.comp γ.continuous).div_const δ)))).div_const 2
  have hψγ : ∀ t, ψ (γ t) = h t := by
    intro t; simp only [hψdef, hhdef, hρid _ (hγB t)]
  have hγlift : ∀ t, ((g (γ t) : ℝ) : AddCircle (1 : ℝ)) = ((h t : ℝ) : AddCircle (1 : ℝ)) := by
    intro t
    rw [hgφ]
    by_cases hσt : σ (γ t) < 1 / 2
    · simp only [hφdef, hρid _ (hγB t), hσt, ite_true]
      rw [← hψγ t]
    · have hfar : η' / 2 ≤ dist t s := by
        by_contra hcon
        push Not at hcon
        exact hσt (hησ t (by
          have : η' ≤ η := min_le_left _ _
          linarith))
      have hQbig : δ ≤ |Q (γ t)| := hδm₃.le.trans (hm₃le t hfar)
      have : ((h t : ℝ) : AddCircle (1 : ℝ)) = 0 := coe_clamp_eq_zero hδ hQbig
      rw [this]
      simp only [hφdef, hρid _ (hγB t), hσt, ite_false]
  have hγint : ∀ t, ∃ n : ℤ, g (γ t) - h t = n := by
    intro t
    have := hγlift t
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub] at this
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp this
    exact ⟨n, by rw [← hn]; simp⟩
  have hγeq := intValued_eq ((g.continuous.comp γ.continuous).sub hhcont) hγint
  have hh0 : h 0 = 0 := by
    have hfar : η' / 2 ≤ dist (0 : unitInterval) s := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [Set.Icc.coe_zero, zero_sub, abs_neg]
      rw [abs_of_pos hs0]
      have : η' ≤ s := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hQ0 : Q (γ 0) < 0 := hlt 0 (by
      rw [← Subtype.coe_lt_coe]; exact hs0)
    have hbig : δ ≤ |Q (γ 0)| := hδm₃.le.trans (hm₃le 0 hfar)
    rw [abs_of_neg hQ0] at hbig
    simp only [hhdef, hclampdef]
    have : Q (γ 0) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    rw [min_eq_right (by linarith), max_eq_left this]
    norm_num
  have hh1 : h 1 = 1 := by
    have hfar : η' / 2 ≤ dist (1 : unitInterval) s := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [Set.Icc.coe_one]
      rw [abs_of_pos (by linarith)]
      have : η' ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hQ1 : 0 < Q (γ 1) := hgt 1 (by
      rw [← Subtype.coe_lt_coe]; exact hs1)
    have hbig : δ ≤ |Q (γ 1)| := hδm₃.le.trans (hm₃le 1 hfar)
    rw [abs_of_pos hQ1] at hbig
    simp only [hhdef, hclampdef]
    have : 1 ≤ Q (γ 1) / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [min_eq_left this, max_eq_right (by norm_num)]
    norm_num
  simp only [Pi.sub_apply, Function.comp_apply, hh0, hh1, γ.source, γ.target] at hγeq
  -- along `α` the lift is integer valued
  have hαlift : ∀ t, ((g (α t) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro t
    rw [hgφ]
    by_cases hσt : σ (α t) < 1 / 2
    · simp only [hφdef, hρid _ (hαB t), hσt, ite_true]
      have hmem : α t ∈ Lα := ⟨⟨t, rfl⟩, le_of_lt hσt⟩
      have hbig : δ ≤ |Q (α t)| := hδm₂.le.trans (hm₂le _ hmem)
      have := coe_clamp_eq_zero hδ hbig
      simpa only [hψdef, hρid _ (hαB t)] using this
    · simp only [hφdef, hρid _ (hαB t), hσt, ite_false]
  have hαint : ∀ t, ∃ n : ℤ, g (α t) = n := by
    intro t
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hαlift t)
    exact ⟨n, by rw [← hn]; simp⟩
  have hαeq := intValued_eq (g.continuous.comp α.continuous) hαint
  simp only [Function.comp_apply, α.source, α.target] at hαeq
  linarith

end ConnectingTheDots
