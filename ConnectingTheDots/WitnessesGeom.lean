import ConnectingTheDots.Poly

/-!
# Two witnesses: geometric part (Lemma II.3.1)

For `F, G ∈ ℝ[x,y]` put `r = F/G` on `U = {G ≠ 0}`.  At a point `v ∈ U` with `∇r(v) ≠ 0`
(equivalently `G∇F - F∇G ≠ 0` at `v`), the component `W_v = lowerComp F G v` of
`{z ∈ U | r(z) < r(v)}` adjacent to `v` from below is defined using a short segment in the
direction of `∇r(v)`.  The component adjacent from above is `lowerComp (-F) G v`.

* `lowerComp_disjoint`: for distinct points both "exceptional from below" (their lower components
  contain no sample point), the lower components are disjoint.
* `hasWitnesses_of_not_exceptional`: if `v` is exceptional on neither side, there is a path between
  two other sample points crossing the level set of `r` through `v` exactly once, at `v`, from
  below to above.
-/

open MvPolynomial Set Filter Topology

namespace ConnectingTheDots

/-- The rational function `r = F/G` (Lean's junk value `0` where `G = 0`). -/
noncomputable def ratio (F G : Poly) (z : Plane) : ℝ := eval z F / eval z G

/-- `G ∇F - F ∇G` at `z`, so that `∇r = (G∇F - F∇G)/G²` on `{G ≠ 0}`. -/
noncomputable def wron (F G : Poly) (z : Plane) : Plane :=
  fun i => eval z G * eval z (pderiv i F) - eval z F * eval z (pderiv i G)

lemma ratio_neg (F G : Poly) (z : Plane) : ratio (-F) G z = -ratio F G z := by
  simp [ratio, neg_div]

lemma wron_neg (F G : Poly) (z : Plane) : wron (-F) G z = -wron F G z := by
  funext i; simp [wron]; ring

/-- The derivative of `r` at `z`. -/
noncomputable def ratioDeriv (F G : Poly) (z : Plane) : Plane →L[ℝ] ℝ :=
  (eval z G ^ 2)⁻¹ • ∑ i : Fin 2, wron F G z i • ContinuousLinearMap.proj i

lemma ratioDeriv_apply (F G : Poly) (z h : Plane) :
    ratioDeriv F G z h = (eval z G ^ 2)⁻¹ * ∑ i : Fin 2, wron F G z i * h i := by
  simp [ratioDeriv, Fin.sum_univ_two]
  ring

lemma hasFDerivAt_ratio (F G : Poly) {z : Plane} (hz : eval z G ≠ 0) :
    HasFDerivAt (ratio F G) (ratioDeriv F G z) z := by
  have hF : HasFDerivAt (fun w : Plane => eval w F) (polyDeriv F z) z := hasFDerivAt_eval F z
  have hGi : HasFDerivAt (fun w : Plane => (eval w G)⁻¹) (-(eval z G ^ 2)⁻¹ • polyDeriv G z) z :=
    hasFDerivAt_inv_real (hasFDerivAt_eval G z) hz
  have h := hF.mul hGi
  have hfun : ratio F G = (fun w : Plane => eval w F) * (fun w : Plane => (eval w G)⁻¹) := by
    funext w; simp [ratio, div_eq_mul_inv]
  rw [hfun]
  convert h using 1
  ext v
  simp only [ratioDeriv_apply, wron, Fin.sum_univ_two, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, polyDeriv_apply]
  field_simp
  ring

lemma continuousAt_ratio (F G : Poly) {z : Plane} (hz : eval z G ≠ 0) :
    ContinuousAt (ratio F G) z :=
  (hasFDerivAt_ratio F G hz).continuousAt

lemma isOpen_sublevel (F G : Poly) (t : ℝ) : IsOpen {z | eval z G ≠ 0 ∧ ratio F G z < t} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hlt⟩
  have h1 : ∀ᶠ w in 𝓝 z, eval w G ≠ 0 :=
    (MvPolynomial.continuous_eval G).continuousAt.eventually_ne hz
  have h2 : ∀ᶠ w in 𝓝 z, ratio F G w < t :=
    (continuousAt_ratio F G hz).eventually_lt continuousAt_const hlt
  exact h1.and h2

/-! ### Local behaviour near a regular point -/

/-- Near a regular point `v` of `r`, moving along `±∇r(v)` strictly decreases / increases `r`. -/
lemma local_sides {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0) :
    ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      (eval (v - τ • wron F G v) G ≠ 0 ∧ ratio F G (v - τ • wron F G v) < ratio F G v) ∧
      (eval (v + τ • wron F G v) G ≠ 0 ∧ ratio F G v < ratio F G (v + τ • wron F G v)) := by
  set g := wron F G v with hg
  set φ : ℝ → ℝ := fun τ => ratio F G (v + τ • g) with hφdef
  have hline : HasDerivAt (fun τ : ℝ => v + τ • g) g 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add v
    simpa using this
  have hφ : HasDerivAt φ (ratioDeriv F G v g) 0 := by
    have h0 : v + (0 : ℝ) • g = v := by simp
    have hr : HasFDerivAt (ratio F G) (ratioDeriv F G v) (v + (0 : ℝ) • g) := by
      rw [h0]; exact hasFDerivAt_ratio F G hG
    exact hr.comp_hasDerivAt (0 : ℝ) hline
  have hpos : 0 < ratioDeriv F G v g := by
    rw [ratioDeriv_apply, Fin.sum_univ_two]
    have hg0 : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hJ (by funext i; fin_cases i <;> simp [h.1, h.2])
    have hsum : 0 < g 0 * g 0 + g 1 * g 1 := by
      rcases hg0 with h | h
      · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg (g 1)]
      · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg (g 0)]
    have : 0 < (eval v G ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    exact mul_pos this hsum
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ
  have hev : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), 0 < slope φ 0 τ := hslope.eventually (lt_mem_nhds hpos)
  have hGcont : Continuous fun τ : ℝ => eval (v + τ • g) G :=
    (MvPolynomial.continuous_eval G).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hGev : ∀ᶠ τ in 𝓝 (0 : ℝ), eval (v + τ • g) G ≠ 0 :=
    hGcont.continuousAt.eventually_ne (by simpa using hG)
  have hboth : ∀ᶠ τ in 𝓝 (0 : ℝ), (τ ≠ 0 → 0 < slope φ 0 τ) ∧ eval (v + τ • g) G ≠ 0 :=
    (eventually_nhdsWithin_iff.mp hev).and hGev
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp hboth
  refine ⟨δ / 2, by positivity, fun τ hτ hτle => ?_⟩
  have hτδ : |τ| < δ := by rw [abs_of_pos hτ]; linarith
  have hτδ' : |-τ| < δ := by rw [abs_neg]; exact hτδ
  obtain ⟨hs1, hG1⟩ := hδprop (show dist τ 0 < δ by rw [Real.dist_eq, sub_zero]; exact hτδ)
  obtain ⟨hs2, hG2⟩ := hδprop (show dist (-τ) 0 < δ by rw [Real.dist_eq, sub_zero]; exact hτδ')
  have hs1' := hs1 hτ.ne'
  have hs2' := hs2 (neg_ne_zero.mpr hτ.ne')
  rw [slope_def_field] at hs1' hs2'
  simp only [hφdef, zero_smul, add_zero, sub_zero] at hs1' hs2'
  have hneg : v + (-τ) • g = v - τ • g := by rw [neg_smul, ← sub_eq_add_neg]
  refine ⟨⟨by rw [← hneg]; exact hG2, ?_⟩, ⟨hG1, ?_⟩⟩
  · rw [← hneg]
    have : (ratio F G (v + (-τ) • g) - ratio F G v) / (-τ) > 0 := hs2'
    rw [gt_iff_lt, lt_div_iff_of_neg (by linarith)] at this
    linarith
  · have : (ratio F G (v + τ • g) - ratio F G v) / τ > 0 := hs1'
    rw [gt_iff_lt, lt_div_iff₀ hτ] at this
    linarith

/-- A step size realising `local_sides` (junk value `1` at irregular points). -/
noncomputable def sideStep (F G : Poly) (v : Plane) : ℝ :=
  if h : eval v G ≠ 0 ∧ wron F G v ≠ 0 then Classical.choose (local_sides h.1 h.2) else 1

lemma sideStep_spec {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0) :
    0 < sideStep F G v ∧ ∀ τ : ℝ, 0 < τ → τ ≤ sideStep F G v →
      (eval (v - τ • wron F G v) G ≠ 0 ∧ ratio F G (v - τ • wron F G v) < ratio F G v) ∧
      (eval (v + τ • wron F G v) G ≠ 0 ∧ ratio F G v < ratio F G (v + τ • wron F G v)) := by
  have h : eval v G ≠ 0 ∧ wron F G v ≠ 0 := ⟨hG, hJ⟩
  simp only [sideStep, dif_pos h]
  exact Classical.choose_spec (local_sides h.1 h.2)

/-! ### The component adjacent from below -/

/-- The sublevel set `{z ∈ U | r(z) < r(v)}`. -/
def sublevel (F G : Poly) (v : Plane) : Set Plane := {z | eval z G ≠ 0 ∧ ratio F G z < ratio F G v}

/-- The point `v - τ₀ (G∇F - F∇G)(v)` on the lower side of `v`. -/
noncomputable def lowerPt (F G : Poly) (v : Plane) : Plane := v - sideStep F G v • wron F G v

/-- `W_v`: the component of `{z ∈ U | r(z) < r(v)}` adjacent to `v` from below. -/
noncomputable def lowerComp (F G : Poly) (v : Plane) : Set Plane :=
  connectedComponentIn (sublevel F G v) (lowerPt F G v)

lemma lowerComp_subset (F G : Poly) (v : Plane) : lowerComp F G v ⊆ sublevel F G v :=
  connectedComponentIn_subset _ _

lemma isOpen_lowerComp (F G : Poly) (v : Plane) : IsOpen (lowerComp F G v) :=
  (isOpen_sublevel F G _).connectedComponentIn

lemma lowerSeg_mem_lowerComp {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (hτle : τ ≤ sideStep F G v) :
    v - τ • wron F G v ∈ lowerComp F G v := by
  obtain ⟨hpos, hspec⟩ := sideStep_spec hG hJ
  set seg : Set Plane := (fun τ : ℝ => v - τ • wron F G v) '' Ioc 0 (sideStep F G v)
  have hseg_conn : IsPreconnected seg :=
    isPreconnected_Ioc.image _ (by fun_prop : Continuous fun τ : ℝ => v - τ • wron F G v).continuousOn
  have hseg_sub : seg ⊆ sublevel F G v := by
    rintro _ ⟨τ', ⟨h1, h2⟩, rfl⟩
    exact (hspec τ' h1 h2).1
  have hbase : lowerPt F G v ∈ seg := ⟨sideStep F G v, ⟨hpos, le_rfl⟩, rfl⟩
  exact hseg_conn.subset_connectedComponentIn hbase hseg_sub ⟨τ, ⟨hτ, hτle⟩, rfl⟩

lemma lowerPt_mem_lowerComp {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0) :
    lowerPt F G v ∈ lowerComp F G v :=
  lowerSeg_mem_lowerComp hG hJ (sideStep_spec hG hJ).1 le_rfl

lemma isConnected_lowerComp {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0) :
    IsConnected (lowerComp F G v) :=
  isConnected_connectedComponentIn_iff.mpr
    (lowerComp_subset F G v (lowerPt_mem_lowerComp hG hJ))

lemma mem_closure_lowerComp {F G : Poly} {v : Plane} (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0) :
    v ∈ closure (lowerComp F G v) := by
  obtain ⟨hpos, -⟩ := sideStep_spec hG hJ
  have htend : Tendsto (fun τ : ℝ => v - τ • wron F G v) (𝓝[>] 0) (𝓝 v) := by
    have : Continuous fun τ : ℝ => v - τ • wron F G v := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  have : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (sideStep F G v) := Ioo_mem_nhdsGT hpos
  filter_upwards [this] with τ hτ
  exact lowerSeg_mem_lowerComp hG hJ hτ.1 hτ.2.le

lemma isPreconnected_insert_lowerComp {F G : Poly} {v : Plane} (hG : eval v G ≠ 0)
    (hJ : wron F G v ≠ 0) : IsPreconnected (insert v (lowerComp F G v)) := by
  apply (isConnected_lowerComp hG hJ).isPreconnected.subset_closure (subset_insert _ _)
  intro x hx
  rcases hx with rfl | hx
  · exact mem_closure_lowerComp hG hJ
  · exact subset_closure hx

/-- Two points exceptional from below have disjoint lower components. -/
lemma lowerComp_disjoint_of_lt {F G : Poly} {v v' : Plane} (hGv : eval v G ≠ 0)
    (hJv : wron F G v ≠ 0) (hlt : ratio F G v < ratio F G v') (hex' : v ∉ lowerComp F G v') :
    Disjoint (lowerComp F G v) (lowerComp F G v') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hex'
  have hsub : insert v (lowerComp F G v) ⊆ sublevel F G v' := by
    intro y hy
    rcases hy with rfl | hy
    · exact ⟨hGv, hlt⟩
    · obtain ⟨h1, h2⟩ := lowerComp_subset F G v hy
      exact ⟨h1, h2.trans hlt⟩
  have hcomp : lowerComp F G v' = connectedComponentIn (sublevel F G v') x :=
    connectedComponentIn_eq hx'
  rw [hcomp]
  exact (isPreconnected_insert_lowerComp hGv hJv).subset_connectedComponentIn
    (mem_insert_of_mem _ hx) hsub (mem_insert v _)

lemma lowerComp_disjoint {F G : Poly} {V : Finset Plane} {v v' : Plane} (hv : v ∈ V) (hv' : v' ∈ V)
    (hGv : eval v G ≠ 0) (hJv : wron F G v ≠ 0) (hGv' : eval v' G ≠ 0) (hJv' : wron F G v' ≠ 0)
    (hne : ratio F G v ≠ ratio F G v')
    (hex : Disjoint (lowerComp F G v) (V : Set Plane))
    (hex' : Disjoint (lowerComp F G v') (V : Set Plane)) :
    Disjoint (lowerComp F G v) (lowerComp F G v') := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lowerComp_disjoint_of_lt hGv hJv hlt
      (fun h => Set.disjoint_left.mp hex' h (Finset.mem_coe.mpr hv))
  · exact (lowerComp_disjoint_of_lt hGv' hJv' hlt
      (fun h => Set.disjoint_left.mp hex h (Finset.mem_coe.mpr hv'))).symm

/-! ### Paths -/

lemma path_trans_of_le_half {X : Type*} [TopologicalSpace X] {x y z : X} (γ : Path x y)
    (γ' : Path y z) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans γ') t = γ ⟨2 * t, by constructor <;> nlinarith [t.2.1, t.2.2]⟩ := by
  rw [Path.trans_apply, dif_pos ht]

lemma path_trans_of_half_lt {X : Type*} [TopologicalSpace X] {x y z : X} (γ : Path x y)
    (γ' : Path y z) (t : unitInterval) (ht : 1 / 2 < (t : ℝ)) :
    (γ.trans γ') t = γ' ⟨2 * t - 1, by constructor <;> nlinarith [t.2.1, t.2.2]⟩ := by
  rw [Path.trans_apply, dif_neg (not_le.mpr ht)]

lemma path_trans_prop_lt_one {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    (γ : Path x y) (γ' : Path y z) (h1 : ∀ t, P (γ t))
    (h2 : ∀ t : unitInterval, (t : ℝ) < 1 → P (γ' t)) :
    ∀ t : unitInterval, (t : ℝ) < 1 → P ((γ.trans γ') t) := by
  intro t ht
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [path_trans_of_le_half γ γ' t h]; exact h1 _
  · rw [path_trans_of_half_lt γ γ' t (not_le.mp h)]
    exact h2 _ (by show 2 * (t : ℝ) - 1 < 1; linarith)

lemma path_trans_prop_pos {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    (γ : Path x y) (γ' : Path y z) (h1 : ∀ t : unitInterval, 0 < (t : ℝ) → P (γ t))
    (h2 : ∀ t, P (γ' t)) :
    ∀ t : unitInterval, 0 < (t : ℝ) → P ((γ.trans γ') t) := by
  intro t ht
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [path_trans_of_le_half γ γ' t h]
    exact h1 _ (by show 0 < 2 * (t : ℝ); linarith)
  · rw [path_trans_of_half_lt γ γ' t (not_le.mp h)]; exact h2 _

lemma path_trans_prop_lt_half {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    (γ : Path x y) (γ' : Path y z) (h1 : ∀ t : unitInterval, (t : ℝ) < 1 → P (γ t)) :
    ∀ t : unitInterval, (t : ℝ) < 1 / 2 → P ((γ.trans γ') t) := by
  intro t ht
  rw [path_trans_of_le_half γ γ' t ht.le]
  exact h1 _ (by show 2 * (t : ℝ) < 1; linarith)

lemma path_trans_prop_gt_half {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    (γ : Path x y) (γ' : Path y z) (h2 : ∀ t : unitInterval, 0 < (t : ℝ) → P (γ' t)) :
    ∀ t : unitInterval, 1 / 2 < (t : ℝ) → P ((γ.trans γ') t) := by
  intro t ht
  rw [path_trans_of_half_lt γ γ' t ht]
  exact h2 _ (by show 0 < 2 * (t : ℝ) - 1; linarith)

/-- `v` admits two witnesses `u, w ∈ V \ {v}`: a path from `u` to `w` inside `{G ≠ 0}` which is
below the level `r(v)` before passing through `v` and above it afterwards. -/
def HasWitnesses (F G : Poly) (V : Finset Plane) (v : Plane) : Prop :=
  ∃ u ∈ V, u ≠ v ∧ ∃ w ∈ V, w ≠ v ∧ ∃ γ : Path u w, ∃ s : unitInterval, γ s = v ∧
    (∀ t, t < s → eval (γ t) G ≠ 0 ∧ ratio F G (γ t) < ratio F G v) ∧
    (∀ t, s < t → eval (γ t) G ≠ 0 ∧ ratio F G v < ratio F G (γ t))

/-- A point that is exceptional neither from below nor from above has two witnesses. -/
theorem hasWitnesses_of_not_exceptional {F G : Poly} {V : Finset Plane} {v : Plane}
    (hG : eval v G ≠ 0) (hJ : wron F G v ≠ 0)
    (hlow : ¬ Disjoint (lowerComp F G v) (V : Set Plane))
    (hup : ¬ Disjoint (lowerComp (-F) G v) (V : Set Plane)) :
    HasWitnesses F G V v := by
  have hJ' : wron (-F) G v ≠ 0 := by rw [wron_neg]; exact neg_ne_zero.mpr hJ
  obtain ⟨u, huW, huV⟩ := Set.not_disjoint_iff.mp hlow
  obtain ⟨w, hwW, hwV⟩ := Set.not_disjoint_iff.mp hup
  set g := wron F G v with hg
  obtain ⟨hτ₀, hspec⟩ := sideStep_spec hG hJ
  obtain ⟨hτ₁, hspec'⟩ := sideStep_spec (F := -F) hG hJ'
  set τ₀ := sideStep F G v with hτ₀def
  set τ₁ := sideStep (-F) G v with hτ₁def
  -- paths inside the two components
  have hWpath : IsPathConnected (lowerComp F G v) :=
    ((isOpen_lowerComp F G v).isConnected_iff_isPathConnected).mp (isConnected_lowerComp hG hJ)
  have hW'path : IsPathConnected (lowerComp (-F) G v) :=
    ((isOpen_lowerComp (-F) G v).isConnected_iff_isPathConnected).mp
      (isConnected_lowerComp hG hJ')
  have hJ1 : JoinedIn (lowerComp F G v) u (lowerPt F G v) :=
    hWpath.joinedIn u huW _ (lowerPt_mem_lowerComp hG hJ)
  have hJ3 : JoinedIn (lowerComp (-F) G v) (lowerPt (-F) G v) w :=
    hW'path.joinedIn _ (lowerPt_mem_lowerComp hG hJ') w hwW
  set γ₁ := hJ1.somePath
  set γ₃ := hJ3.somePath
  -- the two halves of the crossing segment
  let σ₁ : Path (lowerPt F G v) v :=
    { toFun := fun t => v - ((1 - (t : ℝ)) * τ₀) • g
      continuous_toFun := by fun_prop
      source' := by simp [lowerPt, hτ₀def, hg]
      target' := by simp }
  let σ₂ : Path v (lowerPt (-F) G v) :=
    { toFun := fun t => v + ((t : ℝ) * τ₁) • g
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [lowerPt, hτ₁def, wron_neg, hg, sub_eq_add_neg] }
  have hσ₁ : ∀ t : unitInterval, (t : ℝ) < 1 → eval (σ₁ t) G ≠ 0 ∧ ratio F G (σ₁ t) < ratio F G v := by
    intro t ht
    have h1 : 0 < (1 - (t : ℝ)) * τ₀ := mul_pos (by linarith) hτ₀
    have h2 : (1 - (t : ℝ)) * τ₀ ≤ τ₀ := by nlinarith [t.2.1]
    exact (hspec _ h1 h2).1
  have hσ₂ : ∀ t : unitInterval, 0 < (t : ℝ) → eval (σ₂ t) G ≠ 0 ∧ ratio F G v < ratio F G (σ₂ t) := by
    intro t ht
    have h1 : 0 < (t : ℝ) * τ₁ := mul_pos ht hτ₁
    have h2 : (t : ℝ) * τ₁ ≤ τ₁ := by nlinarith [t.2.2]
    obtain ⟨hGt, hrt⟩ := (hspec' _ h1 h2).1
    have heq : v - ((t : ℝ) * τ₁) • wron (-F) G v = σ₂ t := by
      show v - ((t : ℝ) * τ₁) • wron (-F) G v = v + ((t : ℝ) * τ₁) • g
      rw [wron_neg, smul_neg, sub_neg_eq_add]
    rw [heq] at hGt hrt
    rw [ratio_neg, ratio_neg] at hrt
    exact ⟨hGt, by linarith⟩
  have hγ₁ : ∀ t, eval (γ₁ t) G ≠ 0 ∧ ratio F G (γ₁ t) < ratio F G v := fun t =>
    lowerComp_subset F G v (hJ1.somePath_mem t)
  have hγ₃ : ∀ t, eval (γ₃ t) G ≠ 0 ∧ ratio F G v < ratio F G (γ₃ t) := by
    intro t
    obtain ⟨h1, h2⟩ := lowerComp_subset (-F) G v (hJ3.somePath_mem t)
    rw [ratio_neg, ratio_neg] at h2
    exact ⟨h1, by linarith⟩
  have hun : u ≠ v := by
    rintro rfl
    exact lt_irrefl _ (lowerComp_subset F G u huW).2
  have hwn : w ≠ v := by
    rintro rfl
    have := (lowerComp_subset (-F) G w hwW).2
    exact lt_irrefl _ this
  refine ⟨u, huV, hun, w, hwV, hwn, (γ₁.trans σ₁).trans (σ₂.trans γ₃),
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [path_trans_of_le_half _ _ _ (by norm_num)]
    have : (⟨2 * ((1 / 2 : ℝ)), by norm_num⟩ : unitInterval) = 1 := by ext; norm_num
    simp only [this, Path.target]
  · intro t ht
    have ht' : (t : ℝ) < 1 / 2 := ht
    exact path_trans_prop_lt_half (P := fun x => eval x G ≠ 0 ∧ ratio F G x < ratio F G v) _ _
      (path_trans_prop_lt_one (P := fun x => eval x G ≠ 0 ∧ ratio F G x < ratio F G v)
        γ₁ σ₁ hγ₁ hσ₁) t ht'
  · intro t ht
    have ht' : 1 / 2 < (t : ℝ) := ht
    exact path_trans_prop_gt_half (P := fun x => eval x G ≠ 0 ∧ ratio F G v < ratio F G x) _ _
      (path_trans_prop_pos (P := fun x => eval x G ≠ 0 ∧ ratio F G v < ratio F G x)
        σ₂ γ₃ hσ₂ hγ₃) t ht'

end ConnectingTheDots
