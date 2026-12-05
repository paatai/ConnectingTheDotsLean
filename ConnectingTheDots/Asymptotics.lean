import ConnectingTheDots.UpperBound

/-!
# The asymptotic coefficient: `lim sup D(n)/√n < 44.23` (Section II.6)

At each large stage with `m` points we use `d = ⌊a √m⌋` with `a = 27/200`.  As `m → ∞`,
`k/m → a²/2` and `2(3d+1)²/m → 18 a²`, so the removal step removes a proportion of points at least
`β(a) - o(1)`, where `β(a) = (a²/2)(1 - 18a²/(1 - a²/2))`.  The exact rational inequality
`β(a) > 2a/c - (a/c)²` for `c = 44229/1000 < 44.23` then gives `d ≤ c (√m - √m')` at every large
stage (`eventually_stage`), and the iteration yields `D(n) ≤ c √n + O(1)`.
-/

open MvPolynomial Set Filter Topology

namespace ConnectingTheDots

/-- The parameter `a = 27/200`. -/
noncomputable def aOpt : ℝ := 27 / 200

/-- The constant `c = 44229/1000 = 44.229 < 44.23`. -/
noncomputable def cOpt : ℝ := 44229 / 1000

/-- `β(a) = (a²/2) (1 - 18 a² / (1 - a²/2))`. -/
noncomputable def betaFn (a : ℝ) : ℝ := a ^ 2 / 2 * (1 - 18 * a ^ 2 / (1 - a ^ 2 / 2))

/-- The exact check of the paper: `β(a) > 2a/c - (a/c)²` for `a = 27/200`, `c = 44229/1000`. -/
lemma numerics_beta : 2 * aOpt / cOpt - (aOpt / cOpt) ^ 2 < betaFn aOpt := by
  norm_num [aOpt, cOpt, betaFn]

/-- The exact check stated in the paper (Section II.6): `β(a) > 2a/c - (a/c)²` for `a = 27/200`
and `c = 4423/100 = 44.23`. -/
lemma paper_exact_check :
    2 * aOpt / (4423 / 100) - (aOpt / (4423 / 100)) ^ 2 < betaFn aOpt := by
  norm_num [aOpt, betaFn]

lemma aOpt_pos : 0 < aOpt := by norm_num [aOpt]

lemma aOpt_lt_cOpt : aOpt < cOpt := by norm_num [aOpt, cOpt]

/-- The degree used at a stage with `m` points: `d = ⌊a √m⌋`. -/
noncomputable def stageDegA (m : ℕ) : ℕ := ⌊aOpt * Real.sqrt m⌋₊

lemma stageDegA_mono {m m' : ℕ} (h : m' ≤ m) : stageDegA m' ≤ stageDegA m := by
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ aOpt_pos.le
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

lemma tendsto_sqrt_nat : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_inv_sqrt_nat : Tendsto (fun m : ℕ => 1 / Real.sqrt m) atTop (𝓝 0) := by
  refine (tendsto_sqrt_nat.inv_tendsto_atTop).congr fun m => ?_
  simp [one_div]

/-- `d / √m → a`. -/
lemma tendsto_stageDegA_div : Tendsto (fun m : ℕ => (stageDegA m : ℝ) / Real.sqrt m) atTop
    (𝓝 aOpt) := by
  have hlow : Tendsto (fun m : ℕ => aOpt - 1 / Real.sqrt m) atTop (𝓝 aOpt) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_sqrt_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have h := Nat.lt_floor_add_one (aOpt * Real.sqrt m)
    rw [show aOpt - 1 / Real.sqrt m = (aOpt * Real.sqrt m - 1) / Real.sqrt m by field_simp]
    exact div_le_div_of_nonneg_right (by unfold stageDegA; linarith) hspos.le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    rw [div_le_iff₀ hspos]
    exact Nat.floor_le (mul_nonneg aOpt_pos.le (Real.sqrt_nonneg _))

/-- `k_d / m → a²/2`. -/
lemma tendsto_kd_div : Tendsto (fun m : ℕ => (kd (stageDegA m) : ℝ) / m) atTop
    (𝓝 (aOpt ^ 2 / 2)) := by
  have hx := tendsto_stageDegA_div
  have hlim := ((hx.pow 2).div_const 2).add ((hx.const_mul (3 / 2)).mul tendsto_inv_sqrt_nat)
  rw [show aOpt ^ 2 / 2 + 3 / 2 * aOpt * 0 = aOpt ^ 2 / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm'.le
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hk : (kd (stageDegA m) : ℝ) * 2 = (stageDegA m : ℝ) * ((stageDegA m : ℝ) + 3) := by
    exact_mod_cast kd_mul_two _
  rw [show (kd (stageDegA m) : ℝ) = (stageDegA m : ℝ) * ((stageDegA m : ℝ) + 3) / 2 by linarith]
  calc ((stageDegA m : ℝ) / Real.sqrt m) ^ 2 / 2 +
        3 / 2 * ((stageDegA m : ℝ) / Real.sqrt m) * (1 / Real.sqrt m)
      = (stageDegA m : ℝ) * ((stageDegA m : ℝ) + 3) / (2 * Real.sqrt m ^ 2) := by
        field_simp
    _ = (stageDegA m : ℝ) * ((stageDegA m : ℝ) + 3) / 2 / m := by rw [hs]; ring

/-- `2(3d+1)² / m → 18 a²`. -/
lemma tendsto_bd_div : Tendsto (fun m : ℕ => 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / m) atTop
    (𝓝 (18 * aOpt ^ 2)) := by
  have hx := tendsto_stageDegA_div
  have hlim := (((hx.const_mul 3).add tendsto_inv_sqrt_nat).pow 2).const_mul 2
  rw [show 2 * (3 * aOpt + 0) ^ 2 = 18 * aOpt ^ 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm'.le
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  calc 2 * (3 * ((stageDegA m : ℝ) / Real.sqrt m) + 1 / Real.sqrt m) ^ 2
      = 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / Real.sqrt m ^ 2 := by field_simp
    _ = 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / m := by rw [hs]

/-- The removed proportion `k (1 - b/(m - k + 1)) / m` tends to `β(a)`. -/
lemma tendsto_removed : Tendsto (fun m : ℕ => (kd (stageDegA m) : ℝ) / m *
    (1 - 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / m /
      (1 - (kd (stageDegA m) : ℝ) / m + 1 / m))) atTop (𝓝 (betaFn aOpt)) := by
  have hk := tendsto_kd_div
  have hb := tendsto_bd_div
  have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun m : ℕ => 1 - (kd (stageDegA m) : ℝ) / m + 1 / m) atTop
      (𝓝 (1 - aOpt ^ 2 / 2 + 0)) := ((tendsto_const_nhds (x := (1 : ℝ))).sub hk).add hinv
  have hne : (1 : ℝ) - aOpt ^ 2 / 2 + 0 ≠ 0 := by norm_num [aOpt]
  have hq : Tendsto (fun m : ℕ => 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / m /
      (1 - (kd (stageDegA m) : ℝ) / m + 1 / m)) atTop
      (𝓝 (18 * aOpt ^ 2 / (1 - aOpt ^ 2 / 2 + 0))) := hb.div hden hne
  have hlim := hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)
  have hval : aOpt ^ 2 / 2 * (1 - 18 * aOpt ^ 2 / (1 - aOpt ^ 2 / 2 + 0)) = betaFn aOpt := by
    simp [betaFn]
  rw [hval] at hlim
  exact hlim

/-- **The key asymptotic estimate.**  For all large `m`, with `d = ⌊a√m⌋`: `d ≥ 2`, `k_d < m`,
and every admissible number `q` of removed points satisfies `d ≤ c (√m - √(m - q))`. -/
theorem eventually_stage : ∀ᶠ m : ℕ in atTop,
    2 ≤ stageDegA m ∧ kd (stageDegA m) + 1 ≤ m ∧
    ∀ q : ℝ, q ≤ m → (kd (stageDegA m) : ℝ) * (1 - 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 /
        ((m : ℝ) - kd (stageDegA m) + 1)) ≤ q →
      (stageDegA m : ℝ) ≤ cOpt * (Real.sqrt m - Real.sqrt (m - q)) := by
  set γ := 2 * aOpt / cOpt - (aOpt / cOpt) ^ 2 with hγ
  have hev1 : ∀ᶠ m : ℕ in atTop, γ < (kd (stageDegA m) : ℝ) / m *
      (1 - 2 * (3 * (stageDegA m : ℝ) + 1) ^ 2 / m / (1 - (kd (stageDegA m) : ℝ) / m + 1 / m)) :=
    tendsto_removed.eventually (lt_mem_nhds numerics_beta)
  have hev2 : ∀ᶠ m : ℕ in atTop, (kd (stageDegA m) : ℝ) / m < 1 / 2 :=
    tendsto_kd_div.eventually (gt_mem_nhds (by norm_num [aOpt]))
  have hev3 : ∀ᶠ m : ℕ in atTop, 2 / aOpt ≤ Real.sqrt m :=
    tendsto_sqrt_nat.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop 4] with m h1 h2 h3 h4
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast h4
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  set d := stageDegA m with hd
  set k := kd d with hkdef
  -- `d ≥ 2`
  have hd2 : 2 ≤ d := by
    have h := Nat.lt_floor_add_one (aOpt * Real.sqrt m)
    have : 2 ≤ aOpt * Real.sqrt m := by
      rw [div_le_iff₀ aOpt_pos] at h3; linarith
    have h' : (1 : ℝ) < d := by rw [hd]; unfold stageDegA; linarith
    exact_mod_cast h'
  -- `k + 1 ≤ m`
  have hkm : (k : ℝ) < m / 2 := by
    have := (div_lt_iff₀ hm').mp h2
    linarith
  have hkm' : k + 1 ≤ m := by
    have : (k : ℝ) + 1 ≤ m := by linarith
    exact_mod_cast this
  refine ⟨hd2, hkm', fun q hqm hq => ?_⟩
  -- the removed proportion exceeds `γ`
  have hden : 0 < (m : ℝ) - k + 1 := by linarith
  have hident : (k : ℝ) * (1 - 2 * (3 * (d : ℝ) + 1) ^ 2 / ((m : ℝ) - k + 1)) =
      m * ((k : ℝ) / m * (1 - 2 * (3 * (d : ℝ) + 1) ^ 2 / m / (1 - (k : ℝ) / m + 1 / m))) := by
    have : (1 : ℝ) - (k : ℝ) / m + 1 / m = ((m : ℝ) - k + 1) / m := by field_simp
    rw [this]
    field_simp
  rw [hident] at hq
  have hqγ : (m : ℝ) * γ < q := lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hm') hq
  -- hence `√(m - q) ≤ (1 - a/c) √m`
  have hac : 0 < 1 - aOpt / cOpt := by
    rw [sub_pos, div_lt_one (by norm_num [cOpt])]; exact aOpt_lt_cOpt
  have hγeq : 1 - γ = (1 - aOpt / cOpt) ^ 2 := by rw [hγ]; ring
  have hsq : Real.sqrt (m - q) ≤ (1 - aOpt / cOpt) * Real.sqrt m := by
    have hle : (m : ℝ) - q ≤ ((1 - aOpt / cOpt) * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm'.le, ← hγeq]
      nlinarith
    calc Real.sqrt (m - q) ≤ Real.sqrt (((1 - aOpt / cOpt) * Real.sqrt m) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = (1 - aOpt / cOpt) * Real.sqrt m := Real.sqrt_sq (by positivity)
  have hdle : (d : ℝ) ≤ aOpt * Real.sqrt m :=
    Nat.floor_le (mul_nonneg aOpt_pos.le (Real.sqrt_nonneg _))
  have hc : (0 : ℝ) < cOpt := by norm_num [cOpt]
  calc (d : ℝ) ≤ aOpt * Real.sqrt m := hdle
    _ = cOpt * (Real.sqrt m - (1 - aOpt / cOpt) * Real.sqrt m) := by field_simp; ring
    _ ≤ cOpt * (Real.sqrt m - Real.sqrt (m - q)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le; linarith

/-- **Refined generic bound:** generic `m`-point sets are connectable with degree
`≤ c √m + M₀`, where `c = 44.229`. -/
theorem generic_bound_refined : ∃ M₀ : ℕ, ∀ (m : ℕ) (S : Finset Plane), S.card = m →
    ∀ dmax : ℕ, stageDegA m ≤ dmax → GenericUpTo dmax S →
      Connectable S (cOpt * Real.sqrt m + M₀) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp eventually_stage
  refine ⟨M₀, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hSm dmax hdmax hgen
  by_cases hm : m < M₀
  · apply connectable_lines
    rw [hSm]
    have : (m : ℝ) ≤ M₀ := by exact_mod_cast hm.le
    have h0 : 0 ≤ cOpt * Real.sqrt m := mul_nonneg (by norm_num [cOpt]) (Real.sqrt_nonneg _)
    linarith
  push Not at hm
  obtain ⟨hd2, hkm, hstage⟩ := hM₀ m hm
  set d := stageDegA m with hd
  have hgend : GenericAt d S := hgen d (by omega) hdmax
  obtain ⟨S', hS'S, Q, hQ0, hQd, hcount, hglue⟩ := removal_step (by omega) hgend (by omega)
  rw [hSm] at hcount
  set q : ℝ := (m : ℝ) - S'.card with hqdef
  have hS'card : S'.card ≤ m := hSm ▸ Finset.card_le_card hS'S
  have hq0 : q ≤ m := by rw [hqdef]; have : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _; linarith
  have htel := hstage q hq0 hcount
  have hS'lt : S'.card < m := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hc : (0 : ℝ) < cOpt := by norm_num [cOpt]
    have hlt : Real.sqrt (m - q) < Real.sqrt m := by
      by_contra hcon
      push Not at hcon
      have : cOpt * (Real.sqrt m - Real.sqrt (m - q)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
      linarith
    have hsub : ((S'.card : ℕ) : ℝ) = (m : ℝ) - q := by rw [hqdef]; ring
    have : (S'.card : ℝ) < m := by
      rw [hsub]
      by_contra hcon
      push Not at hcon
      have := Real.sqrt_le_sqrt hcon
      linarith
    exact_mod_cast this
  have hrec := ih S'.card hS'lt S' rfl dmax ((stageDegA_mono hS'card).trans hdmax)
    (hgen.mono hS'S)
  have hstep := connectable_of_removal hQ0 hQd hglue hrec
  have hsub : ((S'.card : ℕ) : ℝ) = (m : ℝ) - q := by rw [hqdef]; ring
  rw [hsub] at hstep
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := hstep
  exact ⟨P, hP0, by linarith, K, hK, hSK, hKZ⟩

/-- `D(n) ≤ c √n + M₀ + 2` for all `n ≥ 1`. -/
theorem exists_D_le_cOpt : ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → (D n : ℝ) ≤ cOpt * Real.sqrt n + M := by
  obtain ⟨M₀, hM₀⟩ := generic_bound_refined
  refine ⟨M₀ + 2, fun n hn => ?_⟩
  have hB : 0 ≤ cOpt * Real.sqrt n + M₀ :=
    add_nonneg (mul_nonneg (by norm_num [cOpt]) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have h := D_le_of_generic_bound hn (stageDegA n)
    (fun S hS hgen => hM₀ n S hS (stageDegA n) le_rfl hgen)
  have h1 : ((⌊cOpt * Real.sqrt n + M₀⌋₊ : ℕ) : ℝ) ≤ cOpt * Real.sqrt n + M₀ := Nat.floor_le hB
  have h2 : (D n : ℝ) ≤ ((⌊cOpt * Real.sqrt n + M₀⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  linarith

/-- Eventually `D(n)/√n ≤ 44.2295`. -/
theorem eventually_D_div_sqrt_le : ∀ᶠ n : ℕ in atTop, (D n : ℝ) / Real.sqrt n ≤ 442295 / 10000 := by
  obtain ⟨M, hM⟩ := exists_D_le_cOpt
  have hev : ∀ᶠ n : ℕ in atTop, (|M| + 1) * 2000 ≤ Real.sqrt n :=
    tendsto_sqrt_nat.eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hs : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hn
  rw [div_le_iff₀ hs]
  have h := hM n hn1
  have hM' : M ≤ |M| := le_abs_self M
  have : M ≤ Real.sqrt n / 2000 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [abs_nonneg M]
  have hc : cOpt * Real.sqrt n + Real.sqrt n / 2000 = 442295 / 10000 * Real.sqrt n := by
    unfold cOpt; ring
  linarith

end ConnectingTheDots
