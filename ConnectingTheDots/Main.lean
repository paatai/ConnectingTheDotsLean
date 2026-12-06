import ConnectingTheDots.LowerBound
import ConnectingTheDots.UpperBound
import ConnectingTheDots.Asymptotics

/-!
# Main theorems of "Connecting the Dots: A Folklore Problem in Real Algebraic Geometry"

Recall from `ConnectingTheDots.Defs`:

* `Plane = Fin 2 → ℝ` is `ℝ²` with its Euclidean (= product) topology;
* `zeroSet P = {z ∈ ℝ² | P(z) = 0}` is the real affine zero set of `P ∈ ℝ[x,y]`
  (`P : MvPolynomial (Fin 2) ℝ`);
* `OnOneComponent P S` means that `S` lies in a single connected component of `zeroSet P`;
* `D n` is the least `D` such that every set of `n` points of `ℝ²` satisfies
  `OnOneComponent P S` for some nonzero `P` with `P.totalDegree ≤ D` (reducible `P` allowed).

The statements below are the main theorems of the two texts.

* Part I, Theorem: `partI_theorem` and `partI_D_isLittleO`.
* Part II, Theorem II.1.1: `theorem_II_1_1` (both bounds), `theorem_II_1_1_limsup` and
  `theorem_II_1_1_limsup'` (the `lim sup` statement).

Part I is derived from the bound `D(n) ≤ 64 √n + 2` of Part II; the original proof of Part I
(Hardt triviality, Ramsey's theorem, Jordan curve theorem) is not formalized.
-/

open Filter Topology Asymptotics

namespace ConnectingTheDots

/-! ## Part II -/

/-- **Theorem II.1.1 (bounds).**  For every `n ≥ 1`,
`⌊(√(8n+1) - 1)/2⌋ ≤ D(n) ≤ 64 √n + 2`. -/
theorem theorem_II_1_1 (n : ℕ) (hn : 1 ≤ n) :
    (⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋ : ℝ) ≤ D n ∧ (D n : ℝ) ≤ 64 * Real.sqrt n + 2 :=
  ⟨floor_le_D n, D_le_sixtyfour_sqrt_add_two hn⟩

/-- **Theorem II.1.1 (asymptotics):** `lim sup_{n → ∞} D(n)/√n < 44.23`, stated as: some
`c < 44.23` bounds `D(n)/√n` for all sufficiently large `n`. -/
theorem theorem_II_1_1_limsup :
    ∃ c : ℝ, c < 44.23 ∧ ∀ᶠ n : ℕ in atTop, (D n : ℝ) / Real.sqrt n ≤ c :=
  ⟨442295 / 10000, by norm_num, eventually_D_div_sqrt_le⟩

/-- **Theorem II.1.1 (asymptotics), `Filter.limsup` form:** the sequence `D(n)/√n` is bounded
above (so its `limsup` in `ℝ` is meaningful) and `limsup D(n)/√n < 44.23`. -/
theorem theorem_II_1_1_limsup' :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (D n : ℝ) / Real.sqrt n) ∧
      limsup (fun n : ℕ => (D n : ℝ) / Real.sqrt n) atTop < 44.23 := by
  refine ⟨isBoundedUnder_of_eventually_le eventually_D_div_sqrt_le, ?_⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (D n : ℝ) / Real.sqrt n) :=
    isCoboundedUnder_le_of_le atTop fun n => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  calc limsup (fun n : ℕ => (D n : ℝ) / Real.sqrt n) atTop ≤ 442295 / 10000 :=
        limsup_le_of_le hcob eventually_D_div_sqrt_le
    _ < 44.23 := by norm_num

/-! ## Part I -/

/-- `k = binom(d+2, 2) - 1`, the number of points through which a curve of degree `d` passes. -/
def partI_k (d : ℕ) : ℕ := (d + 2).choose 2 - 1

/-- `h = ⌊k/2⌋`. -/
def partI_h (d : ℕ) : ℕ := partI_k d / 2

lemma two_le_partI_h {d : ℕ} (hd : 2 ≤ d) : 2 ≤ partI_h d := by
  unfold partI_h partI_k
  have h1 : 6 ≤ (d + 2).choose 2 := by
    calc 6 = (2 + 2).choose 2 := by decide
      _ ≤ (d + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

/-- **Part I, Theorem (sublinear bound).**  For every fixed integer `d ≥ 2` there is a constant
`A_d`, independent of `n`, such that `D(n) ≤ ((d+1)/h) n + A_d`, where `k = binom(d+2,2) - 1` and
`h = ⌊k/2⌋`. -/
theorem partI_theorem (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : ℝ, ∀ n : ℕ, (D n : ℝ) ≤ ((d + 1 : ℝ) / partI_h d) * n + A := by
  set ε : ℝ := (d + 1 : ℝ) / partI_h d with hε
  have hh : (2 : ℝ) ≤ partI_h d := by exact_mod_cast two_le_partI_h hd
  have hεpos : 0 < ε := div_pos (by positivity) (by linarith)
  refine ⟨1024 / ε + 2, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := D_zero_le
    have h1 : (D 0 : ℝ) ≤ 1 := by exact_mod_cast this
    have h2 : 0 < 1024 / ε := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_add]
    linarith
  · have hD := D_le_sixtyfour_sqrt_add_two hn
    set s := Real.sqrt n with hs
    have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hamgm : 64 * s ≤ ε * n + 1024 / ε := by
      have hsq : 0 ≤ (ε * s - 32) ^ 2 := sq_nonneg _
      have : ε * (ε * n + 1024 / ε - 64 * s) = (ε * s - 32) ^ 2 := by
        rw [← hs2]; field_simp; ring
      have hpos : 0 ≤ ε * n + 1024 / ε - 64 * s := by
        by_contra hneg
        push Not at hneg
        have : ε * (ε * n + 1024 / ε - 64 * s) < 0 := mul_neg_of_pos_of_neg hεpos hneg
        linarith
      linarith
    linarith

/-- **Part I, Theorem:** `D(n) = o(n)`. -/
theorem partI_D_isLittleO : (fun n : ℕ => (D n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have hsq : ∀ᶠ n : ℕ in atTop, (2 + 2048 / c) * 2 / c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hsq, eventually_ge_atTop 1] with n hn hn1
  have hD := D_le_sixtyfour_sqrt_add_two hn1
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hamgm : 64 * s ≤ c / 2 * n + 2048 / c := by
    have : (c / 2) * (c / 2 * n + 2048 / c - 64 * s) = (c / 2 * s - 32) ^ 2 := by
      rw [← hs2]; field_simp; ring
    have hpos : 0 ≤ c / 2 * n + 2048 / c - 64 * s := by
      by_contra hneg
      push Not at hneg
      have : (c / 2) * (c / 2 * n + 2048 / c - 64 * s) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      nlinarith [sq_nonneg (c / 2 * s - 32)]
    linarith
  have hconst : 2 + 2048 / c ≤ c / 2 * n := by
    rw [div_le_iff₀ hc] at hn
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end ConnectingTheDots
