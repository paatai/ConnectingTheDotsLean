import ConnectingTheDots.Removal
import ConnectingTheDots.Limit

/-!
# The upper bound `D(n) ≤ 64 √n + 2` (Theorem II.1.1, upper bound)

* `generic_bound`: an `m`-point set that is generic at all degrees `≤ ⌊√m/8⌋` lies in a connected
  subset of `Z(P)` for some nonzero `P` with `deg P ≤ 64 √m` (Section II.4: iterate the removal
  step with `d = ⌊√m/8⌋` while `m ≥ 256`, then use lines).
* `D_le_of_generic_bound`: a degree bound valid for generic configurations transfers, at the cost
  of two degrees, to arbitrary `n`-point sets (density of generic configurations + limit lemma).
* `D_le_sixtyfour_sqrt_add_two`: `D(n) ≤ 64 √n + 2` for every `n ≥ 1`.
-/

open MvPolynomial Set Filter Topology

namespace ConnectingTheDots

/-- The conclusion "`S` lies in a connected subset of `Z(P)` for some nonzero `P` of degree
`≤ B`", with a real bound `B`. -/
def Connectable (S : Finset Plane) (B : ℝ) : Prop :=
  ∃ P : Poly, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ B ∧
    ∃ K : Set Plane, IsPreconnected K ∧ (S : Set Plane) ⊆ K ∧ K ⊆ zeroSet P

lemma connectable_lines (S : Finset Plane) {B : ℝ} (hB : (S.card : ℝ) ≤ B) : Connectable S B := by
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := exists_poly_lines S
  exact ⟨P, hP0, le_trans (by exact_mod_cast hPd) hB, K, hK, hSK, hKZ⟩

/-- One removal step, followed by a recursive bound for the remaining points. -/
lemma connectable_of_removal {d : ℕ} {S S' : Finset Plane} {Q : Poly} (hQ0 : Q ≠ 0)
    (hQd : Q.totalDegree ≤ d)
    (hglue : ∀ K : Set Plane, IsPreconnected K → (S' : Set Plane) ⊆ K →
      ∃ K' : Set Plane, IsPreconnected K' ∧ (S : Set Plane) ⊆ K' ∧ K' ⊆ K ∪ zeroSet Q)
    {B : ℝ} (hS' : Connectable S' B) : Connectable S (B + d) := by
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := hS'
  obtain ⟨K', hK', hSK', hK'sub⟩ := hglue K hK hSK
  refine ⟨P * Q, mul_ne_zero hP0 hQ0, ?_, K', hK', hSK', ?_⟩
  · have := totalDegree_mul P Q
    have h1 : ((P * Q).totalDegree : ℝ) ≤ P.totalDegree + Q.totalDegree := by exact_mod_cast this
    have h2 : (Q.totalDegree : ℝ) ≤ d := by exact_mod_cast hQd
    linarith
  · rw [zeroSet_mul]
    exact hK'sub.trans (union_subset_union_left _ hKZ)

/-- The degree used at a stage with `m` points: `d = ⌊√m / 8⌋`. -/
def stageDeg (m : ℕ) : ℕ := Nat.sqrt m / 8

lemma stageDeg_mono {m m' : ℕ} (h : m' ≤ m) : stageDeg m' ≤ stageDeg m :=
  Nat.div_le_div_right (Nat.sqrt_le_sqrt h)

/-- The telescoping estimate (II.6): if `m ≥ 256`, `d = ⌊√m/8⌋` and at least `k_d / 2` points are
removed, then `d ≤ 64 (√m - √m')`. -/
lemma telescope_64 {m d : ℕ} (hd : d = stageDeg m) (hm : 256 ≤ m) {q : ℝ} (hq0 : q ≤ m)
    (hq : (kd d : ℝ) / 2 ≤ q) : (d : ℝ) ≤ 64 * (Real.sqrt m - Real.sqrt (m - q)) := by
  have hs : Nat.sqrt m < 8 * (d + 1) := by
    rw [hd, stageDeg]; omega
  have hsqrt_lt : Real.sqrt m < 8 * ((d : ℝ) + 1) := by
    have h1 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    have h2 : Nat.sqrt m + 1 ≤ 8 * (d + 1) := hs
    have h3 : m < (8 * (d + 1)) ^ 2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
    have h4 : (m : ℝ) < (8 * ((d : ℝ) + 1)) ^ 2 := by exact_mod_cast h3
    rw [Real.sqrt_lt' (by positivity)]
    exact h4
  have hk : (kd d : ℝ) * 2 = d * (d + 3) := by exact_mod_cast kd_mul_two d
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set A := Real.sqrt m with hA
  set Bq := Real.sqrt (m - q) with hBq
  have hA0 : 0 < A := Real.sqrt_pos.mpr hmpos
  have hB0 : 0 ≤ Bq := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = m := Real.sq_sqrt hmpos.le
  have hBsq : Bq ^ 2 = m - q := Real.sq_sqrt (by linarith)
  have hBA : Bq ≤ A := Real.sqrt_le_sqrt (by linarith)
  -- `d A ≤ 32 q` and `q = A² - B² ≤ 2 A (A - B)`
  have h1 : (d : ℝ) * A ≤ 32 * q := by
    have : (d : ℝ) * A ≤ (d : ℝ) * (8 * ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsqrt_lt.le (Nat.cast_nonneg d)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have h2 : q ≤ 2 * A * (A - Bq) := by nlinarith
  have h3 : (d : ℝ) * A ≤ 64 * A * (A - Bq) := by linarith
  have h4 : (d : ℝ) ≤ 64 * (A - Bq) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  exact h4

/-- **Generic upper bound.**  An `m`-point set that is generic at all degrees `≤ ⌊√m/8⌋` is
connectable with degree at most `64 √m`. -/
theorem generic_bound : ∀ (m : ℕ) (S : Finset Plane), S.card = m → ∀ dmax : ℕ, stageDeg m ≤ dmax →
    GenericUpTo dmax S → Connectable S (64 * Real.sqrt m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hSm dmax hdmax hgen
  by_cases hm : m < 256
  · -- few points: lines through a common auxiliary point
    apply connectable_lines
    rw [hSm]
    have hs : Real.sqrt m < 16 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have : (m : ℝ) < 256 := by exact_mod_cast hm
      linarith
    have : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    have h0 := Real.sqrt_nonneg (m : ℝ)
    nlinarith
  push Not at hm
  set d := stageDeg m with hd
  have hs16 : 16 ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt]; omega
  have hd2 : 2 ≤ d := by rw [hd, stageDeg]; omega
  have hd8 : 8 * d ≤ Nat.sqrt m := by rw [hd, stageDeg]; omega
  have h64 : 64 * d ^ 2 ≤ m := by
    have := Nat.sqrt_le' m
    calc 64 * d ^ 2 = (8 * d) ^ 2 := by ring
      _ ≤ Nat.sqrt m ^ 2 := Nat.pow_le_pow_left hd8 2
      _ ≤ m := this
  have hk : kd d * 2 = d * (d + 3) := kd_mul_two d
  have hkm : kd d + 1 ≤ m := by nlinarith
  have hgend : GenericAt d S := hgen d (by omega) hdmax
  obtain ⟨S', hS'S, Q, hQ0, hQd, hcount, hglue⟩ := removal_step (by omega) hgend (by omega)
  rw [hSm] at hcount
  set q : ℝ := (m : ℝ) - S'.card with hqdef
  -- at least half of the `k` points are removed
  have hb : (kd d : ℝ) + 2 * (2 * (3 * d + 1) ^ 2) ≤ m := by
    have h1 : ((kd d * 2 : ℕ) : ℝ) = ((d * (d + 3) : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at h1
    have h2 : (64 * d ^ 2 : ℝ) ≤ m := by exact_mod_cast h64
    have h3 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith
  have hmk : (0 : ℝ) < (m : ℝ) - kd d + 1 := by
    have : ((kd d + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hkm
    push_cast at this; linarith
  have hhalf : (kd d : ℝ) / 2 ≤ q := by
    have hfrac : 2 * (3 * (d : ℝ) + 1) ^ 2 / ((m : ℝ) - kd d + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hmk]; linarith
    have hk0 : (0 : ℝ) ≤ kd d := Nat.cast_nonneg _
    calc (kd d : ℝ) / 2 = kd d * (1 - 1 / 2) := by ring
      _ ≤ kd d * (1 - 2 * (3 * (d : ℝ) + 1) ^ 2 / ((m : ℝ) - kd d + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hk0; linarith
      _ ≤ q := hcount
  have hS'card : S'.card ≤ m := hSm ▸ Finset.card_le_card hS'S
  have hq0 : q ≤ m := by rw [hqdef]; have : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _; linarith
  have hk1 : 1 ≤ kd d := by nlinarith
  have hS'lt : S'.card < m := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by
      have : (1 : ℝ) ≤ kd d := by exact_mod_cast hk1
      linarith) hhalf
    have : (S'.card : ℝ) < m := by rw [hqdef] at this; linarith
    exact_mod_cast this
  have hrec := ih S'.card hS'lt S' rfl dmax ((stageDeg_mono hS'card).trans hdmax)
    (hgen.mono hS'S)
  have hstep := connectable_of_removal hQ0 hQd hglue hrec
  have htel := telescope_64 hd (by omega) hq0 hhalf
  have hsub : ((S'.card : ℕ) : ℝ) = (m : ℝ) - q := by rw [hqdef]; ring
  rw [hsub] at hstep
  obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := hstep
  exact ⟨P, hP0, by linarith, K, hK, hSK, hKZ⟩

/-! ### From generic to arbitrary configurations -/

/-- If every `n`-point set that is generic up to degree `dmax` is connectable with degree `≤ B`,
then `D(n) ≤ ⌊B⌋ + 2`. -/
theorem D_le_of_generic_bound {n : ℕ} (hn : 1 ≤ n) (dmax : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hgen : ∀ S : Finset Plane, S.card = n → GenericUpTo dmax S → Connectable S B) :
    D n ≤ ⌊B⌋₊ + 2 := by
  apply D_le_of_forall hn
  intro S hS
  -- enumerate `S`
  set p : Fin n → Plane := fun i => (S.equivFin.symm (Fin.cast hS.symm i) : Plane) with hpdef
  have hpS : ∀ i, p i ∈ S := fun i => (S.equivFin.symm _).2
  have hSp : ∀ s ∈ S, ∃ i, p i = s := by
    intro s hs
    refine ⟨Fin.cast hS (S.equivFin ⟨s, hs⟩), ?_⟩
    simp [hpdef]
  -- generic approximations
  have happrox : ∀ j : ℕ, ∃ q : Fin n → Plane, Function.Injective q ∧
      (∀ i, dist (q i) (p i) < 1 / ((j : ℝ) + 1)) ∧ GenericUpTo dmax (Finset.univ.image q) :=
    fun j => exists_generic_near dmax p (by positivity)
  choose q hqinj hqdist hqgen using happrox
  have hqlim : ∀ i, Tendsto (fun j => q j i) atTop (𝓝 (p i)) := by
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => (hqdist j i).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hgood : ∀ j, ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ ⌊B⌋₊ ∧
      ∃ K : Set Plane, IsPreconnected K ∧ (∀ i, q j i ∈ K) ∧ K ⊆ zeroSet P := by
    intro j
    have hcard : (Finset.univ.image (q j)).card = n := by
      rw [Finset.card_image_of_injective _ (hqinj j), Finset.card_univ, Fintype.card_fin]
    obtain ⟨P, hP0, hPd, K, hK, hSK, hKZ⟩ := hgen _ hcard (hqgen j)
    refine ⟨P, hP0, Nat.le_floor hPd, K, hK, fun i => hSK ?_, hKZ⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨P, hP0, hPd, K, hK, hpK, hKZ⟩ := limit_lemma ⌊B⌋₊ p q hqlim hgood
  refine ⟨P, hP0, hPd, K, hK, ?_, hKZ⟩
  intro s hs
  obtain ⟨i, rfl⟩ := hSp s hs
  exact hpK i

/-- **Theorem II.1.1, upper bound:** `D(n) ≤ 64 √n + 2` for every `n ≥ 1`. -/
theorem D_le_sixtyfour_sqrt_add_two {n : ℕ} (hn : 1 ≤ n) :
    (D n : ℝ) ≤ 64 * Real.sqrt n + 2 := by
  have h := D_le_of_generic_bound hn (stageDeg n) (by positivity)
    (fun S hS hgen => generic_bound n S hS (stageDeg n) le_rfl hgen)
  have h1 : ((⌊64 * Real.sqrt n⌋₊ : ℕ) : ℝ) ≤ 64 * Real.sqrt n := Nat.floor_le (by positivity)
  have h2 : (D n : ℝ) ≤ ((⌊64 * Real.sqrt n⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  linarith

end ConnectingTheDots
