import ConnectingTheDots.Dim

/-!
# The lower bound `D(n) ≥ ⌊(√(8n+1) - 1)/2⌋`

The triangular grid `{(i, j) ∈ ℕ² | i + j ≤ m}` has `(m+1)(m+2)/2` points and no nonzero
polynomial of total degree `≤ m` vanishes on it (combinatorial Nullstellensatz).  If
`d(d+1)/2 ≤ n`, padding the grid for `m = d - 1` to `n` points gives an `n`-point set that lies
in no zero set of a nonzero polynomial of degree `< d`.
-/

open MvPolynomial Set Finset

namespace ConnectingTheDots

/-- The grid point `(i, j) ∈ ℝ²`. -/
def gridPt (p : ℕ × ℕ) : Plane := ![(p.1 : ℝ), (p.2 : ℝ)]

lemma gridPt_injective : Function.Injective gridPt := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [gridPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- The triangular grid `{(i, j) | i + j ≤ m}` as a subset of the plane. -/
noncomputable def gridSet (m : ℕ) : Finset Plane := (triangle m).image gridPt

lemma card_gridSet (m : ℕ) : (gridSet m).card = (m + 1) * (m + 2) / 2 := by
  rw [gridSet, Finset.card_image_of_injective _ gridPt_injective, card_triangle]

lemma sum_eq_degree (t : Fin 2 →₀ ℕ) : (t.sum fun _ e => e) = t 0 + t 1 := sum_exp t

/-- No nonzero polynomial of total degree at most `m` vanishes on the triangular grid. -/
theorem eq_zero_of_vanishes_on_gridSet {m : ℕ} {P : Poly} (hdeg : P.totalDegree ≤ m)
    (hvan : ∀ z ∈ gridSet m, eval z P = 0) : P = 0 := by
  by_contra hP
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP
  obtain ⟨t, ht, htdeg⟩ := Finset.exists_mem_eq_sup P.support hsupp (fun s => s.sum fun _ e => e)
  have htot : P.totalDegree = Finsupp.degree t := by
    rw [totalDegree, htdeg, Finsupp.degree_eq_sum, sum_eq_degree, Fin.sum_univ_two]
  have hcoeff : P.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
  let S : Fin 2 → Finset ℝ := fun i => (Finset.range (t i + 1)).image (fun j : ℕ => (j : ℝ))
  have hS : ∀ i, t i < (S i).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range]
    omega
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t hcoeff htot S hS
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp (hs 0)
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (hs 1)
  have hsgrid : s = gridPt (a, b) := by
    funext i
    fin_cases i
    · simp [gridPt, ha']
    · simp [gridPt, hb']
  apply hne
  apply hvan
  rw [hsgrid, gridSet]
  apply Finset.mem_image_of_mem
  rw [mem_triangle]
  have := Finset.mem_range.mp ha
  have := Finset.mem_range.mp hb
  have hdeg' : t 0 + t 1 ≤ m := by
    rw [htot, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg; exact hdeg
  simp only
  omega

/-- If `d(d+1) ≤ 2n` then `d ≤ D(n)`. -/
theorem le_D_of_mul_le {n d : ℕ} (h : d * (d + 1) ≤ 2 * n) : d ≤ D n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.zero_le _
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hcard : (gridSet m).card ≤ n := by
    rw [card_gridSet]
    have : (m + 1) * (m + 2) / 2 * 2 ≤ (m + 1) * (m + 2) := Nat.div_mul_le_self _ _
    have : (m + 1) * (m + 2) ≤ 2 * n := by nlinarith
    omega
  obtain ⟨S, hGS, hScard⟩ := Infinite.exists_superset_card_eq (gridSet m) n hcard
  apply le_D (admissibleDegrees_nonempty n)
  intro D' hD'
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP0, hPdeg, x, -, hSx⟩ := hD' S hScard
  apply hP0
  apply eq_zero_of_vanishes_on_gridSet (m := m) (by omega)
  intro z hz
  exact connectedComponentIn_subset _ _ (hSx (hGS hz))

/-- `⌊(√(8n+1) - 1)/2⌋ ≤ D(n)` (the lower bound of Theorem II.1.1). -/
theorem floor_le_D (n : ℕ) : (⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋ : ℝ) ≤ D n := by
  set a : ℝ := (Real.sqrt (8 * n + 1) - 1) / 2 with ha
  have hsq : 1 ≤ Real.sqrt (8 * n + 1) := by
    have h1 : (1 : ℝ) ≤ 8 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq' (by simp)
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hfl0 : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
  set d : ℕ := ⌊a⌋.toNat with hd
  have hdcast : ((d : ℤ) : ℝ) = (⌊a⌋ : ℝ) := by rw [hd, Int.toNat_of_nonneg hfl0]
  have hdle : (d : ℝ) ≤ a := by
    have := Int.floor_le a
    rw [← hdcast] at this
    exact_mod_cast this
  have hmul : d * (d + 1) ≤ 2 * n := by
    have h1 : 2 * (d : ℝ) + 1 ≤ Real.sqrt (8 * n + 1) := by rw [ha] at hdle; linarith
    have h2 : (2 * (d : ℝ) + 1) ^ 2 ≤ 8 * n + 1 := by
      have h0 : 0 ≤ 2 * (d : ℝ) + 1 := by positivity
      calc (2 * (d : ℝ) + 1) ^ 2 ≤ Real.sqrt (8 * n + 1) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 8 * n + 1 := Real.sq_sqrt (by positivity)
    have h3 : ((d * (d + 1) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast h3
  have := le_D_of_mul_le hmul
  rw [← hdcast]
  exact_mod_cast this

end ConnectingTheDots
