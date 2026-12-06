import ConnectingTheDots.Dim

/-!
# Passage to limits (Lemma II.5.1)

If labelled `n`-point configurations `q j` converge to `p`, and each `q j` lies in a connected
subset of `Z(P_j)` with `P_j ≠ 0`, `deg P_j ≤ D`, then `p` lies in a connected subset of `Z(P)`
for some nonzero `P` with `deg P ≤ D + 2`.

Proof (as in the paper): retract the connected sets radially into a large closed disk `B_R`,
so that they lie in `Z(b P_j)` with `b = x² + y² - R²`; normalise the coefficient vectors of the
`P_j`; and pass to a subsequence along which the coefficient vectors converge and the compact
connected sets converge in the Vietoris topology (= Hausdorff metric topology).  The limit set is
connected, contains the limit points, and lies in `Z(b P_*)`.
-/

open MvPolynomial Set Filter Topology TopologicalSpace

namespace ConnectingTheDots

/-- The squared Euclidean norm `x² + y²`. -/
def eNormSq (z : Plane) : ℝ := z 0 ^ 2 + z 1 ^ 2

lemma continuous_eNormSq : Continuous eNormSq := by unfold eNormSq; fun_prop

lemma eNormSq_nonneg (z : Plane) : 0 ≤ eNormSq z := by unfold eNormSq; positivity

lemma eNormSq_smul (c : ℝ) (z : Plane) : eNormSq (c • z) = c ^ 2 * eNormSq z := by
  simp only [eNormSq, Pi.smul_apply, smul_eq_mul]; ring

/-- `b(z) = x² + y² - R²`. -/
noncomputable def circlePoly (R : ℝ) : Poly := X 0 ^ 2 + X 1 ^ 2 - C (R ^ 2)

lemma eval_circlePoly (R : ℝ) (z : Plane) : eval z (circlePoly R) = eNormSq z - R ^ 2 := by
  simp [circlePoly, eNormSq]

lemma circlePoly_ne_zero (R : ℝ) : circlePoly R ≠ 0 := by
  intro h
  have h1 := congrArg (eval (fun _ => |R| + 1)) h
  rw [eval_circlePoly, map_zero] at h1
  simp only [eNormSq] at h1
  have : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
  nlinarith [abs_nonneg R]

lemma totalDegree_circlePoly_le (R : ℝ) : (circlePoly R).totalDegree ≤ 2 := by
  unfold circlePoly
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
  · rw [totalDegree_C]; norm_num

/-- Radial retraction onto the closed Euclidean disk of radius `R`. -/
noncomputable def radialRetract (R : ℝ) (z : Plane) : Plane :=
  if eNormSq z ≤ R ^ 2 then z else (R / Real.sqrt (eNormSq z)) • z

lemma continuous_radialRetract {R : ℝ} (hR : 0 < R) : Continuous (radialRetract R) := by
  unfold radialRetract
  apply continuous_if
  · intro z hz
    have hz' : eNormSq z = R ^ 2 := frontier_le_subset_eq continuous_eNormSq continuous_const hz
    rw [hz', Real.sqrt_sq hR.le, div_self hR.ne', one_smul]
  · exact continuous_id.continuousOn
  · have hsub : closure {z : Plane | ¬ eNormSq z ≤ R ^ 2} ⊆ {z | R ^ 2 ≤ eNormSq z} := by
      refine closure_minimal (fun z hz => le_of_lt (not_le.mp hz)) ?_
      exact isClosed_le continuous_const continuous_eNormSq
    have h1 : ContinuousOn (fun z : Plane => R / Real.sqrt (eNormSq z))
        (closure {z : Plane | ¬ eNormSq z ≤ R ^ 2}) := by
      refine ContinuousOn.div continuousOn_const (continuous_eNormSq.sqrt.continuousOn) ?_
      intro z hz
      have := hsub hz
      have hpos : 0 < eNormSq z := lt_of_lt_of_le (by positivity) this
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact h1.smul continuous_id.continuousOn

lemma radialRetract_of_le {R : ℝ} {z : Plane} (h : eNormSq z ≤ R ^ 2) : radialRetract R z = z := by
  simp [radialRetract, h]

lemma eNormSq_radialRetract_of_gt {R : ℝ} (hR : 0 < R) {z : Plane} (h : R ^ 2 < eNormSq z) :
    eNormSq (radialRetract R z) = R ^ 2 := by
  have hpos : 0 < eNormSq z := lt_trans (by positivity) h
  simp only [radialRetract, not_le.mpr h, ite_false, eNormSq_smul, div_pow,
    Real.sq_sqrt hpos.le]
  field_simp

lemma eNormSq_radialRetract_le {R : ℝ} (hR : 0 < R) (z : Plane) :
    eNormSq (radialRetract R z) ≤ R ^ 2 := by
  by_cases h : eNormSq z ≤ R ^ 2
  · rw [radialRetract_of_le h]; exact h
  · exact (eNormSq_radialRetract_of_gt hR (not_le.mp h)).le

/-! ### Coefficient vectors of polynomials of bounded degree -/

/-- Exponents of monomials of total degree at most `D`. -/
abbrev ExpSet (D : ℕ) : Set (Fin 2 →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ D}

noncomputable instance (D : ℕ) : Fintype (ExpSet D) := Fintype.ofFinite _

/-- The monomial basis of `𝒱_D`. -/
noncomputable def vdBasis (D : ℕ) : Module.Basis (ExpSet D) ℝ (Vd D) :=
  basisRestrictSupport ℝ (ExpSet D)

/-- The polynomial with coefficient vector `c` in the monomial basis of `𝒱_D`. -/
noncomputable def polyOfCoeffs (D : ℕ) (c : ExpSet D → ℝ) : Poly :=
  (((vdBasis D).equivFun.symm c : Vd D) : Poly)

lemma eval_polyOfCoeffs (D : ℕ) (c : ExpSet D → ℝ) (z : Plane) :
    eval z (polyOfCoeffs D c) = ∑ s, c s * eval z ((vdBasis D s : Vd D) : Poly) := by
  simp only [polyOfCoeffs, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
    Submodule.coe_smul, map_sum, smul_eval]

lemma continuous_eval_polyOfCoeffs (D : ℕ) :
    Continuous fun x : (ExpSet D → ℝ) × Plane => eval x.2 (polyOfCoeffs D x.1) := by
  simp only [eval_polyOfCoeffs]
  refine continuous_finsetSum _ fun s _ => ?_
  exact ((continuous_apply s).comp continuous_fst).mul
    ((MvPolynomial.continuous_eval _).comp continuous_snd)

lemma polyOfCoeffs_ne_zero {D : ℕ} {c : ExpSet D → ℝ} (hc : c ≠ 0) : polyOfCoeffs D c ≠ 0 := by
  intro h
  apply hc
  have : (vdBasis D).equivFun.symm c = 0 := Subtype.ext h
  have h2 := congrArg (vdBasis D).equivFun this
  rwa [LinearEquiv.apply_symm_apply, map_zero] at h2

lemma totalDegree_polyOfCoeffs_le (D : ℕ) (c : ExpSet D → ℝ) : (polyOfCoeffs D c).totalDegree ≤ D :=
  mem_Vd.mp ((vdBasis D).equivFun.symm c).2

lemma polyOfCoeffs_smul {D : ℕ} (P : Poly) (hP : P.totalDegree ≤ D) (a : ℝ) :
    polyOfCoeffs D (a • (vdBasis D).equivFun ⟨P, mem_Vd.mpr hP⟩) = C a * P := by
  simp only [polyOfCoeffs, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_smul,
    smul_eq_C_mul]

/-! ### The limit lemma -/

/-- **Lemma II.5.1 (limit lemma).** -/
theorem limit_lemma {n : ℕ} (D : ℕ) (p : Fin n → Plane) (q : ℕ → Fin n → Plane)
    (hq : ∀ i, Tendsto (fun j => q j i) atTop (𝓝 (p i)))
    (hgood : ∀ j, ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∃ K : Set Plane, IsPreconnected K ∧ (∀ i, q j i ∈ K) ∧ K ⊆ zeroSet P) :
    ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D + 2 ∧
      ∃ K : Set Plane, IsPreconnected K ∧ (∀ i, p i ∈ K) ∧ K ⊆ zeroSet P := by
  choose P hP0 hPdeg K hKconn hqK hKZ using hgood
  -- a disk containing all configurations in its interior
  have hbdd : Bornology.IsBounded ((⋃ i, range fun j => q j i) ∪ range p) :=
    (Bornology.isBounded_iUnion.mpr fun i => Metric.isBounded_range_of_tendsto _ (hq i)).union
      (Set.finite_range p).isBounded
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hbdd
  set R : ℝ := 2 * |R₀| + 1 with hRdef
  have hR : 0 < R := by positivity
  have hin : ∀ z ∈ (⋃ i, range fun j => q j i) ∪ range p, eNormSq z ≤ R ^ 2 := by
    intro z hz
    have hz' := hR₀ hz
    rw [mem_closedBall_zero_iff] at hz'
    have h0 : |z 0| ≤ |R₀| := (norm_le_pi_norm z 0).trans (hz'.trans (le_abs_self R₀))
    have h1 : |z 1| ≤ |R₀| := (norm_le_pi_norm z 1).trans (hz'.trans (le_abs_self R₀))
    have e0 : z 0 ^ 2 ≤ |R₀| ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have e1 : z 1 ^ 2 ≤ |R₀| ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    simp only [eNormSq, hRdef]
    nlinarith [abs_nonneg R₀]
  have hqin : ∀ j i, eNormSq (q j i) ≤ R ^ 2 := fun j i =>
    hin _ (Or.inl (mem_iUnion.mpr ⟨i, j, rfl⟩))
  have hpin : ∀ i, eNormSq (p i) ≤ R ^ 2 := fun i => hin _ (Or.inr ⟨i, rfl⟩)
  -- the disk is compact
  set Disk : Set Plane := {z | eNormSq z ≤ R ^ 2} with hDiskdef
  have hDiskc : IsCompact Disk := by
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset
      (isClosed_le continuous_eNormSq continuous_const) ?_
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs]
    have hz' : z 0 ^ 2 + z 1 ^ 2 ≤ R ^ 2 := hz
    have hall : ∀ i, z i ^ 2 ≤ R ^ 2 :=
      Fin.forall_fin_two.mpr ⟨by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 0)]⟩
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hall i) hR.le)
  -- retracted connected sets
  set ρ := radialRetract R with hρdef
  have hρcont : Continuous ρ := continuous_radialRetract hR
  set b := circlePoly R with hbdef
  set Lset : ℕ → Set Plane := fun j => closure (ρ '' K j) with hLsetdef
  have hLdisk : ∀ j, Lset j ⊆ Disk := by
    intro j
    refine closure_minimal ?_ (isClosed_le continuous_eNormSq continuous_const)
    rintro _ ⟨z, -, rfl⟩
    exact eNormSq_radialRetract_le hR z
  have hLc : ∀ j, IsCompact (Lset j) := fun j => hDiskc.of_isClosed_subset isClosed_closure (hLdisk j)
  have hLconn : ∀ j, IsPreconnected (Lset j) := fun j =>
    ((hKconn j).image ρ hρcont.continuousOn).closure
  have hLZ : ∀ j, Lset j ⊆ zeroSet (b * P j) := by
    intro j
    refine closure_minimal ?_ (isClosed_zeroSet _)
    rintro _ ⟨z, hz, rfl⟩
    rw [zeroSet_mul]
    by_cases hzle : eNormSq z ≤ R ^ 2
    · right; rw [hρdef, radialRetract_of_le hzle]; exact hKZ j hz
    · left
      rw [mem_zeroSet, hbdef, eval_circlePoly, hρdef,
        eNormSq_radialRetract_of_gt hR (not_le.mp hzle)]
      ring
  have hqL : ∀ j i, q j i ∈ Lset j := by
    intro j i
    apply subset_closure
    exact ⟨q j i, hqK j i, by rw [hρdef, radialRetract_of_le (hqin j i)]⟩
  set L : ℕ → Compacts Plane := fun j => ⟨Lset j, hLc j⟩ with hLdef
  -- normalised coefficient vectors
  set v : ℕ → (ExpSet D → ℝ) := fun j => (vdBasis D).equivFun ⟨P j, mem_Vd.mpr (hPdeg j)⟩
    with hvdef
  have hv0 : ∀ j, v j ≠ 0 := by
    intro j h
    apply hP0 j
    have : (⟨P j, mem_Vd.mpr (hPdeg j)⟩ : Vd D) = 0 := by
      have := congrArg (vdBasis D).equivFun.symm h
      simpa [hvdef] using this
    exact congrArg Subtype.val this
  set c : ℕ → (ExpSet D → ℝ) := fun j => ‖v j‖⁻¹ • v j with hcdef
  have hcsphere : ∀ j, c j ∈ Metric.sphere (0 : ExpSet D → ℝ) 1 := by
    intro j
    rw [mem_sphere_zero_iff_norm, hcdef, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 j))]
  have hcpoly : ∀ j, polyOfCoeffs D (c j) = C (‖v j‖⁻¹) * P j := fun j =>
    polyOfCoeffs_smul (P j) (hPdeg j) _
  -- extract a convergent subsequence
  set S := Metric.sphere (0 : ExpSet D → ℝ) 1 ×ˢ {M : Compacts Plane | (M : Set Plane) ⊆ Disk}
  have hSc : IsCompact S :=
    (isCompact_sphere _ _).prod (Compacts.isCompact_subsets_of_isCompact hDiskc)
  have hmemS : ∀ j, (c j, L j) ∈ S := fun j => ⟨hcsphere j, hLdisk j⟩
  obtain ⟨⟨cs, Ls⟩, ⟨hcs, -⟩, φ, hφ, hlim⟩ := hSc.tendsto_subseq hmemS
  have hclim : Tendsto (fun j => c (φ j)) atTop (𝓝 cs) :=
    ((continuous_fst.tendsto _).comp hlim)
  have hLlim : Tendsto (fun j => L (φ j)) atTop (𝓝 Ls) :=
    ((continuous_snd.tendsto _).comp hlim)
  have hqlim : ∀ i, Tendsto (fun j => q (φ j) i) atTop (𝓝 (p i)) := fun i =>
    (hq i).comp hφ.tendsto_atTop
  have hcs0 : cs ≠ 0 := by
    intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hcs; norm_num at hcs
  set Pstar := b * polyOfCoeffs D cs with hPstardef
  refine ⟨Pstar, mul_ne_zero (circlePoly_ne_zero R) (polyOfCoeffs_ne_zero hcs0), ?_,
    (Ls : Set Plane), ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    have h1 : b.totalDegree ≤ 2 := totalDegree_circlePoly_le R
    have h2 := totalDegree_polyOfCoeffs_le D cs
    omega
  · -- the limit is preconnected
    rw [isPreconnected_closed_iff]
    intro A A' hA hA' hcover hAne hA'ne
    by_contra hempty
    have hdisj : Disjoint ((Ls : Set Plane) ∩ A) ((Ls : Set Plane) ∩ A') := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact hempty ⟨x, hx.1, hx.2, hx'.2⟩
    obtain ⟨U, U', hU, hU', hAU, hA'U', hUU'⟩ :=
      SeparatedNhds.of_isCompact_isCompact (Ls.isCompact.inter_right hA)
        (Ls.isCompact.inter_right hA') hdisj
    have hopen : IsOpen {M : Compacts Plane | (M : Set Plane) ⊆ U ∪ U' ∧
        ((M : Set Plane) ∩ U).Nonempty ∧ ((M : Set Plane) ∩ U').Nonempty} :=
      (Compacts.isOpen_subsets_of_isOpen (hU.union hU')).inter
        ((Compacts.isOpen_inter_nonempty_of_isOpen hU).inter
          (Compacts.isOpen_inter_nonempty_of_isOpen hU'))
    have hLsmem : Ls ∈ {M : Compacts Plane | (M : Set Plane) ⊆ U ∪ U' ∧
        ((M : Set Plane) ∩ U).Nonempty ∧ ((M : Set Plane) ∩ U').Nonempty} := by
      refine ⟨fun x hx => ?_, ?_, ?_⟩
      · rcases hcover hx with h | h
        · exact Or.inl (hAU ⟨hx, h⟩)
        · exact Or.inr (hA'U' ⟨hx, h⟩)
      · obtain ⟨x, hx, hxA⟩ := hAne; exact ⟨x, hx, hAU ⟨hx, hxA⟩⟩
      · obtain ⟨x, hx, hxA⟩ := hA'ne; exact ⟨x, hx, hA'U' ⟨hx, hxA⟩⟩
    obtain ⟨j, hj⟩ := (hLlim.eventually (hopen.mem_nhds hLsmem)).exists
    obtain ⟨hjcover, hjU, hjU'⟩ := hj
    obtain ⟨x, hx, hxUU'⟩ := hLconn (φ j) U U' hU hU' hjcover hjU hjU'
    exact Set.disjoint_left.mp hUU' hxUU'.1 hxUU'.2
  · -- the limit contains the limit points
    intro i
    by_contra hpi
    obtain ⟨U, V, hU, hV, hLU, hpV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact Ls.isCompact isCompact_singleton
        (Set.disjoint_singleton_right.mpr hpi)
    have h1 : ∀ᶠ j in atTop, L (φ j) ∈ {M : Compacts Plane | (M : Set Plane) ⊆ U} :=
      hLlim.eventually ((Compacts.isOpen_subsets_of_isOpen hU).mem_nhds hLU)
    have h2 : ∀ᶠ j in atTop, q (φ j) i ∈ V := (hqlim i).eventually (hV.mem_nhds (hpV rfl))
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact Set.disjoint_left.mp hUV (hj1 (hqL (φ j) i)) hj2
  · -- the limit lies in the zero set
    intro z hz
    by_contra hzZ
    rw [mem_zeroSet, hPstardef, eval_mul] at hzZ
    set F : (ExpSet D → ℝ) × Plane → ℝ := fun x => eval x.2 b * eval x.2 (polyOfCoeffs D x.1)
      with hFdef
    have hFcont : Continuous F :=
      ((MvPolynomial.continuous_eval b).comp continuous_snd).mul (continuous_eval_polyOfCoeffs D)
    have hFne : F (cs, z) ≠ 0 := hzZ
    have hopen : IsOpen {x : (ExpSet D → ℝ) × Plane | F x ≠ 0} :=
      isOpen_ne_fun hFcont continuous_const
    obtain ⟨N, V, hN, hV, hcsN, hzV, hNV⟩ := isOpen_prod_iff.mp hopen cs z hFne
    have h1 : ∀ᶠ j in atTop, c (φ j) ∈ N := hclim.eventually (hN.mem_nhds hcsN)
    have h2 : ∀ᶠ j in atTop, L (φ j) ∈ {M : Compacts Plane | ((M : Set Plane) ∩ V).Nonempty} :=
      hLlim.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds ⟨z, hz, hzV⟩)
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    obtain ⟨w, hwL, hwV⟩ := hj2
    have hFw : F (c (φ j), w) ≠ 0 := hNV (mk_mem_prod hj1 hwV)
    apply hFw
    have hwZ := hLZ (φ j) hwL
    rw [mem_zeroSet, eval_mul] at hwZ
    simp only [hFdef, hcpoly, eval_mul, eval_C]
    calc eval w b * (‖v (φ j)‖⁻¹ * eval w (P (φ j)))
        = ‖v (φ j)‖⁻¹ * (eval w b * eval w (P (φ j))) := by ring
      _ = 0 := by rw [hwZ, mul_zero]

end ConnectingTheDots
