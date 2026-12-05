# Final report

Lean 4 / Mathlib formalization of *Connecting the Dots: A Folklore Problem in Real Algebraic
Geometry* (curated by Paata Ivanisvili and Aleksandr Logunov; Vibe proofs, paatai.github.io).
Canonical source: `paper/connecting_the_dots.tex`.

## 1. Result

Both main theorems are stated faithfully and proved **unconditionally**: no `sorry`, `admit`,
`native_decide`, custom `axiom`, or extra hypothesis. `lake build` succeeds with no warnings
(Lean `v4.36.0`, Mathlib `v4.36.0`). The development has about 4,000 lines of Lean in
`ConnectingTheDots/`.

| Paper | Lean theorem (`ConnectingTheDots/Main.lean`) | Hypotheses |
|---|---|---|
| Theorem II.1.1: `⌊(√(8n+1) - 1)/2⌋ ≤ D(n) ≤ 64√n + 2` for `n ≥ 1` | `theorem_II_1_1` | none |
| Theorem II.1.1: `lim sup D(n)/√n < 44.23` | `theorem_II_1_1_limsup`, `theorem_II_1_1_limsup'` | none |
| Part I, Theorem: for every `d ≥ 2` some `A_d` has `D(n) ≤ ((d+1)/h) n + A_d` | `partI_theorem` | none |
| Part I, Theorem: `D(n) = o(n)` | `partI_D_isLittleO` | none |
| (extra) `D(n)` is the same on `EuclideanSpace ℝ (Fin 2)` | `DE_eq_D` (`Euclidean.lean`) | none |

### Axioms

`lake env lean scripts/PrintAxioms.lean`:

```
'ConnectingTheDots.theorem_II_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.theorem_II_1_1_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.theorem_II_1_1_limsup'' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.partI_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.partI_D_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.DE_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env lean scripts/CheckProject.lean` checks every constant in the `ConnectingTheDots`
namespace:

```
checked 453 constants in namespace ConnectingTheDots
axioms declared in the project: []
constants depending on sorryAx: []
```

## 2. Definitions and statements

`ConnectingTheDots/Defs.lean`:

```lean
abbrev Plane := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ
def zeroSet (P : Poly) : Set Plane := {z | eval z P = 0}
def OnOneComponent (P : Poly) (S : Set Plane) : Prop :=
  ∃ x ∈ zeroSet P, S ⊆ connectedComponentIn (zeroSet P) x
def AdmissibleDegrees (n : ℕ) : Set ℕ :=
  {D | ∀ S : Finset Plane, S.card = n →
      ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D ∧ OnOneComponent P S}
noncomputable def D (n : ℕ) : ℕ := sInf (AdmissibleDegrees n)
```

Faithfulness:

* `Fin 2 → ℝ` carries the product topology, which is the Euclidean topology of `ℝ²`. To remove
  any doubt, `Euclidean.lean` defines the same quantity `DE n` on `EuclideanSpace ℝ (Fin 2)`
  (Euclidean norm) and proves `DE n = D n`.
* "Lies in a single connected component of `Z(P)`" is `OnOneComponent`, using Mathlib's
  `connectedComponentIn`. `onOneComponent_iff` shows it is equivalent to "some connected subset
  of `Z(P)` contains `S`".
* "Total degree" is `MvPolynomial.totalDegree`; `P ≠ 0` is required; reducible `P` are allowed.
* "Least integer": `AdmissibleDegrees n` is nonempty (`admissibleDegrees_nonempty`, via
  `D(n) ≤ n` for `n ≥ 1`), so `D n` is its minimum (`D_spec`). For `n = 0` the definition asks
  for a nonempty zero set, so `D(0) = 1` (only `D(0) ≤ 1`, `D_zero_le`, is used); Theorem II.1.1
  is only about `n ≥ 1`, and the Part I bound is proved for all `n`.
* The `lim sup` is stated twice: as "some `c < 44.23` bounds `D(n)/√n` eventually" and with
  `Filter.limsup` together with boundedness (in `ℝ`, `Filter.limsup` of an unbounded sequence is
  a junk value, so boundedness is part of the statement).
* Part I: `partI_k d = binom(d+2,2) - 1` and `partI_h d = ⌊partI_k d / 2⌋` (natural-number
  division), exactly as in the TeX.

## 3. Proof architecture

| File | Content | Paper |
|---|---|---|
| `Basic.lean` | zero sets of products, `onOneComponent_iff`, lines, `D(n) ≤ n` | Part I intro, §II.4 |
| `Poly.lean` | `hasFDerivAt_eval` (formal = Fréchet derivative), `totalDegree_pderiv_le`, polynomials vanishing on open sets, proportionality from a vanishing Wronskian | used throughout |
| `Dim.lean` | `finrank_Vd : dim 𝒱_d = (d+1)(d+2)/2`, `N_d`, `k_d` | (II.2) |
| `LowerBound.lean` | triangular grid + combinatorial Nullstellensatz; `floor_le_D` | §II.2 |
| `Separation.lean` | `separation` | Lemma II.2.2 |
| `Limit.lean` | `limit_lemma` | Lemma II.5.1 |
| `Bezout.lean` | `card_le_of_isRelPrime`, `card_nonsingular_le` | Bézout in Lemma II.3.1 |
| `WitnessesGeom.lean` | `r = F/G`, lower components `W_v`, `lowerComp_disjoint`, witness paths | Lemma II.3.1 |
| `WitnessesCount.lean` | barrier `H_c`, `critPoly` (`G³∇H_c/2`), Sard, `card_exceptional_le`, `card_not_hasWitnesses_le` | Lemma II.3.1 |
| `Generic.lean` | `GenericAt`, `exists_generic_near` | Lemma II.2.1 |
| `Removal.lean` | pencils, good points, double counting, `removal_step` | Proposition II.4.1 |
| `UpperBound.lean` | `telescope_64`, `generic_bound`, `D_le_of_generic_bound`, `D_le_sixtyfour_sqrt_add_two` | §§II.4–II.5 |
| `Asymptotics.lean` | limits of `k/m`, `b_d/m`, `eventually_stage`, `generic_bound_refined`, `eventually_D_div_sqrt_le` | §II.6 |
| `Main.lean` | main theorems | Thm II.1.1, Part I |
| `Euclidean.lean` | `DE_eq_D` | (faithfulness) |

Mathlib results used for the deep inputs: the combinatorial Nullstellensatz
(`MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`,
`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`), the equidimensional Sard theorem
(`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), lifting through covering
maps from simply connected spaces (`IsCoveringMap.existsUnique_continuousMap_lifts`,
`AddCircle.isCoveringMap_coe`), components as quasi-components in compact Hausdorff spaces
(`connectedComponent_eq_iInter_isClopen`), compactness of the Vietoris topology
(`TopologicalSpace.Compacts.isCompact_subsets_of_isCompact`), and the UFD structure of
`MvPolynomial (Fin 2) ℝ`.

## 4. Verification of Part II

The paper was checked line by line while formalizing. **No statement of Part II was found to be
false.** Two auxiliary lemmas were proved in a different form, and several steps that are only
sketched were filled in. Section by section:

### §II.1–II.2, lower bound

The argument "evaluations span `𝒱_d*`, so `N_d` points impose independent conditions" is correct.
We use instead the explicit triangular grid `{(i,j) ∈ ℕ² : i + j ≤ d-1}` with `d(d+1)/2` points,
on which no nonzero polynomial of degree `≤ d-1` vanishes (combinatorial Nullstellensatz,
`eq_zero_of_vanishes_on_gridSet`). Together with `d(d+1) ≤ 2n` for
`d = ⌊(√(8n+1) - 1)/2⌋` this gives the lower bound exactly as stated.

### Lemma II.2.1 (generic interpolation) — repaired

*Paper.* A dense set of configurations such that (i) every subset of at most `N_d` points gives
independent evaluations on `𝒱_d`, and (ii) every interpolant through `k_d` points has nonzero
gradient at every real zero. Density of (ii) is argued via the discriminant of the degree-`d`
homogenization as a polynomial in the point coordinates, nonzero at a configuration on the
Fermat curve.

*Assessment.* The argument is a plausible sketch, but it relies on the existence and properties
of the discriminant of plane curves (elimination theory), which is far from Mathlib and is not
formalized. More importantly, property (ii) is stronger than what the proof uses.

*Repair* (`Generic.lean`). We define

```lean
def InterpOK (d : ℕ) (T : Finset Plane) : Prop :=
  ∀ f : Plane → ℝ, ∃ Q : Poly, Q.totalDegree ≤ d ∧ ∀ t ∈ T, eval t Q = f t
def SmoothOK (d : ℕ) (T : Finset Plane) (b : Plane) : Prop :=
  ∃ Q : Poly, Q.totalDegree ≤ d ∧ (∀ t ∈ T, eval t Q = 0) ∧ grad Q b ≠ 0
def GenericAt (d : ℕ) (S : Finset Plane) : Prop :=
  (∀ T ⊆ S, T.card ≤ Nd d → InterpOK d T) ∧
    (∀ T ⊆ S, T.card ≤ kd d → ∀ b ∈ T, SmoothOK d T b)
```

For `|T| = k_d`, `SmoothOK` says that the interpolating curve through `T` is nonsingular at the
points of `T`; this is exactly what Proposition II.4.1 needs (it gives `∇r(v) ≠ 0`). We prove

```lean
theorem exists_generic_near (dmax : ℕ) : ∀ {n : ℕ} (p : Fin n → Plane) {ε : ℝ}, 0 < ε →
    ∃ q : Fin n → Plane, Function.Injective q ∧ (∀ i, dist (q i) (p i) < ε) ∧
      GenericUpTo dmax (Finset.univ.image q)
```

by adding the points one at a time: given a generic set, the positions of a new point that
spoil genericity lie in the zero set of a nonzero polynomial (three linear-algebra lemmas:
`generically_interpOK`, `generically_smoothOK_old`, `generically_smoothOK_new`; the last uses
that `Q₂∇Q₁ - Q₁∇Q₂ ≢ 0` for independent `Q₁, Q₂`). Such zero sets have empty interior.

### Lemma II.2.2 (separation) — strengthened

*Paper.* `Z(Q)` nonsingular; a path from `u` to `w` meets `Z(Q)` once, at `v`, with a sign
change; then every connected set containing `u, w` meets the component `C_v`. Proof: components
of a smooth curve are circles or proper lines, which separate the plane (Jordan curve theorem).

*Assessment.* Correct, but the Jordan curve theorem is not in Mathlib, and nonsingularity of the
whole curve is what forces the strong genericity in Lemma II.2.1.

*Repair* (`Separation.lean`). For every **continuous** `Q`:

```lean
theorem separation {Q : Plane → ℝ} (hQ : Continuous Q) {u w v : Plane} (γ : Path u w)
    (s : unitInterval) (hγs : γ s = v) (hQv : Q v = 0)
    (hlt : ∀ t, t < s → Q (γ t) < 0) (hgt : ∀ t, s < t → 0 < Q (γ t))
    {K : Set Plane} (hK : IsPreconnected K) (huK : u ∈ K) (hwK : w ∈ K) :
    (K ∩ connectedComponentIn {z | Q z = 0} v).Nonempty
```

Proof. If not, there is a path `α` from `w` to `u` avoiding `C_v` (components of open subsets
of the plane are path connected). In a large closed ball `B`, the component of `v` in the
compact set `Z(Q) ∩ B` is an intersection of relatively clopen sets, so a relatively clopen
`Y ∋ v` avoids `α`. A Urysohn function separates `Y` from the rest of `Z(Q) ∩ B`, and on its
`< 1/2` region we put `φ = [(1 + clamp(Q/δ))/2] ∈ ℝ/ℤ`, extended by `0`; `φ` is continuous on
the plane. Since the plane is simply connected, `φ` lifts to a real function `g`. Along `γ`
the lift increases by exactly `1`, along `α` it is constant, contradicting `γ(0) = α(1)`,
`γ(1) = α(0)`. No smoothness of `Z(Q)` is used; the sign change encodes two-sidedness.

### Lemma II.3.1 (two witnesses) — verified as stated

Formal statement (`WitnessesCount.lean`), with `r = F/G` and `wron F G = G∇F - F∇G`:

```lean
theorem card_not_hasWitnesses_le {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hGd : G.totalDegree ≤ d) (V : Finset Plane) (hVG : ∀ v ∈ V, eval v G ≠ 0)
    (hVJ : ∀ v ∈ V, wron F G v ≠ 0) (hinj : Set.InjOn (ratio F G) V) :
    (V.filter fun v => ¬ HasWitnesses F G V v).card ≤ 2 * (3 * d + 1) ^ 2
```

`HasWitnesses F G V v` is exactly the paper's conclusion (`u, w ∈ V \ {v}`, a path in `U`, below
`r(v)` before `s` and above after). Every step of the paper's proof was checked:

* the local lower side: we use the segment `v - τ(G∇F - F∇G)(v)`, `0 < τ ≤ τ₀`, instead of a
  coordinate rectangle (`local_sides`, `lowerComp`);
* disjointness of the lower components of points exceptional from below
  (`lowerComp_disjoint`): exactly the paper's argument;
* compact sublevel sets of `H_c` in `U` (the set `{E² + ε + ε‖z-c‖²G² ≤ λG²}` is closed and
  bounded and lies in `{G ≠ 0}`), the minimum on `closure(W_v) ∩ {H_c ≤ H_c(z_v)}` lies in `W_v`
  because `r = r(v)` on the relative boundary (`exists_isLocalMin_mem_lowerComp`);
* `G³ ∇H_c/2 = EG∇E - (E² + ε)∇G + εG³(z - c)` with `E = F - TG` (`hasFDerivAt_barrier`), whose
  entries have degree `≤ 3d + 1` (`totalDegree_critPoly_le`);
* a regular value `c` with `|cᵢ| < 1` of `Φ(z) = z + ∇h(z)/(2ε)` by Sard
  (`exists_regular_value`); at critical points the Jacobian of the polynomial pair is
  `εG³ DΦ` (`jacDet_critPoly_ne_zero`);
* Bézout's bound `≤ (3d+1)²` for nonsingular common zeros (`Bezout.lean`): proved over `ℝ` by
  the Hilbert-function dimension count for coprime pairs, after cancelling a common divisor of
  maximal degree; a nonsingular common zero cannot lie on a common factor (the paper's remark);
* the symmetric bound from above via `F ↦ -F`, and the witness path through the two adjacent
  components (`hasWitnesses_of_not_exceptional`).

### Proposition II.4.1 (one removal step) — verified as stated

```lean
theorem removal_step {d : ℕ} (hd : 1 ≤ d) {S : Finset Plane} (hgen : GenericAt d S)
    (hm : kd d + 1 ≤ S.card) :
    ∃ S' ⊆ S, ∃ Q : Poly, Q ≠ 0 ∧ Q.totalDegree ≤ d ∧
      (kd d : ℝ) * (1 - 2 * (3 * d + 1 : ℝ) ^ 2 / ((S.card : ℝ) - kd d + 1)) ≤
        (S.card : ℝ) - S'.card ∧
      ∀ K : Set Plane, IsPreconnected K → (S' : Set Plane) ⊆ K →
        ∃ K' : Set Plane, IsPreconnected K' ∧ (S : Set Plane) ⊆ K' ∧ K' ⊆ K ∪ zeroSet Q
```

The paper's proof works as written: the pencil through `B` has dimension two, `G` can be chosen
nonzero at all candidates (finitely many excluded values of a parameter), the values `r(v)` are
distinct (`N_d` independent conditions), `∇r(v) ≠ 0` (here from `SmoothOK`), and the double
counting `binom(m,k) k = binom(m,k-1)(m-k+1)` gives a `k`-set `A` with at least
`k(1 - b_d/(m-k+1))` good points. The interpolant `Q_A` is proportional to each `Q_v`, and `G`
has constant sign along the witness path, so `Q_A` changes sign exactly at `v`; the strengthened
separation lemma then glues the components. The paper assumes `d ≥ 2`; the formal version only
needs `d ≥ 1`.

### §II.4 (choice of degree, iteration) — verified

For `m ≥ 256` and `d = ⌊√m/8⌋` (computed as `Nat.sqrt m / 8`): `d ≥ 2`,
`64d² ≤ m < 64(d+1)²`, `k + 2b_d ≤ 51d² ≤ m`, hence at least `k/2` points are removed, and
`d ≤ 64(√m - √m')` (`telescope_64`, i.e. (II.6)). Below `256` points, lines through a common
point give degree `s ≤ 16√s`. Strong induction gives degree `≤ 64√m` for generic sets
(`generic_bound`).

### Lemma II.5.1 (limit lemma) — verified

Formalized with the Euclidean disk, `b = x² + y² - R²`, the radial retraction, normalized
coefficient vectors in the monomial basis of `𝒱_D`, and the Vietoris topology on compact sets
(which coincides with the Hausdorff-metric topology). The limit set is connected, contains the
limit points (also coincident ones), and lies in `Z(bP_*)` (`limit_lemma`). Combined with
density of generic configurations this gives `D(n) ≤ ⌊B⌋ + 2` whenever generic sets admit
degree `≤ B` (`D_le_of_generic_bound`), hence `D(n) ≤ 64√n + 2`.

### §II.6 (asymptotic coefficient) — verified

With `a = 27/200` and `d = ⌊a√m⌋`, we prove `k/m → a²/2`, `2(3d+1)²/m → 18a²`, and that the
removed proportion tends to `β(a) = (a²/2)(1 - 18a²/(1 - a²/2))`. The exact rational inequality
`β(a) > 2a/c - (a/c)²` holds both for the paper's `c = 4423/100` (`paper_exact_check`) and for
`c = 44229/1000`, which we use (`numerics_beta`). It gives `d ≤ c(√m - √m')` at all large stages
(`eventually_stage`), hence `D(n) ≤ c√n + O(1)` and `D(n)/√n ≤ 44.2295 < 44.23` eventually.

The paper's minimization (root `y ≈ 0.00921215119` of (II.13), `a ≈ 0.135115226`,
`L(a) ≈ 44.22620514`) is not needed for the theorem and is not formalized. A floating-point
check confirms these values: bisection gives `y = 0.0092121512`, `a = 0.1351152257`,
`L(a) = 44.2262051`, and a brute-force minimization of `L` agrees. The identities
`β - x β' = 36y²`, `1 - s = 36y²` and (II.13) were also re-derived by hand.

### Remark on the projective problem (§II.1)

Not formalized (it cites Degtyarev–Kharlamov's Propositions 4.7.2 and 4.7.4). The deduction
`n ≤ c'(D(n))` is correct: an affine configuration that lies on one connected subset of an affine
curve of degree `D(n)` lies on one real component of its projective closure, and adding real
lines only merges components.

## 5. Review of Part I (not formalized; statement derived from Part II)

The Part I theorem follows from `D(n) ≤ 64√n + 2`: with `ε = (d+1)/h`,
`64√n ≤ εn + 1024/ε` (AM–GM), so `A_d = 1024/ε + 2` works for all `n` (including `D(0) ≤ 1`).
`D(n) = o(n)` follows the same way. The original proof was reviewed:

* §I.1 is the same genericity argument as Lemma II.2.1 (see above).
* §I.2 "Uniform decomposition" relies on Hardt's semialgebraic triviality in families; the text
  sketches why the number of pieces is bounded in terms of `d` only. This is a standard but
  deep argument; we did not find an error. In "Local crossing", pieces on which `r` is constant
  contain at most one candidate (the values `r(v)` are distinct), so the five candidates
  necessarily lie in a product piece; the text leaves this implicit.
* The Selection lemma's Ramsey argument is correct; the bookkeeping (the triple occupies
  positions `j, j+1, j+2`; `M = max{2k+1, k-1+m_d}`) checks out.
* §I.4 uses the Jordan curve theorem for components of a nonsingular curve crossed once; the
  count `1 + ⌊(k-s)/2⌋ ≤ ⌈k/2⌉` is correct.
* §I.5: each step reduces the number of groups by at least `h = k - ⌈k/2⌉`, giving
  `(d+1)⌊n/h⌋ + R_d`, and the limit argument adds `2`.

Formalizing this route would require Hardt's theorem (absent from Mathlib); since the statement
follows from Part II, it was not attempted.

## 6. Errors and gaps found

* No false statement was found in either text.
* Lemma II.2.2 carries an unnecessary hypothesis (nonsingularity of `Z(Q)`); it holds for every
  continuous `Q` with the stated sign change.
* Lemma II.2.1 asks for more than the proof needs; its density proof is only sketched and
  depends on discriminant theory. Replaced by `exists_generic_near` for the weaker properties
  actually used.
* Lemma II.3.1: the phrase "inside a sufficiently small coordinate rectangle, the region where
  `r < t_v` is connected" is not proved in the text; it is not needed (a segment suffices).
  Bézout's theorem is used for a pair that may have common factors; the paper's own remark
  (cancel the gcd) is the correct repair and is what we formalized.
* Part I, "Local crossing": the exclusion of pieces with constant `r` is implicit.
* §II.6: only the exact check at `a = 27/200` matters for the theorem; it is correct.

## 7. How to build

```bash
lake exe cache get                         # prebuilt Mathlib (v4.36.0)
lake build                                 # no warnings
lake env lean scripts/PrintAxioms.lean
lake env lean scripts/CheckProject.lean
```

## 8. Note

The Lean code was written with machine assistance and checked by the Lean kernel.
