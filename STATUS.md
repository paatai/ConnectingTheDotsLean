# Status

**Complete and unconditional.** The main theorem of Part I (`D(n) = o(n)` and the explicit
bound `D(n) ≤ ((d+1)/h) n + A_d`) and Theorem II.1.1 of Part II (both bounds and the `lim sup`
statement) are formalized and proved. There is no `sorry`, `admit`, `native_decide` or custom
`axiom` anywhere in the project, and no theorem carries an extra hypothesis. Toolchain: Lean
`v4.36.0`, Mathlib `v4.36.0`. `lake build` succeeds with no warnings.

`lake env lean scripts/PrintAxioms.lean`:

```
'ConnectingTheDots.theorem_II_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.theorem_II_1_1_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.theorem_II_1_1_limsup'' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.partI_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.partI_D_isLittleO' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConnectingTheDots.DE_eq_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env lean scripts/CheckProject.lean`: all 453 constants in the `ConnectingTheDots`
namespace were checked; none is an axiom and none depends on `sorryAx`.

## Progress by section

| Part of the paper | Lean file | State |
|---|---|---|
| Definitions of `Z(P)`, "one component", `D(n)` | `Defs.lean`, `Basic.lean` | done |
| Independence of the model of `ℝ²` (`Fin 2 → ℝ` vs `EuclideanSpace ℝ (Fin 2)`) | `Euclidean.lean` | done (extra) |
| `D(n) ≤ n` (Part I introduction, Part II §4 terminal step) | `Basic.lean` | done |
| `dim 𝒱_d = binom(d+2,2)`, `k_d = d(d+3)/2` | `Dim.lean` | done |
| Polynomial calculus (formal vs Fréchet derivatives, vanishing on open sets) | `Poly.lean` | done |
| Theorem II.1.1 lower bound (§II.2, first paragraph) | `LowerBound.lean` | done |
| Lemma II.2.1 (generic interpolation) | `Generic.lean` | done, repaired form (see below) |
| Lemma II.2.2 (separation) | `Separation.lean` | done, stronger statement (see below) |
| Bézout's theorem as used in Lemma II.3.1 | `Bezout.lean` | done |
| Lemma II.3.1 (two witnesses) | `WitnessesGeom.lean`, `WitnessesCount.lean` | done, as stated |
| Proposition II.4.1 (one removal step) | `Removal.lean` | done, as stated |
| §II.4: choice of degree, (II.6), iteration, `64 √n` for generic sets | `UpperBound.lean` | done |
| Lemma II.5.1 (limit lemma) and §II.5 | `Limit.lean`, `UpperBound.lean` | done |
| Theorem II.1.1 upper bound `D(n) ≤ 64 √n + 2` | `UpperBound.lean`, `Main.lean` | done |
| §II.6: `lim sup D(n)/√n < 44.23` (with `a = 27/200`) | `Asymptotics.lean`, `Main.lean` | done |
| Part I Theorem (both statements) | `Main.lean` | done, derived from Part II |

## Remaining `sorry`

None.

## Hypotheses isolated as assumptions

None. In particular Bézout's theorem (in the needed real form) is proved in `Bezout.lean`,
Sard's theorem is Mathlib's `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`,
and the Jordan curve theorem is not needed (see the separation lemma).

## Gaps in the paper and repairs (summary)

No statement of the paper was found to be false. Details are in `FINAL_REPORT.md`.

1. **Lemma II.2.2.** The hypothesis "`Z(Q)` nonsingular" is unnecessary. The proof via the
   Jordan curve theorem for components of a smooth curve is replaced by a proof that works for
   any continuous `Q` whose sign changes along the path at its unique zero.
2. **Lemma II.2.1.** The discriminant argument (only sketched in the paper) is not formalized.
   Instead we prove density of configurations with the two properties actually used:
   independent interpolation conditions for subsets of size `≤ N_d`, and nonsingularity of each
   interpolating curve through `k_d` points *at those points*. Nonsingularity elsewhere on the
   curve, which the paper demands, is not needed once Lemma II.2.2 is strengthened.
3. **Lemma II.3.1.** Proved as stated. Minor repairs: the "coordinate rectangle" is replaced by
   a segment in the direction of `∇r(v)`; Bézout's bound is proved over `ℝ` by a dimension count
   (with the gcd reduction that the paper indicates).
4. **§II.6.** The paper's exact check `β(27/200) > 2a/c - (a/c)²` with `c = 44.23` is verified
   (`paper_exact_check`); the proof uses the slightly stronger `c = 44.229` and obtains
   `D(n)/√n ≤ 44.2295` for all large `n`. The paper's claims about the optimal `a` and
   `L(a) ≈ 44.2262` are not part of the theorem and were checked numerically only.

## Not formalized (not needed for the main theorems)

* The original proof of the Part I theorem (Hardt's semialgebraic triviality theorem, Ramsey's
  theorem, the Jordan curve theorem). The statement is obtained from Part II instead.
* The remark in §II.1 on the projective problem (`3d - 1 ≤ c'(d) ≤ (3/8) d² + O(d)` from
  Degtyarev–Kharlamov and the consequence `lim inf D(n)/√n ≥ √(8/3)`).
* The minimization over `a` in §II.6 (`L(a)` minimal at `a ≈ 0.135115`, value `≈ 44.226205`).
