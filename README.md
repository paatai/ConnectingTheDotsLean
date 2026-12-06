# Connecting the Dots — Lean 4 Formalization

Lean 4 / Mathlib formalization of the main theorems of

> *Connecting the Dots: A Folklore Problem in Real Algebraic Geometry*
> Curated by Paata Ivanisvili and Aleksandr Logunov (Vibe proofs, paatai.github.io).
> Sources: `paper/connecting_the_dots.tex` (canonical) and `paper/connecting_the_dots.pdf`.

**Status: complete and unconditional.** The main theorem of Part I and Theorem II.1.1 of Part II
are stated faithfully and proved with no extra hypotheses. There is no `sorry`, `admit`,
`native_decide` or custom `axiom` anywhere in the project, and `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`. See `STATUS.md` and `FINAL_REPORT.md`.

## The problem

`D(n)` is the least integer `D` such that every set of `n` points in `ℝ²` lies in a single
connected component (Euclidean topology) of the real affine zero set `Z(P)` of some nonzero
`P ∈ ℝ[x,y]` of total degree at most `D` (reducible `P` allowed).

In Lean (`ConnectingTheDots/Defs.lean`):

```lean
abbrev Plane := Fin 2 → ℝ                -- ℝ², product topology = Euclidean topology
abbrev Poly := MvPolynomial (Fin 2) ℝ    -- ℝ[x,y], x = X 0, y = X 1

def zeroSet (P : Poly) : Set Plane := {z | eval z P = 0}

def OnOneComponent (P : Poly) (S : Set Plane) : Prop :=
  ∃ x ∈ zeroSet P, S ⊆ connectedComponentIn (zeroSet P) x

def AdmissibleDegrees (n : ℕ) : Set ℕ :=
  {D | ∀ S : Finset Plane, S.card = n →
      ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ D ∧ OnOneComponent P S}

noncomputable def D (n : ℕ) : ℕ := sInf (AdmissibleDegrees n)
```

`AdmissibleDegrees n` is nonempty (`admissibleDegrees_nonempty`), so `D n` is a minimum.
`ConnectingTheDots/Euclidean.lean` proves `DE_eq_D`: the same quantity defined on Mathlib's
`EuclideanSpace ℝ (Fin 2)` (Euclidean norm) equals `D n`.

## Main theorems (`ConnectingTheDots/Main.lean`)

```lean
-- Theorem II.1.1 (bounds)
theorem theorem_II_1_1 (n : ℕ) (hn : 1 ≤ n) :
    (⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋ : ℝ) ≤ D n ∧ (D n : ℝ) ≤ 64 * Real.sqrt n + 2

-- Theorem II.1.1 (asymptotics): lim sup D(n)/√n < 44.23
theorem theorem_II_1_1_limsup :
    ∃ c : ℝ, c < 44.23 ∧ ∀ᶠ n : ℕ in atTop, (D n : ℝ) / Real.sqrt n ≤ c
theorem theorem_II_1_1_limsup' :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (D n : ℝ) / Real.sqrt n) ∧
      limsup (fun n : ℕ => (D n : ℝ) / Real.sqrt n) atTop < 44.23

-- Part I, Theorem: k = binom(d+2,2) - 1, h = ⌊k/2⌋
def partI_k (d : ℕ) : ℕ := (d + 2).choose 2 - 1
def partI_h (d : ℕ) : ℕ := partI_k d / 2
theorem partI_theorem (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : ℝ, ∀ n : ℕ, (D n : ℝ) ≤ ((d + 1 : ℝ) / partI_h d) * n + A
theorem partI_D_isLittleO : (fun n : ℕ => (D n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))
```

## What is formalized

| Paper | Lean | File |
|---|---|---|
| Part I, Theorem: `D(n) ≤ ((d+1)/h) n + A_d` | `partI_theorem` | `Main.lean` |
| Part I, Theorem: `D(n) = o(n)` | `partI_D_isLittleO` | `Main.lean` |
| Theorem II.1.1, lower bound `⌊(√(8n+1)-1)/2⌋ ≤ D(n)` | `theorem_II_1_1`, `floor_le_D` | `Main.lean`, `LowerBound.lean` |
| Theorem II.1.1, upper bound `D(n) ≤ 64√n + 2` | `theorem_II_1_1`, `D_le_sixtyfour_sqrt_add_two` | `Main.lean`, `UpperBound.lean` |
| Theorem II.1.1, `lim sup D(n)/√n < 44.23` | `theorem_II_1_1_limsup`, `theorem_II_1_1_limsup'` | `Main.lean`, `Asymptotics.lean` |
| Trivial bound `D(n) ≤ n` (lines through a common point) | `D_le_self`, `exists_poly_lines` | `Basic.lean` |
| `dim 𝒱_d = binom(d+2,2)` | `finrank_Vd` | `Dim.lean` |
| Lemma II.2.1 (generic interpolation), repaired form | `exists_generic_near` | `Generic.lean` |
| Lemma II.2.2 (separation), strengthened | `separation` | `Separation.lean` |
| Lemma II.3.1 (two witnesses), `b_d = 2(3d+1)²` | `card_not_hasWitnesses_le` | `WitnessesGeom.lean`, `WitnessesCount.lean` |
| Bézout's theorem in the form used in II.3.1 | `card_le_of_isRelPrime`, `card_nonsingular_le` | `Bezout.lean` |
| Proposition II.4.1 (one removal step) | `removal_step` | `Removal.lean` |
| §II.4 (choice of degree, telescoping, iteration) | `telescope_64`, `generic_bound` | `UpperBound.lean` |
| Lemma II.5.1 (limit lemma, `+2` degrees) | `limit_lemma` | `Limit.lean` |
| §II.5 (passage to arbitrary configurations) | `D_le_of_generic_bound` | `UpperBound.lean` |
| §II.6 (asymptotic coefficient), exact check at `a = 27/200` | `eventually_stage`, `generic_bound_refined`, `paper_exact_check` | `Asymptotics.lean` |

Part I is derived from the bound `D(n) ≤ 64√n + 2` of Part II. The original proof of Part I
(Hardt's semialgebraic triviality, Ramsey's theorem, the Jordan curve theorem) is reviewed in
`FINAL_REPORT.md` but not formalized; it is not needed for the statement.

## Deviations from the paper

The formalization is also a check of the AI-generated text. No statement of the paper was found
to be false. Two auxiliary lemmas were proved in a different form (details in `FINAL_REPORT.md`):

* **Lemma II.2.2 (separation).** The paper assumes `Z(Q)` nonsingular and uses the Jordan curve
  theorem, which is not in Mathlib. We prove a stronger statement for every continuous `Q`:
  if a path from `u` to `w` passes through a zero `v` of `Q` and `Q` changes sign there (and
  only there), then every connected set containing `u` and `w` meets the component of `v` in
  `Z(Q)`. The proof uses that components of compact Hausdorff spaces are quasi-components and
  lifts a circle-valued map on the simply connected plane.
* **Lemma II.2.1 (generic interpolation).** The paper's density proof (discriminants and the
  Fermat curve) is replaced by an elementary sequential perturbation. Thanks to the stronger
  separation lemma, only two properties are needed: subsets of at most `N_d` points impose
  independent conditions on `𝒱_d`, and each interpolating curve through `k_d` points is
  nonsingular *at those points*.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.36.0`)
and Mathlib (`v4.36.0`) are pinned in `lean-toolchain` and `lakefile.toml`.

```bash
lake exe cache get                         # download prebuilt Mathlib
lake build                                 # builds the library (no warnings)
lake env lean scripts/PrintAxioms.lean     # axioms of the main theorems
lake env lean scripts/CheckProject.lean    # no constant is an axiom or uses sorryAx
```

`scripts/check.sh <file>` runs `lake env lean` on a file and hides Lake's remote-URL notices.

## Note

The Lean code was written with machine assistance and checked by the Lean kernel.

## Privacy

Keep this repository **private**.
