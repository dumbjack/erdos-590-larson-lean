# Erdős Problem #590: Milner–Larson Partition Theorem for $\omega^\omega$

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of the finite-cardinal case of Erdős Problem #590 (originally proved by E. C. Milner, with a shorter proof by J. A. Larson, 1973):

$$\omega^\omega \to (\omega^\omega, m)^2 \qquad \text{for every } m \in \mathbb{N}.$$

That is, for every red/blue 2-coloring of the edges of the complete graph on an ordinal of order type $\omega^\omega$ (in any universe $u$), there exists either a red clique of order type $\omega^\omega$ or a blue clique of cardinality $m$.

## 2. Target Statement and Upstream Alignment

| Target Declaration | Upstream Source | Alignment Status |
|---|---|---|
| `Erdos590.erdos_590.variants.finite_cardinal` | [`FormalConjectures/ErdosProblems/590.lean`](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/590.lean) | **EXACT** |

Target signature in `Challenge.lean` and `Solution.lean`:

```lean
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    ∃ s, blue.IsClique s ∧ #s = c

theorem Erdos590.erdos_590.variants.finite_cardinal (m : ℕ) :
    OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) m
```

## 3. Mathematical Proof Architecture

The proof follows Jean A. Larson's 1973 paper *"A short proof of a partition theorem for the ordinal $\omega^\omega$"* (*Ann. Math. Logic* 6, 129–145), structured across six modular Lean files (~5,005 lines total):

1. **Nash-Williams Partition Theorem (`Erdos590Larson/NashWilliams.lean`, 629 LOC)**:
   Proves the thin-family 2-coloring theorem (`nash_williams_two`): for any thin family $\mathcal{F}$ of strictly increasing finite lists of natural numbers and any 2-coloring $c : \mathrm{List}\,\mathbb{N} \to \mathrm{Bool}$, there is an infinite set $M \subseteq \mathbb{N}$ on which $c$ is constant on all members of $\mathcal{F}$ with entries in $M$, via the standard Galvin–Prikry / Nash-Williams accept/reject transfinite-free combinatorial argument.
2. **Finite-Exponent Erdős–Milner Theorem (`Erdos590Larson/FiniteEM.lean`, 638 LOC)**:
   Proves $\omega^{1 + (n-1)(m-1)} \to (\omega^n, m)^2$ (`finite_erdos_milner`) for all $n, m \ge 1$ by induction on $m$, using indecomposability of $\omega^b$, the additive product decomposition $\omega^{a + b} \cong \omega^b \times_{\mathrm{lex}} \omega^a$, and a greedy transfinite independent-set construction (`independent_of_bounded_deg`).
3. **Interaction Schemes & Thinness (`Erdos590Larson/InteractionScheme.lean`, 826 LOC)**:
   Defines block-decomposed increasing sequences, `accLengths`, `interact`, `FormBody l`, `FormPair l`, and the merged `interScheme l xs ys`, proving injectivity of `interScheme` on `FormPair l` (`interScheme_injective`) and thinness of the resulting family (`thin_formFamily`).
4. **Larson's Lemmas 3.6 & 3.7 (`Erdos590Larson/LarsonLemmas.lean`, 1,351 LOC)**:
   - `larson_lemma_3_6`: Diagonalizes `nash_williams_two` over all forms $l \ge 1$ to obtain an infinite set $N \subseteq \mathbb{N}$ and a form-color map $j : \mathbb{N} \to \mathrm{Bool}$ such that every pair of form $l$ whose interaction scheme lies in $N \cap (\mathrm{nth}_N(l), \infty)$ has color $j(l)$.
   - `larson_lemma_3_7`: If some $l \ge 1$ has $j(l) = \mathrm{false}$ (blue), constructs $m$ sequences forming a pairwise form-$l$ blue clique using block-merged interleaving (`Merge`, `merge_exists`).
5. **Larson's Lemma 3.8 (`Erdos590Larson/LarsonLemma38.lean`, 692 LOC)**:
   For any strictly increasing sequence of parameters $r_n = 1 + n(m-1)$ and any infinite set $N$, defines `larsonElem N r ks` using telescoping block offsets (`stageStart`, `dVal38`, `stageBTotal`, `bStart38`), proving exact length preservation, strict increasingness, lexicographic strict monotonicity (`larsonElem_strictMono_lex`), and that cross-level pairs (`r₁ < r₂`) automatically realize a valid `FormPair l` with interaction scheme in $N \cap (\mathrm{nth}_N(l), \infty)$ (`larson_lemma_3_8`).
6. **Model of $\omega^\omega$, Assembly & Universe Lifting (`Solution.lean`, 834 LOC)**:
   - Models $\omega^\omega$ concretely as `WW` (strictly increasing finite lists of $\mathbb{N}$ ordered by length then lexicographically), proving `WellFoundedLT WW`, `typeLT (WWn n) = ω ^ n`, and `typeLT WW = ω ^ ω`.
   - Proves `milner_larson_zero` in `universe 0`: applies Lemma 3.6; if some $j(l) = \mathrm{false}$, Lemma 3.7 yields a blue $m$-clique; otherwise embeds each `WWn (1 + n*(m-1))` via `larsonElem`, applies `finite_erdos_milner` on each slice, and either finds a blue $m$-clique or unions the red $\omega^{n+1}$-cliques across all $n \in \mathbb{N}$ into a red $\omega^\omega$-clique (with cross-level edges forced red by Lemma 3.8 + Lemma 3.6).
   - Lifts `milner_larson_zero` from `Ordinal.{0}` to arbitrary `Ordinal.{u}` via `lift_omega0_opow_omega0` and `Ordinal.lift_type_eq` to prove `Erdos590.erdos_590.variants.finite_cardinal`.

## 4. Repository Structure

```text
.
├── Challenge.lean                      # Target statement (exact match with upstream, retains sorry)
├── Solution.lean                       # Complete proof of Erdos590.erdos_590.variants.finite_cardinal
├── Erdos590Larson/
│   ├── NashWilliams.lean               # Nash-Williams thin-family 2-coloring theorem
│   ├── FiniteEM.lean                   # Finite-exponent Erdős-Milner theorem ω^(1+(n-1)(m-1)) → (ω^n, m)²
│   ├── InteractionScheme.lean          # FormBody, FormPair, interScheme injectivity & thinness
│   ├── LarsonLemmas.lean               # Larson's Lemmas 3.6 and 3.7 + Merge interleaving
│   └── LarsonLemma38.lean              # Larson's Lemma 3.8 (cross-level embedding & form realization)
├── comparator.json                     # Palomar comparator configuration
├── formalization.yaml                  # Palomar v0.4 metadata
├── lakefile.toml                       # Lake package configuration
├── lean-toolchain                      # leanprover/lean4:v4.36.0
└── .github/workflows/palomar-preflight.yml
```

## 5. Build and Verification

Requirements: `elan` with Lean `v4.36.0` (see `lean-toolchain`).

```bash
lake build Challenge Solution
```

To check the axioms used by the main theorem:

```bash
lake env lean --stdin << 'EOF'
import Solution
#print axioms Erdos590.erdos_590.variants.finite_cardinal
EOF
```

Expected output:

```text
'Erdos590.erdos_590.variants.finite_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Verification Status and Axiom Audit

- **Build**: `lake build Challenge Solution` succeeds with **0 errors**, **0 code warnings**, and **0 `sorry`** across `Solution.lean` and all five `Erdos590Larson/*` modules (`Challenge.lean` intentionally retains `sorry` for Palomar comparator verification).
- **Axioms**: Strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Upstream Alignment**: Exact signature and definition match verified against `google-deepmind/formal-conjectures` commit `76f286544b817c59272a68fb4486470e08c4ffa2`.
- **Review Status**: Mechanically checked (`agent-reviewed`). No independent human review of the mathematical proof is claimed.

## 7. Dependencies and Toolchain

- **Lean**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 8. Scope and Limitations

- This formalization proves `Erdos590.erdos_590.variants.finite_cardinal`, establishing $\omega^\omega \to (\omega^\omega, m)^2$ for all finite $m \in \mathbb{N}$ (the Milner–Larson theorem).
- It does not formalize the full Erdős–Milner theorem for general countable ordinals $\omega^\alpha$ or infinite second parameters.

## 9. References

1. Jean A. Larson, *"A short proof of a partition theorem for the ordinal $\omega^\omega$"*, **Annals of Mathematical Logic**, Vol. 6, Issue 2 (1973), pp. 129–145. DOI: `10.1016/0003-4843(73)90006-5`.
2. Mirna Džamonja, Angeliki Koutsoukou-Argyraki, and Lawrence C. Paulson, *"Formalising Ordinal Partition Relations Using Isabelle/HOL"*, **Experimental Mathematics** (2021), arXiv:2011.13218.
3. Google DeepMind, `formal-conjectures`, [`FormalConjectures/ErdosProblems/590.lean`](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/590.lean).

## 10. Authorship, Attribution, and AI Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

Licensed under the Apache License, Version 2.0. See `LICENSE` (if present) or `formalization.yaml`.
