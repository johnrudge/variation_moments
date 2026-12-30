# How many variables does a moment integral need? (in Lean)

This repository proves, in Lean 4 with Mathlib, the results of the paper *How many variables does a
moment integral need?* (LaTeX source and PDF in `paper/`).

The paper studies sequences of the form `M_m = Σ_ν ∫ f_ν(x)^m b_ν(x) dx`, with semialgebraic
observables `f_ν` and densities `b_ν` over the real algebraic numbers, and asks how many
integration variables such a sequence needs. Its first theorem identifies the jumps of the
generating function `G(t) = Σ M_m t^m` exactly:

> **Theorem A.** The differences of two branches of `G` on the positive ray, for presentations in
> at most `n` variables, are exactly `2πi` times the parameter integrals in `n − 1` variables.

```lean
theorem VariationMoments.variation_eq (n : ℕ) (Δ : ℝ → ℂ) : InV n Δ ↔ InTwoPiI n Δ
```

Together with the theorem that `1/π` is not a Kontsevich–Zagier period and a degree bound for
periods (both from the OpenAI library in `OAI/`; the form of the degree bound used here is derived
in `SemialgMoments/New/`), this gives exact counts, for example

```lean
theorem VariationMoments.mdim_pi_pow_reciprocal (j d : ℕ) (hd : 1 ≤ d) (a : ℚ) (ha : 0 < a) :
    mdim (fun m : ℕ => (Real.pi : ℂ) ^ j / ((m : ℂ) + (a : ℂ)) ^ d) = (d + j : ℕ)
```

and, in the monodromy part, a separation theorem between generating functions of moment
sequences and diagonals of rational functions:

```lean
theorem VariationMoments.separation_from_diagonals {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) :
    (momentField emb).LinearDisjoint (diagFieldClosure emb) ∧
      ∀ u ∈ momentField emb, IsAlgebraic (Kt emb) u → u ∈ (⊥ : IntermediateField (Kt emb) Ω)
```

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound` and contain no
`sorry`.

## Headline theorems

`Challenge.lean` states sixteen theorems, in the namespace `VariationMoments`:

| theorem | paper | content |
|---|---|---|
| `variation_eq` | Theorem A | variations in `n` variables are `2πi` times parameter integrals in `n − 1` variables |
| `variation_coefficients` | Theorem B | the coefficient of `t^β (log t)^j` of a variation lies in `π 𝒮_{n−1−j}` |
| `variation_finite_iff` | Theorem B | a finite expansion is a variation in `n` variables iff `n ≥ 1 + j + ℓ(c/π)` for all its terms |
| `mellin_principal_parts` | Theorem C | principal parts of the Mellin transform of a measure on `[0, c]` (atom at `0` allowed) with presented moments |
| `mdim_reciprocal` | Corollary 2.3 | `mdim(Σ A_{a,d}/(m+a)^d) = max(d + ℓ(A_{a,d}))` |
| `mdim_pi_pow_reciprocal` | (2.8) | `mdim(π^j/(m+a)^d) = d + j` |
| `level_pi_pow_zeta_three_pow` | Corollary 7.2 | `ℓ(π^j ζ(3)^k) = j + 3k`, in particular `ℓ(ζ(3)) = 3` |
| `mdim_pi_pow_zeta_three_pow_reciprocal` | (7.1) | `mdim(π^j ζ(3)^k/(m+a)^d) = d + j + 3k`, e.g. five variables for `ζ(3)/(m+1)²` |
| `mdim_binomial` | Corollary 2.4 | `π^r binom(2m,m)^k` and its Catalan analogue: no presentation if `r < k`, exactly `r` variables otherwise |
| `exists_continuation_set` | Proposition 8.3 | the hypotheses of Theorem D can always be met: `G` continues along every path avoiding a finite set of algebraic numbers |
| `branch_representation` | Theorem D | the span `W` of the differences is the unique maximal proper monodromy-invariant subspace of the span `V` of the branches |
| `rational_of_reducible` | Corollary 2.5 | a completely reducible monodromy representation, or an algebraic `G`, forces `G` to be rational |
| `branch_representation_gen` | Theorem 10.7 (Theorem D′) | the conclusion of Theorem D whenever `ℚ(M_0, M_1, …)` contains no nonzero element of `π𝒫` (`𝒫` the ring of periods) |
| `rational_of_reducible_gen` | Theorem 10.7 (Theorem D′) | the conclusion of Corollary 2.5 under the same hypothesis |
| `separation_from_diagonals` | Theorem E | moment generating functions are linearly disjoint from the algebraic closure of the field of diagonals |
| `transcendence_over_diagonals` | Corollary 2.6 | transcendence consequences of Theorem E |

All the other results of the paper are listed, with its numbering, in `SemialgMoments/Paper.lean`,
except Lemma 8.1, which is `SemialgMoments.ArithVar.VarN.LiftLit.statement` in
`SemialgMoments/Families/LiftDone.lean`;
Appendix B of the paper lists the places where a formal statement differs in form.

## Trust base

* `Challenge.lean` holds the statements and the definitions they need: semialgebraic sets,
  functions and pairs, presentations and `mdim`, the spaces `𝒮_q` and `ℐ_q`, levels, the ring of
  periods `𝒫 = ⋃ 𝒮_q`, branches and variations, analytic continuation of germs along paths, the
  spans `V` and `W`, diagonals and the fields of Theorem E. It imports only Mathlib, and its proofs are `sorry`, as Palomar requires.
* `Solution.lean` repeats the definitions and statements and proves them. Its section
  *Comparison* identifies the definitions with those of `SemialgMoments/`. `comparator.json` asks
  `lake comparator` to check that the statements are identical and that only the three standard
  axioms are used.
* Everything else is proof, which Lean's kernel and Palomar's independent kernels check. The
  arithmetic inputs (`1/π` is not a period, the level bound, the Hodge degree bound) are theorems,
  not hypotheses: proved in the vendored OpenAI library, or derived from it in `SemialgMoments/New/`
  (for example the level bound, `period_level_kz`).

## Structure

| path | content |
|---|---|
| `Challenge.lean`, `Solution.lean`, `comparator.json` | Comparator challenge and solution |
| `SemialgMoments/` | the proofs: written for this project, partly adapted from `Problem26/` and the OpenAI library (files say so in their headers); `OAIExt/OAI/` is vendored OpenAI code |
| `SemialgMoments/Paper.lean` | index of the results, with the numbering of the paper |
| `SemialgMoments/Families/` | Theorems A–D, the transport lemma, monodromy, Section 11 |
| `SemialgMoments/ThmE/` | Theorem E and its corollary |
| `SemialgMoments/New/` | levels, Hodge degrees, zeta values, exact counts |
| `SemialgMoments/OAIExt/` | parts of the OpenAI library restored on top of `OAI/` (see `VENDORED.md`) |
| `vendor/OAIVendor/` | further vendored OpenAI modules, renamed `OAIVendor.*` (see `VENDORED.md`) |
| `Problem26/`, `OAI/` | copied from `cube_moments` (see `VENDORED.md`) |
| `paper/` | the paper |

Not formalised (see Appendix B of the paper): the existence of the global transport by vector
fields of Section 8.3 (a transport in a weaker sense is constructed, and the transport lemmas are
proved for every transport by homeomorphisms), and the isomorphism between cubical and simplicial
singular homology (the formal statements use cubical singular homology).

## Building

```sh
lake exe cache get
lake build
```

The toolchain is `leanprover/lean4:v4.35.0-rc2` (see `lean-toolchain`). Mathlib is the only
dependency. Most of the time goes into `OAI/`, about 8 CPU-hours. To run Palomar's check locally, use
the PalomarTemplate script `scripts/verify-comparator.sh`, which needs `bwrap`.

## Related work

The paper builds on

> J. F. Rudge, *Polynomials with vanishing moments on the unit cube*, Hexagon preprint
> [hexagon:2612.02783](https://hexagonmath.org/2612.02783) (2026), formalised at
> <https://github.com/johnrudge/cube_moments>;
>
> J. F. Rudge, *Semialgebraic functions with vanishing moments and the number π*, Hexagon preprint
> [hexagon:2612.06468](https://hexagonmath.org/2612.06468) (2026), formalised at
> <https://github.com/johnrudge/mass_moments>.
