module

public import SemialgMoments.New.OvalQuartic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The trace arithmetic of the oval reduction (survey Claim 8.2, oval half)

`New/OvalQuartic.lean` finishes §2.4 of `notes/quadrature/three_levels_dec18.md`: the single
surviving quartic `(z+b)²((z+b)(z̄+e) - 2)` is not a witness.  This file formalises the
*algebraic core* of the reduction that produces that quartic — §2.1–§2.3 of the same note and
§4.2–§4.3 of `notes/quadrature/cubic_traces_dec18.md`.

Everything here is unconditional arithmetic except the trace identity (4), which is recorded in
the house skeleton style of `New/BranchLimit.lean`'s `branch_contradiction`: every analytic
input is an explicit hypothesis, the arithmetic that combines them is proved, the hypothesis set
is shown non-vacuous, and each hypothesis is guarded by a counterexample to dropping it.

## What is proved

### The pole-order table (`cubic_traces_dec18.md` §4.1, `three_levels_dec18.md` §2.3)

* `PoleTotals` — the ordered pole totals `(ℓ_0, ℓ_∞)` of a nonconstant affine form on the
  normalised boundary of `Ω_{2h}`: `(h-1, h+1)` for `z`, `(h+1, h-1)` for `w`, `(h+1, h+1)` for
  any other direction.
* `poleTotals_cases` — the nine-entry table: the cross term `m_0ℓ_∞ - m_∞ℓ_0` has absolute value
  at most `2h+2` *unless* `L, M` are the two opposite pure directions, where it is `±4h`.
* `crossNum_abs_le : |m_0ℓ_∞ - m_∞ℓ_0| ≤ 4h`, `denom_ge : 2(c+1)h ≤ cℓ + m_0 + m_∞`.

### The trace identity (4) (`three_levels_dec18.md` §2.1)

* `trace_identity` — from Green's formula, the full-trace residue count and the averaging
  identity `T_0 = qT`, the note's
  `-(kJ/2πi) ∫_Ω f^{k-1} dA = (ℓ_0 - qℓ) ρ_k` for every `k ≥ 1`.
* `traceCoef_ne_zero`, `rho_one_ne_zero` — "in particular `ℓ_0 ≠ qℓ` and `ρ_1 ≠ 0`".
* `trace_nonvacuous`, `guard_trace_green`, `guard_trace_full`, `guard_trace_avg` — non-vacuity
  and the three guards.

### The counts (`cubic_traces_dec18.md` §4.2, `three_levels_dec18.md` §2.2–§2.3)

* `cubic_count_eq_zero`, `cubic_exclusion` — **the cubic count**: for `f = L²M + kL` the integer
  `qℓ - ℓ_0 = (m_0ℓ_∞ - m_∞ℓ_0)/n` has `|numerator| ≤ 4h` and `n ≥ 6h`, hence vanishes,
  contradicting positive area.
* `defect_dominant_eq_zero`, `quartic_quadratic_dominant` — §2.3 case 1, no cancellation.
* `quartic_quadratic_cancel` — §2.3 case 1 with cancellation (`h = 3`, `ℓ_0 = 2`, `ℓ_∞ = 4`,
  `n_∞ = 16`, `4 ≤ n_0 ≤ 7`): `qℓ = 6n_0/(16+n_0)` is strictly between `1` and `2`, contrary
  to (5) with `r = 1`.
* `abs_defect_three_le_half` — §2.3 case 2: `|qℓ - ℓ_0| ≤ 1/2`, with equality only for the
  opposite pure directions (`abs_defect_three_eq_half_iff`).
* `quartic_double_simple` — §2.3 case 2 with `r = 1`: contradiction.
* `quartic_triple` — §2.3 case 3 with `r = 2`: equality is forced, so `L, M` are the opposite
  pure directions and `ℓ_0 - qℓ = ∓1/2`, the normalisation that gives equation (6).

### The branch test and the shifted square (`cubic_traces_dec18.md` §4.3,
`three_levels_dec18.md` §2.3)

* `branch_test_quartic`, `branch_test_exception` — the order comparisons `4(h-1) > h+1` and
  `j(h-1) > h+1`, whose only failure for `h ≥ 3`, `2 ≤ j ≤ 3` is `h = 3, j = 2`.
* `sub_translate_eq`, `isRatFn_sub_translate`, `translate_ne_zero` — **the translation
  argument**: composing the two reflections `s ↦ -s-2b` and `s ↦ -s-2ζb` of §2.3 gives
  `F(s) - F(s+τ)` rational with `τ = 2b(1-ζ) ≠ 0`.
* `eq_empty_of_finite_translation_invariant` — a finite set invariant under a nonzero
  translation is empty, with all three hypotheses guarded.

## What is not proved

The geometry that feeds the arithmetic: that the pole totals of an affine form really are the
three entries of `PoleTotals` (the genus-two normalisation and its ramification), the residue
computations defining `ρ_k`, the averaging `T_0 = qT` over the monodromy group, the local
analysis of §2.2 giving (5), and the leading-form theorem of `structure.tex`.  For the shifted
square, the two analytic inputs — that the branch locus of the algebraic germ `F` is finite,
invariant under `τ` because adding a rational function cannot change local branching, and
nonempty because `F` is not rational — are not formalised; only the algebra that produces `τ`
and the elementary fact that kills a translation-invariant finite set.

No hypothesis standing in for the whole reduction is introduced: such a hypothesis would be
equivalent to `δ_rat(O_d) ≥ 5` itself and could never be shown non-vacuous.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Oval

open Complex

/-! ## A. The pole-order table -/

/-- **The pole-order table of `cubic_traces_dec18.md` §4.1.**  On the normalised complex boundary
of `Ω_{2h}` all ends lie over `t = z/w ∈ {0, ∞}`, where the pole orders of `z` and `w` are
`e(h-1)/2` and `e(h+1)/2` in one order or the other (`e` the ramification index), the indices
summing to two over each end of the base.  Hence the ordered pole totals `(ℓ_0, ℓ_∞)` of a
nonconstant affine form are `(h-1, h+1)` for `z`, `(h+1, h-1)` for `w`, and `(h+1, h+1)` for
every other direction. -/
def PoleTotals (h : ℕ) (l : ℤ × ℤ) : Prop :=
  l = ((h : ℤ) - 1, (h : ℤ) + 1) ∨ l = ((h : ℤ) + 1, (h : ℤ) - 1) ∨
    l = ((h : ℤ) + 1, (h : ℤ) + 1)

/-- The cross term `m_0 ℓ_∞ - m_∞ ℓ_0` of `three_levels_dec18.md` §2.3 and
`cubic_traces_dec18.md` §4.2. -/
def crossNum (l m : ℤ × ℤ) : ℤ := m.1 * l.2 - m.2 * l.1

/-- The sheet count `n = n_0 + n_∞` when `n_i = c ℓ_i + m_i`: `c ℓ + m_0 + m_∞`. -/
def denom (c : ℕ) (l m : ℤ × ℤ) : ℤ := (c : ℤ) * (l.1 + l.2) + m.1 + m.2

/-- The **defect** `q ℓ - ℓ_0` of `three_levels_dec18.md` §2.1, for `n_i = c ℓ_i + m_i` and
`q = n_0/n`.  See `q_mul_sub_eq_defect`. -/
def defect (c : ℕ) (l m : ℤ × ℤ) : ℚ := (crossNum l m : ℚ) / (denom c l m : ℚ)

theorem crossNum_pair (a b c d : ℤ) : crossNum (a, b) (c, d) = c * b - d * a := rfl

theorem denom_pair (c : ℕ) (a b u v : ℤ) :
    denom c (a, b) (u, v) = (c : ℤ) * (a + b) + u + v := rfl

/-- **The nine entries of the table.**  Either `L` and `M` are the two opposite pure directions
`z, w` — the equality case of §2.3 — or the cross term has absolute value at most `2h + 2`. -/
theorem poleTotals_cases {h : ℕ} {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m) :
    (l = ((h : ℤ) - 1, (h : ℤ) + 1) ∧ m = ((h : ℤ) + 1, (h : ℤ) - 1)) ∨
    (l = ((h : ℤ) + 1, (h : ℤ) - 1) ∧ m = ((h : ℤ) - 1, (h : ℤ) + 1)) ∨
    |crossNum l m| ≤ 2 * (h : ℤ) + 2 := by
  set H : ℤ := (h : ℤ) with hH
  have hnn : (0 : ℤ) ≤ H := Int.natCast_nonneg h
  rcases hl with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H - 1) * (H + 1) - (H + 1) * (H - 1) = 0 from by ring, abs_zero]
    omega
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H + 1) * (H + 1) - (H + 1) * (H - 1) = 2 * H + 2 from by ring,
      abs_of_nonneg (by omega)]
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H + 1) * (H - 1) - (H - 1) * (H + 1) = 0 from by ring, abs_zero]
    omega
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H + 1) * (H - 1) - (H + 1) * (H + 1) = -(2 * H + 2) from by ring,
      abs_neg, abs_of_nonneg (by omega)]
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H - 1) * (H + 1) - (H + 1) * (H + 1) = -(2 * H + 2) from by ring,
      abs_neg, abs_of_nonneg (by omega)]
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H + 1) * (H + 1) - (H - 1) * (H + 1) = 2 * H + 2 from by ring,
      abs_of_nonneg (by omega)]
  · refine Or.inr (Or.inr ?_)
    rw [crossNum_pair, show (H + 1) * (H + 1) - (H + 1) * (H + 1) = 0 from by ring, abs_zero]
    omega

/-- The cross term of the two opposite pure directions is `4h` (`cubic_traces_dec18.md` §4.2:
"its numerator has absolute value at most `4h`"). -/
theorem crossNum_opposite (h : ℕ) :
    crossNum ((h : ℤ) - 1, (h : ℤ) + 1) ((h : ℤ) + 1, (h : ℤ) - 1) = 4 * (h : ℤ) := by
  rw [crossNum_pair]; ring

theorem crossNum_opposite' (h : ℕ) :
    crossNum ((h : ℤ) + 1, (h : ℤ) - 1) ((h : ℤ) - 1, (h : ℤ) + 1) = -(4 * (h : ℤ)) := by
  rw [crossNum_pair]; ring

/-- `|m_0 ℓ_∞ - m_∞ ℓ_0| ≤ 4h`. -/
theorem crossNum_abs_le {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m) : |crossNum l m| ≤ 4 * (h : ℤ) := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  rcases poleTotals_cases hl hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hle
  · rw [crossNum_opposite, abs_of_nonneg (by omega)]
  · rw [crossNum_opposite', abs_neg, abs_of_nonneg (by omega)]
  · omega

/-- The two possible values of `ℓ = ℓ_0 + ℓ_∞`. -/
theorem poleTotals_sum {h : ℕ} {l : ℤ × ℤ} (hl : PoleTotals h l) :
    l.1 + l.2 = 2 * (h : ℤ) ∨ l.1 + l.2 = 2 * (h : ℤ) + 2 := by
  rcases hl with rfl | rfl | rfl
  · exact Or.inl (by show ((h : ℤ) - 1) + ((h : ℤ) + 1) = 2 * (h : ℤ); ring)
  · exact Or.inl (by show ((h : ℤ) + 1) + ((h : ℤ) - 1) = 2 * (h : ℤ); ring)
  · exact Or.inr (by show ((h : ℤ) + 1) + ((h : ℤ) + 1) = 2 * (h : ℤ) + 2; ring)

/-- `n = cℓ + m_0 + m_∞ ≥ 2(c+1)h`: the note's `n ≥ 6h` for `c = 2` and `n ≥ 8h` for `c = 3`. -/
theorem denom_ge {h : ℕ} {l m : ℤ × ℤ} (hl : PoleTotals h l) (hm : PoleTotals h m) (c : ℕ) :
    2 * ((c : ℤ) + 1) * (h : ℤ) ≤ denom c l m := by
  have hc : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  have hnn : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg h
  have hls := poleTotals_sum hl
  have hms := poleTotals_sum hm
  rw [denom, show (c : ℤ) * (l.1 + l.2) + m.1 + m.2 = (c : ℤ) * (l.1 + l.2) + (m.1 + m.2) from
    by ring]
  rcases hls with hl1 | hl1 <;> rcases hms with hm1 | hm1 <;> rw [hl1, hm1] <;> nlinarith

theorem denom_pos {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ} (hl : PoleTotals h l)
    (hm : PoleTotals h m) (c : ℕ) : 0 < denom c l m := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hc : (0 : ℤ) ≤ (c : ℤ) := Int.natCast_nonneg c
  have := denom_ge hl hm c
  nlinarith

/-- **The defect is `q ℓ - ℓ_0`.**  With `n_i = c ℓ_i + m_i` and `q = n_0/n`,
`q ℓ - ℓ_0 = (m_0 ℓ_∞ - m_∞ ℓ_0)/n`, which is `defect c l m`. -/
theorem q_mul_sub_eq_defect (c : ℕ) (l m : ℤ × ℤ) (hn : ((denom c l m : ℤ) : ℚ) ≠ 0) :
    ((((c : ℤ) * l.1 + m.1 : ℤ) : ℚ) / ((denom c l m : ℤ) : ℚ)) * ((l.1 : ℚ) + (l.2 : ℚ))
        - (l.1 : ℚ) = defect c l m := by
  rw [defect]
  field_simp
  simp only [crossNum, denom]
  push_cast
  ring

/-! ## B. The trace identity (4) -/

/-- The coefficient `ℓ_0 - qℓ` of the trace identity (4). -/
def traceCoef (q : ℚ) (l0 linf : ℤ) : ℚ := (l0 : ℚ) - q * ((l0 : ℚ) + (linf : ℚ))

theorem traceCoef_eq_neg_defect (c : ℕ) (l m : ℤ × ℤ) (hn : ((denom c l m : ℤ) : ℚ) ≠ 0) :
    traceCoef ((((c : ℤ) * l.1 + m.1 : ℤ) : ℚ) / ((denom c l m : ℤ) : ℚ)) l.1 l.2
      = -defect c l m := by
  rw [traceCoef, ← q_mul_sub_eq_defect c l m hn]; ring

theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
  have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero

/-- Green's formula plus the residue count at `E_0`, `three_levels_dec18.md` §2.1. -/
def GreenHyp (J : ℂ) (l0 : ℤ) (rho mom tr0 : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    -((k : ℂ) * J / (2 * (Real.pi : ℂ) * I)) * mom k = -tr0 k + (l0 : ℂ) * rho k

/-- The full-trace coefficient `[s^{-k-1}]T = ℓ ρ_k`, §2.1. -/
def FullHyp (l0 linf : ℤ) (rho trFull : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → trFull k = ((l0 : ℂ) + (linf : ℂ)) * rho k

/-- The averaging identity `T_0 = q T` over the monodromy group, §2.1. -/
def AvgHyp (q : ℚ) (tr0 trFull : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → tr0 k = (q : ℂ) * trFull k

/-- The conclusion of the trace identity (4), as a predicate on the data. -/
def TraceConcl (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    -((k : ℂ) * J / (2 * (Real.pi : ℂ) * I)) * mom k
      = ((traceCoef q l0 linf : ℚ) : ℂ) * rho k

/-- **The trace identity (4) of `three_levels_dec18.md` §2.1.**

On the smooth projective normalisation of an irreducible boundary curve, with `L, M` independent
affine forms, `dL ∧ dM = J dx ∧ dy`, `f = A(L)M + V(L)`, `R = f|_B`, `η = dL/A(L)`, the note
derives (4) from three facts, each of which is a hypothesis here:

* `GreenHyp` — Green's formula together with the residue count at `E_0`:
  `-(kJ/2πi) ∫_Ω f^{k-1} dA = -[s^{-k-1}]T_0 + ℓ_0 ρ_k`;
* `FullHyp` — the full-trace coefficient `[s^{-k-1}]T = ℓ ρ_k`, because `(R^k - V(L)^k)η` is
  polynomial on the affine curve and the finite residues of `V(L)^k η` count the pullback
  degree;
* `AvgHyp` — the averaging identity `T_0 = qT` over the monodromy group, which needs rationality
  of `H` (through rationality of `T_0`) and transitivity on a connected curve.

The conclusion is the note's `-(kJ/2πi) ∫_Ω f^{k-1} dA = (ℓ_0 - qℓ) ρ_k` for all `k ≥ 1`.

This is the `branch_contradiction` pattern of `New/BranchLimit.lean`: the analytic inputs are
hypotheses, the arithmetic that combines them is proved.  See `trace_nonvacuous` for
non-vacuity and `guard_trace_green`, `guard_trace_full`, `guard_trace_avg` for the guards. -/
theorem trace_identity {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) : TraceConcl J l0 linf q rho mom := by
  intro k hk
  rw [green k hk, avg k hk, full k hk, traceCoef]
  push_cast
  ring

/-- **"In particular `ℓ_0 ≠ qℓ`"**: positive area (`mom 1 ≠ 0`) forces the coefficient of (4) to
be nonzero. -/
theorem traceCoef_ne_zero {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hmass : mom 1 ≠ 0) :
    traceCoef q l0 linf ≠ 0 := by
  have h := trace_identity green full avg 1 le_rfl
  intro h0
  rw [h0] at h
  simp only [Rat.cast_zero, zero_mul] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · rw [neg_eq_zero, div_eq_zero_iff] at h1
    rcases h1 with h2 | h2
    · simp only [Nat.cast_one, one_mul] at h2
      exact hJ h2
    · exact two_pi_I_ne_zero h2
  · exact hmass h1

/-- **"and `ρ_1 ≠ 0`"**. -/
theorem rho_one_ne_zero {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hmass : mom 1 ≠ 0) : rho 1 ≠ 0 := by
  have h := trace_identity green full avg 1 le_rfl
  intro h0
  rw [h0, mul_zero] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · rw [neg_eq_zero, div_eq_zero_iff] at h1
    rcases h1 with h2 | h2
    · simp only [Nat.cast_one, one_mul] at h2
      exact hJ h2
    · exact two_pi_I_ne_zero h2
  · exact hmass h1

/-! ### Non-vacuity and guards for the trace identity -/

/-- The moment sequence used in the models below: `mom k = -(2πi)/k`. -/
def modelMom : ℕ → ℂ := fun k => -(2 * (Real.pi : ℂ) * I) / (k : ℂ)

theorem modelMom_green {k : ℕ} (hk : 1 ≤ k) :
    -((k : ℂ) * 1 / (2 * (Real.pi : ℂ) * I)) * modelMom k = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi := two_pi_I_ne_zero
  rw [modelMom]
  field_simp

theorem modelMom_one_ne : modelMom 1 ≠ 0 := by
  rw [modelMom]
  simp only [Nat.cast_one, div_one, neg_ne_zero]
  exact two_pi_I_ne_zero

/-- **The hypotheses of `trace_identity` are non-vacuous**, and compatible with a nonzero mass
`mom 1 ≠ 0` and `J ≠ 0`: so the theorem is not an empty implication. -/
theorem trace_nonvacuous :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull : ℕ → ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ mom 1 ≠ 0 := by
  refine ⟨1, 1, 1, 0, fun _ => 1, modelMom, fun _ => 0, fun _ => 2, ?_, ?_, ?_, one_ne_zero,
    modelMom_one_ne⟩
  · intro k hk
    rw [modelMom_green hk]
    norm_num
  · intro k _; norm_num
  · intro k _; norm_num

/-- **`GreenHyp` is load-bearing.**  With `ρ ≡ 0` the other two hypotheses hold and the mass is
nonzero, but the conclusion (4) fails. -/
theorem guard_trace_green :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull : ℕ → ℂ),
      FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧ J ≠ 0 ∧ mom 1 ≠ 0 ∧
        ¬ TraceConcl J l0 linf q rho mom := by
  refine ⟨1, 1, 1, 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, ?_, ?_, one_ne_zero,
    one_ne_zero, ?_⟩
  · intro k _; norm_num
  · intro k _; norm_num
  · intro hcon
    have h := hcon 1 le_rfl
    simp only [Nat.cast_one, mul_one, mul_zero] at h
    rcases mul_eq_zero.1 (by linear_combination h : -(1 / (2 * (Real.pi : ℂ) * I)) * 1 = 0)
      with h1 | h1
    · rw [neg_eq_zero, div_eq_zero_iff] at h1
      rcases h1 with h2 | h2
      · exact one_ne_zero h2
      · exact two_pi_I_ne_zero h2
    · exact one_ne_zero h1

/-- **`FullHyp` is load-bearing.**  With `T_0 = T = 0` and `q = 1` the other two hypotheses hold,
the mass is nonzero, and the conclusion (4) fails. -/
theorem guard_trace_full :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull : ℕ → ℂ),
      GreenHyp J l0 rho mom tr0 ∧ AvgHyp q tr0 trFull ∧ J ≠ 0 ∧ mom 1 ≠ 0 ∧
        ¬ TraceConcl J l0 linf q rho mom := by
  refine ⟨1, 1, 1, 1, fun _ => 1, modelMom, fun _ => 0, fun _ => 0, ?_, ?_, one_ne_zero,
    modelMom_one_ne, ?_⟩
  · intro k hk
    rw [modelMom_green hk]
    norm_num
  · intro k _; norm_num
  · intro hcon
    have h := hcon 1 le_rfl
    rw [modelMom_green le_rfl, traceCoef] at h
    norm_num at h

/-- **`AvgHyp` is load-bearing.**  Drop the averaging identity `T_0 = qT` and `q` is
unconstrained: `q = 1/2` makes the coefficient `ℓ_0 - qℓ` of (4) vanish while the mass does
not. -/
theorem guard_trace_avg :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull : ℕ → ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ J ≠ 0 ∧ mom 1 ≠ 0 ∧
        ¬ TraceConcl J l0 linf q rho mom := by
  refine ⟨1, 1, 1, 1/2, fun _ => 1, modelMom, fun _ => 0, fun _ => 2, ?_, ?_, one_ne_zero,
    modelMom_one_ne, ?_⟩
  · intro k hk
    rw [modelMom_green hk]
    norm_num
  · intro k _; norm_num
  · intro hcon
    have h := hcon 1 le_rfl
    rw [modelMom_green le_rfl, traceCoef] at h
    norm_num at h

/-! ## C. The integrality condition (5) -/

/-- **The integrality condition (5)** of `three_levels_dec18.md` §2.2: `r (qℓ - ℓ_0) ∈ ℤ`, where
`r` is the order of vanishing of `V` at the multiple root of `A`.  The condition comes from
counting the sheets tending to `L = 0` in the partial trace: for `(a, r) = (2,1), (3,1), (3,2)`
the local exponent `1 + (a-1)/r` is an integer, so comparing `T_0 = qT` as `s → 0` counts
`r(qℓ - ℓ_0)` sheets among `rℓ`. -/
def Cond5 (r c : ℕ) (l m : ℤ × ℤ) : Prop := ∃ N : ℤ, (r : ℚ) * defect c l m = (N : ℚ)

/-- Faithfulness check for §2.2: the local exponent `1 + (a-1)/r` is an integer in each of the
three relevant cases `(a, r) = (2,1), (3,1), (3,2)`. -/
theorem exponent_integral :
    ∀ ar ∈ ({(2, 1), (3, 1), (3, 2)} : Finset (ℕ × ℕ)), (ar.1 - 1) % ar.2 = 0 := by
  decide

/-! ## D. The counts of §2.3 and `cubic_traces_dec18.md` §4.2 -/

/-- If the defect is an integer `N`, then `N · n = m_0ℓ_∞ - m_∞ℓ_0` in `ℤ`. -/
theorem int_of_defect_eq {c : ℕ} {l m : ℤ × ℤ} {N : ℤ} (hn : denom c l m ≠ 0)
    (hN : defect c l m = (N : ℚ)) : N * denom c l m = crossNum l m := by
  have hn' : ((denom c l m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [defect, div_eq_iff hn'] at hN
  exact_mod_cast hN.symm

/-- **The cubic count of `cubic_traces_dec18.md` §4.2.**  For `f = L²M + kL` the sheet counts are
`n_i = 2ℓ_i + m_i`, and rationality makes `(m_0ℓ_∞ - m_∞ℓ_0)/n` an integer.  Its numerator has
absolute value at most `4h` and `n ≥ 6h`, so the integer vanishes. -/
theorem cubic_count_eq_zero {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m) {N : ℤ} (hN : defect 2 l m = (N : ℚ)) :
    N = 0 := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hpos := denom_pos hh hl hm 2
  have hge := denom_ge hl hm 2
  have hcross := crossNum_abs_le hh hl hm
  have heq := int_of_defect_eq hpos.ne' hN
  by_contra hN0
  have h1 : 1 ≤ |N| := Int.one_le_abs hN0
  have h2 : denom 2 l m ≤ |N| * denom 2 l m := le_mul_of_one_le_left hpos.le h1
  have h3 : |N| * denom 2 l m = |crossNum l m| := by
    rw [← heq, abs_mul, abs_of_pos hpos]
  push_cast at hge
  omega

/-- **The cubic exclusion.**  Positive area makes the defect nonzero (`traceCoef_ne_zero`), while
the integer limit of `cubic_traces_dec18.md` §2, fact 2 makes it an integer; the count forces it
to vanish.  Contradiction. -/
theorem cubic_exclusion {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m)
    (hint : ∃ N : ℤ, defect 2 l m = (N : ℚ)) (harea : defect 2 l m ≠ 0) : False := by
  obtain ⟨N, hN⟩ := hint
  rw [cubic_count_eq_zero hh hl hm hN] at hN
  exact harea (by simpa using hN)

/-- **§2.3, case 1, no cancellation.**  When `V` dominates on every end, `n_i = 4ℓ_i`, so
`q = ℓ_0/ℓ` and the defect `qℓ - ℓ_0` vanishes — impossible by (4) and positive area. -/
theorem defect_dominant_eq_zero {l : ℤ × ℤ} (hpos : (0 : ℤ) < l.1 + l.2) :
    ((4 * l.1 : ℤ) : ℚ) / ((4 * l.1 + 4 * l.2 : ℤ) : ℚ) * ((l.1 : ℚ) + (l.2 : ℚ))
      - (l.1 : ℚ) = 0 := by
  have h4 : ((4 * l.1 + 4 * l.2 : ℤ) : ℚ) ≠ 0 := by
    have : (4 * l.1 + 4 * l.2 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  field_simp
  push_cast
  ring

/-- §2.3, case 1 (`A = L²`, `deg V = 4`), no cancellation: contradiction with the trace
identity.  `hq` is the hypothesis that `V` dominates on both ends. -/
theorem quartic_quadratic_dominant {J : ℂ} {l : ℤ × ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    (hpos : (0 : ℤ) < l.1 + l.2)
    (hq : q = ((4 * l.1 : ℤ) : ℚ) / ((4 * l.1 + 4 * l.2 : ℤ) : ℚ))
    (green : GreenHyp J l.1 rho mom tr0) (full : FullHyp l.1 l.2 rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hmass : mom 1 ≠ 0) : False := by
  refine traceCoef_ne_zero green full avg hJ hmass ?_
  rw [traceCoef, hq]
  have := defect_dominant_eq_zero hpos
  linarith

/-- **§2.3, case 1 with cancellation** (`h = 3`, `ℓ_0 = 2`, `ℓ_∞ = 4`, `n_∞ = 16`,
`4 ≤ n_0 ≤ 7`): `qℓ = 6n_0/(16+n_0)` lies strictly between `1` and `2`, so `qℓ - ℓ_0` is not an
integer, contrary to (5) with `r = 1`. -/
theorem quartic_quadratic_cancel {n0 : ℤ} (h4 : 4 ≤ n0) (h7 : n0 ≤ 7) :
    ¬ ∃ N : ℤ, (n0 : ℚ) / ((n0 : ℚ) + 16) * 6 - 2 = (N : ℚ) := by
  rintro ⟨N, hN⟩
  have hd : ((n0 : ℚ) + 16) ≠ 0 := by
    have h1 : (4 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast h4
    have : (0 : ℚ) < (n0 : ℚ) + 16 := by linarith
    exact this.ne'
  rw [div_mul_eq_mul_div, sub_eq_iff_eq_add, div_eq_iff hd] at hN
  have hZ : n0 * 6 = (N + 2) * (n0 + 16) := by exact_mod_cast hN
  interval_cases n0 <;> omega

/-- The denominator `n = 3ℓ + m_0 + m_∞` for the two opposite pure directions is `8h`. -/
theorem denom_three_opp (h : ℕ) :
    denom 3 ((h : ℤ) - 1, (h : ℤ) + 1) ((h : ℤ) + 1, (h : ℤ) - 1) = 8 * (h : ℤ) := by
  simp only [denom]; push_cast; ring

theorem denom_three_opp' (h : ℕ) :
    denom 3 ((h : ℤ) + 1, (h : ℤ) - 1) ((h : ℤ) - 1, (h : ℤ) + 1) = 8 * (h : ℤ) := by
  simp only [denom]; push_cast; ring

/-- `L = z`, `M = w`: the defect is exactly `1/2`, i.e. `ℓ_0 - qℓ = -1/2`. -/
theorem defect_three_opp {h : ℕ} (hh : 3 ≤ h) :
    defect 3 ((h : ℤ) - 1, (h : ℤ) + 1) ((h : ℤ) + 1, (h : ℤ) - 1) = 1 / 2 := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hne : ((8 * (h : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have : (8 * (h : ℤ)) ≠ 0 := by omega
    exact_mod_cast this
  rw [defect, crossNum_opposite, denom_three_opp, div_eq_iff hne]
  push_cast
  ring

/-- `L = w`, `M = z`: the defect is `-1/2`. -/
theorem defect_three_opp' {h : ℕ} (hh : 3 ≤ h) :
    defect 3 ((h : ℤ) + 1, (h : ℤ) - 1) ((h : ℤ) - 1, (h : ℤ) + 1) = -(1 / 2) := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hne : ((8 * (h : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have : (8 * (h : ℤ)) ≠ 0 := by omega
    exact_mod_cast this
  rw [defect, crossNum_opposite', denom_three_opp', div_eq_iff hne]
  push_cast
  ring

/-- **§2.3, case 2: `|qℓ - ℓ_0| ≤ 1/2`.**  With `n_i = 3ℓ_i + m_i` the defect is
`(m_0ℓ_∞ - m_∞ℓ_0)/(3ℓ + m_0 + m_∞)`, numerator at most `4h` in absolute value and denominator
at least `8h`. -/
theorem abs_defect_three_le_half {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m) : |defect 3 l m| ≤ 1 / 2 := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hpos := denom_pos hh hl hm 3
  have hge := denom_ge hl hm 3
  push_cast at hge
  have hZ : 2 * |crossNum l m| ≤ denom 3 l m := by
    rcases poleTotals_cases hl hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hle
    · rw [crossNum_opposite, abs_of_nonneg (by omega), denom_three_opp]
      omega
    · rw [crossNum_opposite', abs_neg, abs_of_nonneg (by omega), denom_three_opp']
      omega
    · omega
  have hposQ : (0 : ℚ) < ((denom 3 l m : ℤ) : ℚ) := by exact_mod_cast hpos
  have hZQ : 2 * ((|crossNum l m| : ℤ) : ℚ) ≤ ((denom 3 l m : ℤ) : ℚ) := by exact_mod_cast hZ
  rw [defect, abs_div, abs_of_pos hposQ, div_le_iff₀ hposQ, ← Int.cast_abs]
  linarith

/-- The equality case of §2.3: `|qℓ - ℓ_0| = 1/2` exactly for the opposite pure directions
`L = z, M = w` or `L = w, M = z`. -/
theorem abs_defect_three_eq_half_iff {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m) :
    |defect 3 l m| = 1 / 2 ↔
      ((l = ((h : ℤ) - 1, (h : ℤ) + 1) ∧ m = ((h : ℤ) + 1, (h : ℤ) - 1)) ∨
       (l = ((h : ℤ) + 1, (h : ℤ) - 1) ∧ m = ((h : ℤ) - 1, (h : ℤ) + 1))) := by
  have hH : (3 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hpos := denom_pos hh hl hm 3
  have hposQ : (0 : ℚ) < ((denom 3 l m : ℤ) : ℚ) := by exact_mod_cast hpos
  constructor
  · intro heq
    rcases poleTotals_cases hl hm with hc | hc | hle
    · exact Or.inl hc
    · exact Or.inr hc
    · exfalso
      have hge := denom_ge hl hm 3
      push_cast at hge
      have hZ : 2 * |crossNum l m| < denom 3 l m := by omega
      have hZQ : 2 * ((|crossNum l m| : ℤ) : ℚ) < ((denom 3 l m : ℤ) : ℚ) := by exact_mod_cast hZ
      rw [defect, abs_div, abs_of_pos hposQ, ← Int.cast_abs, div_eq_iff hposQ.ne'] at heq
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [defect_three_opp hh]; norm_num
    · rw [defect_three_opp' hh]; norm_num

/-- **§2.3, case 2 (a double root and a simple root of `A`), `r = 1`.**  Condition (5) says
`qℓ - ℓ_0` is an integer; it has absolute value at most `1/2`, hence vanishes, contradicting
`ℓ_0 ≠ qℓ`. -/
theorem quartic_double_simple {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m)
    (h5 : Cond5 1 3 l m) (hdef : defect 3 l m ≠ 0) : False := by
  obtain ⟨N, hN⟩ := h5
  simp only [Nat.cast_one, one_mul] at hN
  have hle := abs_defect_three_le_half hh hl hm
  rw [hN] at hle
  have hN0 : N = 0 := by
    by_contra h0
    have h1 : (1 : ℚ) ≤ |((N : ℤ) : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    linarith
  rw [hN0] at hN
  exact hdef (by simpa using hN)

/-- **§2.3, case 3 (a triple root of `A`), `r = 2`.**  Condition (5) makes `2(qℓ - ℓ_0)` an
integer; it is nonzero and of absolute value at most one, so equality holds in
`abs_defect_three_le_half`.  Hence `L, M` are the opposite pure directions and
`ℓ_0 - qℓ = ∓1/2` — the normalisation `L = z + b`, `M = w + e` of the note, which with (4) at
`k = 1` gives `c = -2` and the candidate (6). -/
theorem quartic_triple {h : ℕ} (hh : 3 ≤ h) {l m : ℤ × ℤ}
    (hl : PoleTotals h l) (hm : PoleTotals h m)
    (h5 : Cond5 2 3 l m) (hdef : defect 3 l m ≠ 0) :
    (l = ((h : ℤ) - 1, (h : ℤ) + 1) ∧ m = ((h : ℤ) + 1, (h : ℤ) - 1) ∧ defect 3 l m = 1 / 2) ∨
    (l = ((h : ℤ) + 1, (h : ℤ) - 1) ∧ m = ((h : ℤ) - 1, (h : ℤ) + 1) ∧
      defect 3 l m = -(1 / 2)) := by
  obtain ⟨N, hN⟩ := h5
  simp only [Nat.cast_ofNat] at hN
  have hle := abs_defect_three_le_half hh hl hm
  have habs : |defect 3 l m| = 1 / 2 := by
    have hNne : N ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero] at hN
      exact hdef (by linarith)
    have h1 : (1 : ℚ) ≤ |((N : ℤ) : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hNne
    rw [← hN, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)] at h1
    have h2 : |defect 3 l m| ≤ 1 / 2 := hle
    linarith
  rcases (abs_defect_three_eq_half_iff hh hl hm).1 habs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, defect_three_opp hh⟩
  · exact Or.inr ⟨rfl, rfl, defect_three_opp' hh⟩

/-- **§2.3, case 3, the final normalisation.**  With `L = z + b`, `M = w + e`, `A = L³` and
`V = cL²` the Jacobian is `J = -2i`, the defect is `1/2` (so `traceCoef = ℓ_0 - qℓ = -1/2` by
`quartic_triple` and `traceCoef_eq_neg_defect`), the mass is the area `π` of `Ω_{2h}`
— `integral_ovalH_one` of `New/OvalMoment.lean`, proved independently — and `ρ_1 = c` is the
residue of `V(u)/A(u) = c/u` at the triple root.  The trace identity (4) at `k = 1` then gives
`c = -2`: the constant in the candidate (6), hence in `lastQuartic` of
`New/OvalQuartic.lean`. -/
theorem lastQuartic_constant {h : ℕ} (hh : 1 ≤ h) {d : ℝ} (hd : |d| ≤ 1)
    {c : ℂ} {rho mom tr0 trFull : ℕ → ℂ} {l0 linf : ℤ} {q : ℚ}
    (hmom : mom 1 = ∫ _z in ovalH h d, (1 : ℂ)) (hrho : rho 1 = c)
    (hcoef : traceCoef q l0 linf = -(1 / 2))
    (green : GreenHyp (-2 * I) l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) : c = -2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h := trace_identity green full avg 1 le_rfl
  rw [hmom, integral_ovalH_one hh hd, hrho, hcoef] at h
  push_cast at h
  field_simp at h
  linear_combination h

/-! ### Cross-checks at `h = 3`

The general formulas are checked against direct computation with the sixfold oval's own pole
totals `(ℓ_0, ℓ_∞) = (2, 4)` for `z` and `(4, 2)` for `w`. -/

theorem poleTotals_three_z : PoleTotals 3 (2, 4) := Or.inl (by norm_num)

theorem poleTotals_three_w : PoleTotals 3 (4, 2) := Or.inr (Or.inl (by norm_num))

/-- Cross-check of `defect_three_opp` at `h = 3`: `(m_0ℓ_∞ - m_∞ℓ_0)/n = 12/24 = 1/2`. -/
theorem defect_three_check : defect 3 (2, 4) (4, 2) = 1 / 2 := by
  norm_num [defect, crossNum, denom]

/-- Cross-check of the cubic count at `h = 3`: the extremal value `4h/6h = 2/3` of
`cubic_traces_dec18.md` §4.2 is attained, and is not an integer — so `cubic_count_eq_zero` is
sharp as a bound and the exclusion really needs `|N| < 1` rather than `|N| ≤ 1`. -/
theorem defect_two_check : defect 2 (2, 4) (4, 2) = 2 / 3 := by
  norm_num [defect, crossNum, denom]

/-! ## E. The branch test, by comparison of pole orders -/

/-- `three_levels_dec18.md` §2.3: a quartic polynomial in a single linear form is excluded by the
branch test "since `4(h-1) > h+1`". -/
theorem branch_test_quartic {h : ℕ} (hh : 3 ≤ h) : h + 1 < 4 * (h - 1) := by omega

/-- `cubic_traces_dec18.md` §4.3: for `M + P(L)` of degree `j` the branch test applies whenever
`j(h-1) > h+1`; for `h ≥ 3` and `2 ≤ j ≤ 3` the only failure is `h = 3`, `j = 2`.  ("This leaves
only `h = 3, j = 2`.") -/
theorem branch_test_exception {h j : ℕ} (hh : 3 ≤ h) (hj : 2 ≤ j) (hj3 : j ≤ 3)
    (hfail : ¬ (h + 1 < j * (h - 1))) : h = 3 ∧ j = 2 := by
  rcases Nat.lt_or_ge j 3 with h2 | h3
  · have hj2 : j = 2 := by omega
    subst hj2
    exact ⟨by omega, rfl⟩
  · have hj3' : j = 3 := by omega
    subst hj3'
    omega

/-- `three_levels_dec18.md` §2.3, the dispatch of the case `A₂ ≠ 0`: for
`f = A₂(L)M² + B₁(L)M + C₀(L)` of degree four with `L³ ∣ f₄`, a *linear* `A₂` makes the
discriminant `D = B₁² - 4A₂C₀` have degree at least two — degree six when `deg B₁ = 3`, degree
five when `deg B₁ ≤ 2` and `deg C₀ = 4` — so the quadratic width calculation applies and `A₂`
must in fact be constant. -/
theorem discriminant_natDegree_six {A₂ B₁ C₀ : Polynomial ℂ} (hA : A₂.natDegree = 1)
    (hB : B₁.natDegree = 3) (hC : C₀.natDegree ≤ 4) :
    (B₁ ^ 2 - 4 * A₂ * C₀).natDegree = 6 := by
  have hB2 : (B₁ ^ 2).natDegree = 6 := by
    rw [Polynomial.natDegree_pow, hB]
  have h4 : (4 * A₂ * C₀).natDegree ≤ 5 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h4A : ((4 : Polynomial ℂ) * A₂).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp [hA]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hB2]

theorem discriminant_natDegree_five {A₂ B₁ C₀ : Polynomial ℂ} (hA : A₂.natDegree = 1)
    (hB : B₁.natDegree ≤ 2) (hC : C₀.natDegree = 4) (hA0 : A₂ ≠ 0) (hC0 : C₀ ≠ 0) :
    (B₁ ^ 2 - 4 * A₂ * C₀).natDegree = 5 := by
  have hB2 : (B₁ ^ 2).natDegree ≤ 4 := by
    rw [Polynomial.natDegree_pow]; omega
  have hfour : (4 : Polynomial ℂ) ≠ 0 := by norm_num
  have h4A : ((4 : Polynomial ℂ) * A₂).natDegree = 1 := by
    rw [Polynomial.natDegree_mul hfour hA0, hA]
    simp
  have h4 : ((4 : Polynomial ℂ) * A₂ * C₀).natDegree = 5 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hfour hA0) hC0, h4A, hC]
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by omega), h4]

/-! ## F. The shifted square: composing the two reflections -/

/-- A function of `s` is *rational* if some nonzero polynomial clears its denominator. -/
def IsRatFn (G : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧ ∀ s : ℂ, Polynomial.eval s q * G s = Polynomial.eval s p

theorem IsRatFn.add {G₁ G₂ : ℂ → ℂ} (h₁ : IsRatFn G₁) (h₂ : IsRatFn G₂) :
    IsRatFn (fun s => G₁ s + G₂ s) := by
  obtain ⟨p₁, q₁, hq₁, h₁'⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, h₂'⟩ := h₂
  refine ⟨q₂ * p₁ + q₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, fun s => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add]
  rw [show Polynomial.eval s q₁ * Polynomial.eval s q₂ * (G₁ s + G₂ s)
      = Polynomial.eval s q₂ * (Polynomial.eval s q₁ * G₁ s)
        + Polynomial.eval s q₁ * (Polynomial.eval s q₂ * G₂ s) from by ring,
    h₁' s, h₂' s]

/-- The reflection `s ↦ -s - t` as a polynomial. -/
def reflPoly (t : ℂ) : Polynomial ℂ := -Polynomial.X - Polynomial.C t

theorem reflPoly_eval (t s : ℂ) : Polynomial.eval s (reflPoly t) = -s - t := by
  simp [reflPoly]

theorem reflPoly_comp_self (t : ℂ) : (reflPoly t).comp (reflPoly t) = Polynomial.X := by
  simp only [reflPoly, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  ring

/-- Rationality is preserved by precomposition with a reflection `s ↦ -s - t`: the reflection is
an involution, so no polynomial can be killed by composing with it. -/
theorem IsRatFn.comp_refl {G : ℂ → ℂ} (h : IsRatFn G) (t : ℂ) :
    IsRatFn (fun s => G (-s - t)) := by
  obtain ⟨p, q, hq, h'⟩ := h
  refine ⟨p.comp (reflPoly t), q.comp (reflPoly t), ?_, fun s => ?_⟩
  · intro h0
    apply hq
    have hc := congrArg (fun r : Polynomial ℂ => r.comp (reflPoly t)) h0
    simpa [Polynomial.comp_assoc, reflPoly_comp_self] using hc
  · rw [Polynomial.eval_comp, Polynomial.eval_comp, reflPoly_eval]
    exact h' _

/-- **The composition of the two reflections of `three_levels_dec18.md` §2.3**, as an identity:
`F(s) - F(s + 2b(1-ζ))` telescopes through `s ↦ -s - 2b`. -/
theorem sub_translate_eq (F : ℂ → ℂ) (b ζ s : ℂ) :
    F s - F (s + 2 * b * (1 - ζ))
      = (F s - F (-s - 2 * b)) + (F (-s - 2 * b) - F (-(-s - 2 * b) - 2 * (ζ * b))) := by
  rw [show -(-s - 2 * b) - 2 * (ζ * b) = s + 2 * b * (1 - ζ) from by ring]
  ring

/-- `τ = 2b(1-ζ) ≠ 0` when `b ≠ 0` and `ζ ≠ 1`: the primitive cube root of unity supplied by the
rotation symmetry of the sixfold oval does the job. -/
theorem translate_ne_zero {b ζ : ℂ} (hb : b ≠ 0) (hζ : ζ ≠ 1) : 2 * b * (1 - ζ) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero hb) ?_
  intro h
  exact hζ (by linear_combination -h)

/-- **The translation argument of `three_levels_dec18.md` §2.3.**  If `F(s) - F(-s-2b)` and
`F(s) - F(-s-2ζb)` are both rational — which is what rationality of `H_{(g+b)²}` and its rotation
by `2π/3` give by partial fractions — then `F(s) - F(s+τ)` is rational for the nonzero
`τ = 2b(1-ζ)`. -/
theorem isRatFn_sub_translate {F : ℂ → ℂ} {b ζ : ℂ} (hb : b ≠ 0) (hζ : ζ ≠ 1)
    (h₁ : IsRatFn (fun s => F s - F (-s - 2 * b)))
    (h₂ : IsRatFn (fun s => F s - F (-s - 2 * (ζ * b)))) :
    IsRatFn (fun s => F s - F (s + 2 * b * (1 - ζ))) ∧ 2 * b * (1 - ζ) ≠ 0 := by
  refine ⟨?_, translate_ne_zero hb hζ⟩
  obtain ⟨p, q, hq, hpq⟩ := h₁.add (h₂.comp_refl (2 * b))
  refine ⟨p, q, hq, fun s => ?_⟩
  show Polynomial.eval s q * (F s - F (s + 2 * b * (1 - ζ))) = Polynomial.eval s p
  rw [sub_translate_eq F b ζ s]
  simpa using hpq s

/-- **A finite set invariant under a nonzero translation is empty.**  This is the last step of
§2.3: the finite branch locus of the algebraic germ `F` would be invariant under `τ`, hence
empty — whereas a nonrational algebraic germ has a branch point. -/
theorem eq_empty_of_finite_translation_invariant {S : Set ℂ} {τ : ℂ} (hτ : τ ≠ 0)
    (hfin : S.Finite) (hinv : ∀ x ∈ S, x + τ ∈ S) : S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hmem : ∀ n : ℕ, x + (n : ℂ) * τ ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hstep := hinv _ ih
      rw [show x + (n : ℂ) * τ + τ = x + ((n + 1 : ℕ) : ℂ) * τ from by push_cast; ring] at hstep
      exact hstep
  have hinj : Function.Injective (fun n : ℕ => x + (n : ℂ) * τ) := by
    intro a b hab
    simp only at hab
    have hmul : (a : ℂ) * τ = (b : ℂ) * τ := by linear_combination hab
    have ha : (a : ℂ) = (b : ℂ) := mul_right_cancel₀ hτ hmul
    exact_mod_cast ha
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-! ### Guards for the translation step -/

/-- **`hτ` is load-bearing**: at `τ = 0` every set is invariant. -/
theorem guard_translation_tau :
    ∃ (S : Set ℂ) (τ : ℂ), S.Finite ∧ (∀ x ∈ S, x + τ ∈ S) ∧ S ≠ ∅ := by
  refine ⟨{0}, 0, Set.finite_singleton 0, fun x hx => by simpa using hx, ?_⟩
  intro hc
  have hmem : (0 : ℂ) ∈ ({0} : Set ℂ) := rfl
  rw [hc] at hmem
  exact hmem

/-- **Finiteness is load-bearing**: the whole plane is translation invariant. -/
theorem guard_translation_finite :
    ∃ (S : Set ℂ) (τ : ℂ), τ ≠ 0 ∧ (∀ x ∈ S, x + τ ∈ S) ∧ S ≠ ∅ := by
  refine ⟨Set.univ, 1, one_ne_zero, fun x _ => Set.mem_univ _, ?_⟩
  intro hc
  have hmem : (0 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ _
  rw [hc] at hmem
  exact hmem

/-- **Invariance is load-bearing**: a one-point set is finite and nonempty. -/
theorem guard_translation_invariance :
    ∃ (S : Set ℂ) (τ : ℂ), τ ≠ 0 ∧ S.Finite ∧ S ≠ ∅ := by
  refine ⟨{0}, 1, one_ne_zero, Set.finite_singleton 0, ?_⟩
  intro hc
  have hmem : (0 : ℂ) ∈ ({0} : Set ℂ) := rfl
  rw [hc] at hmem
  exact hmem

end SemialgMoments.Oval

end
end
