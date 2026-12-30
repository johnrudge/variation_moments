module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Taylor
public import SemialgMoments.New.BranchLimit
public import SemialgMoments.Monodromy.Continuation

/-!
# The `±2πi` jump across a boundary arc

This is step (b) of the second half of Proposition `branch` of `notes/shape/structure.tex`:

> Across a regular image arc continuation differs from the fixed contour integral on the new side
> by `±2πi` times the local branch `u(a)` for each crossing, by deforming a short subarc and
> taking the residue.

What is proved here is that statement for the *model* arc: a straight segment of the real axis
carrying a polynomial density.  The proposition reduces the general case to this one by
"subdivide so that `g` is an embedding on each open arc, with `u` an algebraic function of `g`";
the reduction itself is not formalised, and the density is taken polynomial rather than algebraic
(see "Scope" below).

## The statement

For `p : ℂ[X]` and `x₀ < x₁` real, write

```
segCauchy p x₀ x₁ a = ∫ t in x₀..x₁, p(t) / (a - t)
```

for the Cauchy transform of the density `p` carried by the segment.  Then

* `segCauchy_eq` — **the explicit form**.  Off the real axis,
  `segCauchy p x₀ x₁ a = segPoly p x₀ x₁ a + p(a) · (log (a - x₀) - log (a - x₁))`,
  where `segPoly` is an explicit *polynomial* in `a` (the integral of the divided difference,
  expanded by Taylor's formula at `a`).  So all the multivaluedness sits in the two logarithms:
  this is the reason the continuation exists at all, which is step (a) for this arc.
* `segCont` — the continuation from the upper side, `segPoly + p · segLog` with
  `segLog x₀ x₁ a = log (a - x₀) - log (x₁ - a) - πi`.  `differentiableOn_segCont` shows it is
  holomorphic on `segDom`, an open set containing the whole open segment `(x₀, x₁)` — the two
  closed outer rays `(-∞, x₀]` and `[x₁, ∞)` are the only obstruction.
* `segCont_eq_of_im_pos` — on the upper side `segCont = segCauchy`;
* `segCont_eq_of_im_neg` — **the jump**: on the lower side `segCont = segCauchy - 2πi·p(a)`.
* `segCauchy_jump` — the three statements packaged as the proposition's sentence.
* `continuation_eq_sub_jump` — the same as a statement about analytic continuation in the
  repository's sense (`Monodromy.IsContinuation`): *every* continuation of the fixed contour
  integral along a path that starts above the arc and ends below it arrives at
  `segCauchy - 2πi·p`.  This is step (a) and step (b) together for the model arc.
* `arcCauchy`, `arcCont`, `arcCont_eq_of_pos`, `arcCont_eq_of_neg` — the same for a straight arc
  from `α` to `β` anywhere in the plane, by the affine substitution `a ↦ (a - α)/(β - α)`.  The
  two sides of the arc are the two half-planes bounded by the line through `α` and `β`.
* `tendsto_sub_mul_segCauchy` — the model arc satisfies the hypotheses of step (c)
  (`SemialgMoments/New/BranchLimit.lean`): the fibre of the parametrisation over any point is a
  single real number, hence null, and the *vertical* ray at a point of the arc is angularly
  separated from it with constant `1`.  So `(a - b)·H(a) → 0` down that ray.
* `bddAbove_jump` — the acquired term `2πi·p(a)` is bounded near any finite point, which is the
  proposition's "all the acquired `u(a)` terms stay bounded at every such `b`".

So continuing the fixed contour integral across the arc changes it by exactly `2πi` times the
local density, with the sign fixed by the direction of crossing.

## Scope

The arc here is a straight segment and the density a polynomial.  Proposition `branch` needs a
real-analytic semialgebraic arc with an algebraic density; the three things that are genuinely
used downstream — that a continuation exists, that it differs from the original by `2πi` times a
*local branch of the density*, and that this acquired term stays bounded near a finite point — are
all visible here, but the reduction of the general arc to this model is not formalised.  The
limit that the acquired terms feed into is `SemialgMoments/New/BranchLimit.lean`.
-/

open MeasureTheory Set Filter Topology intervalIntegral Polynomial

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments.Branch

/-! ### Taylor's formula as a divided difference -/

theorem eval_taylor (p : ℂ[X]) (a z : ℂ) : (taylor a p).eval z = p.eval (z + a) := by
  rw [taylor_apply, eval_comp]
  simp

/-- The divided difference of a polynomial, written out by Taylor's formula at `a`. -/
def ddSum (p : ℂ[X]) (a s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p.natDegree, (hasseDeriv (k + 1) p).eval a * (s - a) ^ k

theorem eval_sub_eval (p : ℂ[X]) (a s : ℂ) :
    p.eval s - p.eval a = (s - a) * ddSum p a s := by
  have hcoeff : ∀ j : ℕ, (taylor a p).coeff j = (hasseDeriv j p).eval a := fun j => taylor_coeff a p j
  have hdeg : (taylor a p).natDegree = p.natDegree := natDegree_taylor p a
  have key : ∀ z : ℂ, p.eval (z + a)
      = ∑ j ∈ Finset.range (p.natDegree + 1), (hasseDeriv j p).eval a * z ^ j := by
    intro z
    rw [← eval_taylor p a z, Polynomial.eval_eq_sum_range, hdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [hcoeff]
  have hs := key (s - a)
  have ha := key (0 : ℂ)
  rw [sub_add_cancel] at hs
  rw [zero_add] at ha
  rw [hs, ha, Finset.sum_range_succ' (fun j => (hasseDeriv j p).eval a * (s - a) ^ j),
    Finset.sum_range_succ' (fun j => (hasseDeriv j p).eval a * (0 : ℂ) ^ j)]
  have hzero : ∑ j ∈ Finset.range p.natDegree,
      (hasseDeriv (j + 1) p).eval a * (0 : ℂ) ^ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp
  rw [hzero, ddSum, Finset.mul_sum]
  simp only [pow_zero, mul_one, zero_add, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The two integrals -/

/-- `∫ (t - a)^k dt` over the segment. -/
theorem integral_sub_pow (a : ℂ) (k : ℕ) (x₀ x₁ : ℝ) :
    ∫ t in x₀..x₁, ((t : ℂ) - a) ^ k
      = (((x₁ : ℂ) - a) ^ (k + 1) - ((x₀ : ℂ) - a) ^ (k + 1)) / ((k : ℂ) + 1) := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ) k
  have hd : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => ((u : ℂ) - a) ^ (k + 1) / ((k : ℂ) + 1)) (((t : ℂ) - a) ^ k) t := by
    intro t
    have h0 : HasDerivAt (fun u : ℝ => ((u : ℂ) - a)) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).sub_const a
    have h1 := (h0.pow (k + 1)).div_const ((k : ℂ) + 1)
    refine h1.congr_deriv ?_
    push_cast
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) - a) ^ k) (Set.uIcc x₀ x₁) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hcont.intervalIntegrable]
  rw [sub_div]

/-- `∫ (a - t)⁻¹ dt` over the segment, for `a` off the real axis. -/
theorem integral_inv_sub {a : ℂ} (ha : a.im ≠ 0) (x₀ x₁ : ℝ) :
    ∫ t in x₀..x₁, (a - (t : ℂ))⁻¹
      = Complex.log (a - (x₀ : ℂ)) - Complex.log (a - (x₁ : ℂ)) := by
  have hslit : ∀ t : ℝ, (a - (t : ℂ)) ∈ Complex.slitPlane := by
    intro t
    refine Or.inr ?_
    simpa using ha
  have hne : ∀ t : ℝ, (a - (t : ℂ)) ≠ 0 := fun t => Complex.slitPlane_ne_zero (hslit t)
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => -Complex.log (a - (u : ℂ))) ((a - (t : ℂ))⁻¹) t := by
    intro t
    have h0 : HasDerivAt (fun u : ℝ => (a - (u : ℂ))) (-1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_sub a
    have h1 := (h0.clog_real (hslit t)).neg
    refine h1.congr_deriv ?_
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => (a - (t : ℂ))⁻¹) (Set.uIcc x₀ x₁) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => hne t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hcont.intervalIntegrable]
  ring

/-! ### The Cauchy transform of a segment -/

/-- The Cauchy transform of the density `p` carried by the segment `[x₀, x₁]` of the real axis:
`H(a) = ∫ p(t) dt/(a - t)`.  This is the "fixed contour integral" of Proposition `branch` on a
single arc, after `g` has been used as the parameter. -/
def segCauchy (p : ℂ[X]) (x₀ x₁ : ℝ) (a : ℂ) : ℂ :=
  ∫ t in x₀..x₁, p.eval (t : ℂ) / (a - (t : ℂ))

/-- The entire part: the integral of the divided difference, expanded by Taylor's formula.  It is
a polynomial in `a`, so it carries no monodromy. -/
def segPoly (p : ℂ[X]) (x₀ x₁ : ℝ) (a : ℂ) : ℂ :=
  -∑ k ∈ Finset.range p.natDegree, (hasseDeriv (k + 1) p).eval a *
    ((((x₁ : ℂ) - a) ^ (k + 1) - ((x₀ : ℂ) - a) ^ (k + 1)) / ((k : ℂ) + 1))

theorem differentiable_segPoly (p : ℂ[X]) (x₀ x₁ : ℝ) :
    Differentiable ℂ (segPoly p x₀ x₁) := by
  unfold segPoly
  refine Differentiable.neg (Differentiable.fun_sum fun k _ => ?_)
  exact (Polynomial.differentiable _).mul (by fun_prop)

/-- **The explicit form of the Cauchy transform of a segment.**  Off the real axis it is a
polynomial plus the density times a difference of two logarithms.  Everything multivalued is in
those logarithms; in particular the transform continues analytically along any path avoiding the
two endpoints, which is step (a) of Proposition `branch` for this arc. -/
theorem segCauchy_eq (p : ℂ[X]) (x₀ x₁ : ℝ) {a : ℂ} (ha : a.im ≠ 0) :
    segCauchy p x₀ x₁ a
      = segPoly p x₀ x₁ a
        + p.eval a * (Complex.log (a - (x₀ : ℂ)) - Complex.log (a - (x₁ : ℂ))) := by
  have hne : ∀ t : ℝ, (a - (t : ℂ)) ≠ 0 := by
    intro t h
    apply ha
    have : a = (t : ℂ) := by linear_combination h
    rw [this]
    simp
  have hpt : ∀ t : ℝ, p.eval (t : ℂ) / (a - (t : ℂ))
      = -ddSum p a (t : ℂ) + p.eval a * (a - (t : ℂ))⁻¹ := by
    intro t
    have h1 := eval_sub_eval p a (t : ℂ)
    have h2 : p.eval (t : ℂ) = p.eval a + ((t : ℂ) - a) * ddSum p a (t : ℂ) := by
      linear_combination h1
    rw [h2, div_eq_mul_inv, add_mul]
    have h4 : ((t : ℂ) - a) * (a - (t : ℂ))⁻¹ = -1 := by
      rw [show ((t : ℂ) - a) = -(a - (t : ℂ)) by ring, neg_mul, mul_inv_cancel₀ (hne t)]
    have h3 : ((t : ℂ) - a) * ddSum p a (t : ℂ) * (a - (t : ℂ))⁻¹ = -ddSum p a (t : ℂ) := by
      calc ((t : ℂ) - a) * ddSum p a (t : ℂ) * (a - (t : ℂ))⁻¹
          = (((t : ℂ) - a) * (a - (t : ℂ))⁻¹) * ddSum p a (t : ℂ) := by ring
        _ = -ddSum p a (t : ℂ) := by rw [h4]; ring
    rw [h3]
    ring
  have hcS : ContinuousOn (fun t : ℝ => -ddSum p a (t : ℂ)) (Set.uIcc x₀ x₁) := by
    unfold ddSum; fun_prop
  have hcI : ContinuousOn (fun t : ℝ => p.eval a * (a - (t : ℂ))⁻¹) (Set.uIcc x₀ x₁) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ => hne t)
  have hii : ∀ k ∈ Finset.range p.natDegree,
      IntervalIntegrable (fun t : ℝ => (hasseDeriv (k + 1) p).eval a * ((t : ℂ) - a) ^ k)
        volume x₀ x₁ :=
    fun k _ => ContinuousOn.intervalIntegrable (by fun_prop)
  rw [segCauchy, intervalIntegral.integral_congr (g := fun t : ℝ =>
      -ddSum p a (t : ℂ) + p.eval a * (a - (t : ℂ))⁻¹) (fun t _ => hpt t),
    intervalIntegral.integral_add hcS.intervalIntegrable hcI.intervalIntegrable,
    intervalIntegral.integral_const_mul, integral_inv_sub ha]
  congr 1
  rw [intervalIntegral.integral_neg, segPoly, neg_inj]
  simp only [ddSum]
  rw [intervalIntegral.integral_finsetSum hii]
  exact Finset.sum_congr rfl fun k _ => by
    rw [intervalIntegral.integral_const_mul, integral_sub_pow]

/-! ### The branch that continues across the segment -/

/-- The single-valued logarithm on the complement of the two *outer* rays. -/
def segLog (x₀ x₁ : ℝ) (a : ℂ) : ℂ :=
  Complex.log (a - (x₀ : ℂ)) - Complex.log ((x₁ : ℂ) - a) - Real.pi * Complex.I

/-- The domain of `segCont`: the complement of the two closed rays `(-∞, x₀]` and `[x₁, ∞)`.  It
contains the whole open segment `(x₀, x₁)`, which is where the crossing happens. -/
def segDom (x₀ x₁ : ℝ) : Set ℂ :=
  {a : ℂ | (a - (x₀ : ℂ)) ∈ Complex.slitPlane ∧ ((x₁ : ℂ) - a) ∈ Complex.slitPlane}

theorem isOpen_segDom (x₀ x₁ : ℝ) : IsOpen (segDom x₀ x₁) := by
  have h1 : IsOpen ((fun a : ℂ => a - (x₀ : ℂ)) ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have h2 : IsOpen ((fun a : ℂ => ((x₁ : ℂ) - a)) ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  exact h1.inter h2

/-- Off the real axis we are in the domain. -/
theorem mem_segDom_of_im_ne (x₀ x₁ : ℝ) {a : ℂ} (ha : a.im ≠ 0) : a ∈ segDom x₀ x₁ := by
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · simpa using ha
  · simpa using ha

/-- The open segment lies in the domain: this is the arc being crossed. -/
theorem mem_segDom_of_mem_Ioo {x₀ x₁ t : ℝ} (ht : t ∈ Ioo x₀ x₁) : (t : ℂ) ∈ segDom x₀ x₁ := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [ht.1]
  · simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [ht.2]

/-- **The continuation across the arc**, from the upper side. -/
def segCont (p : ℂ[X]) (x₀ x₁ : ℝ) (a : ℂ) : ℂ :=
  segPoly p x₀ x₁ a + p.eval a * segLog x₀ x₁ a

theorem differentiableOn_segCont (p : ℂ[X]) (x₀ x₁ : ℝ) :
    DifferentiableOn ℂ (segCont p x₀ x₁) (segDom x₀ x₁) := by
  refine (differentiable_segPoly p x₀ x₁).differentiableOn.add
    ((Polynomial.differentiable p).differentiableOn.mul ?_)
  unfold segLog
  refine DifferentiableOn.sub (DifferentiableOn.sub ?_ ?_) (differentiableOn_const _)
  · exact DifferentiableOn.clog (by fun_prop) fun a ha => ha.1
  · exact DifferentiableOn.clog (by fun_prop) fun a ha => ha.2

/-! ### The jump -/

theorem log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  rw [Complex.log, Complex.log, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw, norm_neg]
  push_cast
  ring

theorem log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  rw [Complex.log, Complex.log, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw, norm_neg]
  push_cast
  ring

/-- On the upper side the continuation *is* the fixed contour integral. -/
theorem segCont_eq_of_im_pos (p : ℂ[X]) (x₀ x₁ : ℝ) {a : ℂ} (ha : 0 < a.im) :
    segCont p x₀ x₁ a = segCauchy p x₀ x₁ a := by
  rw [segCauchy_eq p x₀ x₁ ha.ne', segCont, segLog]
  have hw : ((x₁ : ℂ) - a).im < 0 := by simpa using ha
  have hneg : a - (x₁ : ℂ) = -((x₁ : ℂ) - a) := by ring
  rw [hneg, log_neg_of_im_neg hw]
  ring

/-- **The jump.**  On the lower side the continuation from above differs from the fixed contour
integral by exactly `2πi` times the density at the point. -/
theorem segCont_eq_of_im_neg (p : ℂ[X]) (x₀ x₁ : ℝ) {a : ℂ} (ha : a.im < 0) :
    segCont p x₀ x₁ a = segCauchy p x₀ x₁ a - 2 * Real.pi * Complex.I * p.eval a := by
  rw [segCauchy_eq p x₀ x₁ ha.ne, segCont, segLog]
  have hw : 0 < ((x₁ : ℂ) - a).im := by simpa using ha
  have hneg : a - (x₁ : ℂ) = -((x₁ : ℂ) - a) := by ring
  rw [hneg, log_neg_of_im_pos hw]
  ring

/-- **Proposition `branch`, step (b), for a straight arc with polynomial density.**

There is a function `segCont`, holomorphic on an open set containing the whole open segment, which
agrees with the Cauchy transform on the upper side and differs from it by exactly
`2πi·p(a)` on the lower side.  Crossing the arc in the other direction gives the opposite sign
(`segCont'`). -/
theorem segCauchy_jump (p : ℂ[X]) (x₀ x₁ : ℝ) :
    DifferentiableOn ℂ (segCont p x₀ x₁) (segDom x₀ x₁) ∧
      (∀ t ∈ Ioo x₀ x₁, (t : ℂ) ∈ segDom x₀ x₁) ∧
      (∀ a : ℂ, 0 < a.im → segCont p x₀ x₁ a = segCauchy p x₀ x₁ a) ∧
      (∀ a : ℂ, a.im < 0 →
        segCont p x₀ x₁ a - segCauchy p x₀ x₁ a = -(2 * Real.pi * Complex.I) * p.eval a) :=
  ⟨differentiableOn_segCont p x₀ x₁, fun _ ht => mem_segDom_of_mem_Ioo ht,
    fun _ ha => segCont_eq_of_im_pos p x₀ x₁ ha,
    fun _ ha => by rw [segCont_eq_of_im_neg p x₀ x₁ ha]; ring⟩


/-! ### An arbitrary straight arc in the plane

Nothing above is special to the real axis.  The straight arc from `α` to `β`, parametrised by the
value and carrying the density `p`, is the previous case after the affine substitution
`a ↦ (a - α)/(β - α)`; the two sides of the arc become the two half-planes bounded by the line
through `α` and `β`, and the jump is again `2πi` times the density at the point.  In particular
this covers the horizontal boundary segments of the stadium-lens of
`SemialgMoments/New/LensMoment.lean`. -/

/-- The density transported to the parameter `t ∈ [0, 1]` of the arc from `α` to `β`. -/
def arcPoly (p : ℂ[X]) (α β : ℂ) : ℂ[X] := p.comp (C α + C (β - α) * X)

@[simp] theorem eval_arcPoly (p : ℂ[X]) (α β z : ℂ) :
    (arcPoly p α β).eval z = p.eval (α + (β - α) * z) := by
  simp [arcPoly, eval_comp]

/-- The Cauchy transform of the density `p` carried by the straight arc from `α` to `β`:
`H(a) = ∫_{[α,β]} p(ζ) dζ / (a - ζ)`. -/
def arcCauchy (p : ℂ[X]) (α β : ℂ) (a : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, p.eval (α + (β - α) * (t : ℂ)) * (β - α) / (a - (α + (β - α) * (t : ℂ)))

theorem arcCauchy_eq_segCauchy (p : ℂ[X]) {α β : ℂ} (hαβ : β - α ≠ 0) (a : ℂ) :
    arcCauchy p α β a = segCauchy (arcPoly p α β) 0 1 ((a - α) / (β - α)) := by
  rw [arcCauchy, segCauchy]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show p.eval (α + (β - α) * (t : ℂ)) * (β - α) / (a - (α + (β - α) * (t : ℂ)))
    = (arcPoly p α β).eval (t : ℂ) / ((a - α) / (β - α) - (t : ℂ))
  rw [eval_arcPoly]
  have hd : (a - α) / (β - α) - (t : ℂ) = (a - (α + (β - α) * (t : ℂ))) / (β - α) := by
    field_simp
    ring
  rw [hd, div_div_eq_mul_div]

/-- The continuation of `arcCauchy` from the left side of the directed line `α → β`. -/
def arcCont (p : ℂ[X]) (α β : ℂ) (a : ℂ) : ℂ :=
  segCont (arcPoly p α β) 0 1 ((a - α) / (β - α))

/-- The domain of `arcCont`: the plane minus the two closed rays of the line through `α`, `β`
outside the arc. -/
def arcDom (α β : ℂ) : Set ℂ := (fun a : ℂ => (a - α) / (β - α)) ⁻¹' segDom 0 1

theorem isOpen_arcDom {α β : ℂ} (_hαβ : β - α ≠ 0) : IsOpen (arcDom α β) :=
  (isOpen_segDom 0 1).preimage (by fun_prop (disch := assumption))

/-- The open arc lies in the domain. -/
theorem mem_arcDom_of_mem_Ioo {α β : ℂ} (hαβ : β - α ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    α + (β - α) * (t : ℂ) ∈ arcDom α β := by
  have h : (α + (β - α) * (t : ℂ) - α) / (β - α) = (t : ℂ) := by
    rw [add_sub_cancel_left, mul_comm, mul_div_assoc, div_self hαβ, mul_one]
  show (α + (β - α) * (t : ℂ) - α) / (β - α) ∈ segDom 0 1
  rw [h]
  exact mem_segDom_of_mem_Ioo ht

theorem differentiableOn_arcCont (p : ℂ[X]) {α β : ℂ} (_hαβ : β - α ≠ 0) :
    DifferentiableOn ℂ (arcCont p α β) (arcDom α β) := by
  refine DifferentiableOn.comp (differentiableOn_segCont (arcPoly p α β) 0 1)
    (fun a _ => DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption)))
    (fun a ha => ha)

/-- On the left of the directed line `α → β` the continuation *is* the contour integral. -/
theorem arcCont_eq_of_pos (p : ℂ[X]) {α β : ℂ} (hαβ : β - α ≠ 0) {a : ℂ}
    (ha : 0 < ((a - α) / (β - α)).im) : arcCont p α β a = arcCauchy p α β a := by
  rw [arcCont, arcCauchy_eq_segCauchy p hαβ, segCont_eq_of_im_pos _ _ _ ha]

/-- **The jump across a straight arc anywhere in the plane.**  On the right of the directed line
the continuation from the left differs from the contour integral by exactly `2πi` times the
density at the point. -/
theorem arcCont_eq_of_neg (p : ℂ[X]) {α β : ℂ} (hαβ : β - α ≠ 0) {a : ℂ}
    (ha : ((a - α) / (β - α)).im < 0) :
    arcCont p α β a = arcCauchy p α β a - 2 * Real.pi * Complex.I * p.eval a := by
  rw [arcCont, arcCauchy_eq_segCauchy p hαβ, segCont_eq_of_im_neg _ _ _ ha, eval_arcPoly]
  have h : α + (β - α) * ((a - α) / (β - α)) = a := by
    rw [mul_div_cancel₀ _ hαβ]
    ring
  rw [h]

/-! ### Step (a): the continuation along a path, in the repository's sense

`SemialgMoments/Monodromy/Continuation.lean` defines `IsContinuation γ F` — a family `F t`,
each holomorphic at `γ t`, with locally constant germ — and proves uniqueness of analytic
continuation for it.  For the model arc the continuation is the *single* function `segCont`,
because `segDom` is an open set on which it is holomorphic; uniqueness then says that **every**
continuation of the fixed contour integral along a path crossing the arc arrives at
`segCauchy - 2πi·p`, which is Proposition `branch`'s sentence in full. -/

theorem isContinuation_segCont (p : ℂ[X]) (x₀ x₁ : ℝ) {γ : unitInterval → ℂ}
    (hγ : ∀ t, γ t ∈ segDom x₀ x₁) :
    Monodromy.IsContinuation γ (fun _ => segCont p x₀ x₁) where
  analyticAt := fun t => (differentiableOn_segCont p x₀ x₁).analyticAt
    ((isOpen_segDom x₀ x₁).mem_nhds (hγ t))
  locally_eq := fun _ => Filter.Eventually.of_forall fun _ => Filter.EventuallyEq.rfl

/-- **Proposition `branch`, step (b), as a statement about analytic continuation.**  A path that
starts above the arc, stays off the two outer rays, and ends below it, carries the fixed contour
integral to itself minus `2πi` times the local density — whatever continuation is used, by
uniqueness. -/
theorem continuation_eq_sub_jump (p : ℂ[X]) (x₀ x₁ : ℝ) {γ : unitInterval → ℂ}
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ segDom x₀ x₁) {F : unitInterval → ℂ → ℂ}
    (hF : Monodromy.IsContinuation γ F) (hstart : 0 < (γ 0).im)
    (h0 : F 0 =ᶠ[𝓝 (γ 0)] segCauchy p x₀ x₁) (hend : (γ 1).im < 0) :
    F 1 (γ 1) = segCauchy p x₀ x₁ (γ 1) - 2 * Real.pi * Complex.I * p.eval (γ 1) := by
  have hup : IsOpen {a : ℂ | 0 < a.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq0 : F 0 =ᶠ[𝓝 (γ 0)] segCont p x₀ x₁ := by
    refine h0.trans ?_
    filter_upwards [hup.mem_nhds hstart] with a ha
    exact (segCont_eq_of_im_pos p x₀ x₁ ha).symm
  have hall := Monodromy.IsContinuation.eventuallyEq hγc hF
    (isContinuation_segCont p x₀ x₁ hγ) heq0 1
  rw [hall.eq_of_nhds, segCont_eq_of_im_neg p x₀ x₁ hend]

/-! ### The model arc satisfies the hypotheses of step (c)

`SemialgMoments/New/BranchLimit.lean` proves the dominated-convergence limit of step (c) for the
Cauchy transform `Phi` of an arbitrary complex measure, under two hypotheses: the fibre over `b`
carries no mass, and the approach set is angularly separated from the support.  The model arc of
this file satisfies both, so step (c) is not vacuous where step (b) puts us.  The approach set is
the *vertical* ray at `b`, which is exactly the proposition's generic ray: it meets the image arc
transversally. -/

/-- The segment transform is the Cauchy transform of the measure `p(t) dt` on `[x₀, x₁]`. -/
theorem segCauchy_eq_Phi (p : ℂ[X]) {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (a : ℂ) :
    segCauchy p x₀ x₁ a
      = Phi (volume.restrict (Ioc x₀ x₁)) (fun t : ℝ => (t : ℂ))
          (fun t : ℝ => p.eval (t : ℂ)) a := by
  rw [segCauchy, intervalIntegral.integral_of_le hx, Phi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show p.eval (t : ℂ) / (a - (t : ℂ)) = (a - (t : ℂ))⁻¹ * p.eval (t : ℂ)
  rw [div_eq_mul_inv, mul_comm]

theorem integrable_segDensity (p : ℂ[X]) (x₀ x₁ : ℝ) :
    Integrable (fun t : ℝ => p.eval (t : ℂ)) (volume.restrict (Ioc x₀ x₁)) := by
  have hc : ContinuousOn (fun t : ℝ => p.eval (t : ℂ)) (Icc x₀ x₁) :=
    ((Polynomial.differentiable p).continuous.comp Complex.continuous_ofReal).continuousOn
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The fibre of the parametrisation over any point is a single real number, hence null: the
measure `u dg` of Proposition `branch` has no mass on `g = b`. -/
theorem nullFibre_seg (x₀ x₁ : ℝ) (b : ℂ) :
    (volume.restrict (Ioc x₀ x₁)) ((fun t : ℝ => (t : ℂ)) ⁻¹' {b}) = 0 := by
  have hsub : ((fun t : ℝ => (t : ℂ)) ⁻¹' {b}) ⊆ {b.re} := by
    intro t ht
    have : (t : ℂ) = b := ht
    simp [← this]
  refine measure_mono_null hsub ?_
  have h1 : (volume.restrict (Ioc x₀ x₁)) ({b.re} : Set ℝ) ≤ volume ({b.re} : Set ℝ) :=
    Measure.restrict_le_self _
  rw [Real.volume_singleton] at h1
  exact nonpos_iff_eq_zero.1 h1

/-- The vertical ray at `b` is angularly separated from the real axis, with constant `1`. -/
theorem angularSep_vertical (x₀ x₁ : ℝ) {b : ℂ} (hb : 0 ≤ b.im) :
    AngularSepOn (volume.restrict (Ioc x₀ x₁)) (fun t : ℝ => (t : ℂ)) b
      (ray b Complex.I) 1 := by
  refine angularSep_of_halfSpace fun t => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith

/-- **Step (c) for the model arc of step (b).**  `(a - b) · H(a) → 0` as `a → b` down the
vertical ray, for every `b` in the closed upper half-plane — in particular for every `b` on the
arc itself. -/
theorem tendsto_sub_mul_segCauchy (p : ℂ[X]) {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) {b : ℂ}
    (hb : 0 ≤ b.im) :
    Tendsto (fun a => (a - b) * segCauchy p x₀ x₁ a) (𝓝[ray b Complex.I] b) (𝓝 0) := by
  have h := tendsto_sub_mul_Phi_of_nullFibre (μ := volume.restrict (Ioc x₀ x₁))
    (f := fun t : ℝ => (t : ℂ)) (g := fun t : ℝ => p.eval (t : ℂ)) (b := b)
    (Complex.measurable_ofReal) (integrable_segDensity p x₀ x₁)
    (notMem_ray_self Complex.I_ne_zero) (angularSep_vertical x₀ x₁ hb) (nullFibre_seg x₀ x₁ b)
  refine h.congr fun a => ?_
  rw [segCauchy_eq_Phi p hx a]

/-- **The acquired term of step (b) is bounded near a finite point**, so by
`tendsto_sub_mul_of_bddAbove` it contributes nothing to the limit of step (c).  This is the
proposition's "all the acquired `u(a)` terms stay bounded at every such `b`", for the model
density. -/
theorem bddAbove_jump (p : ℂ[X]) (b : ℂ) (r : ℝ) :
    ∃ M : ℝ, ∀ a ∈ Metric.closedBall b r,
      ‖2 * Real.pi * Complex.I * p.eval a‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall b r).exists_bound_of_continuousOn
    (f := fun a : ℂ => 2 * Real.pi * Complex.I * p.eval a)
    (continuous_const.mul (Polynomial.differentiable p).continuous).continuousOn
  exact ⟨M, hM⟩

end SemialgMoments.Branch

end
end
