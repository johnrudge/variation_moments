module

public import SemialgMoments.Cauchy

/-!
# The dominated-convergence limit of Proposition `branch`

This is step (c) of the second half of Proposition `branch` of `notes/shape/structure.tex`:

> For the fixed contour term, `|(a - b)/(a - g)|` is uniformly bounded by angular separation
> near `b` and tends to zero except on `g = b`, where the measure `u dg` has no mass.
> Dominated convergence gives `(a - b) H_g(a) → 0` on the continued branch.

The object `H_g` of that proposition is the Cauchy transform `Phi μ f g` of `SemialgMoments.Cauchy`
— the push-forward of the complex measure `g μ` along `f` — with `μ` the parameter measure on the
boundary arcs, `f` the polynomial coordinate `g` of the proposition and `g` the density `u dg/dt`.
Nothing below is special to that situation: the statements are about the Cauchy transform of an
arbitrary complex measure of finite total variation.

## Main results

* `tendsto_sub_mul_Phi` — **the limit, in sharp form**.  Under the angular-separation bound alone,
  `(a - b) · Phi μ f g a` tends to `∫_{f = b} g dμ`, the mass the measure carries on the fibre
  over `b`.  This is both halves of the quoted sentence at once: the limit vanishes exactly when
  that fibre integral does, so the proposition's "where the measure `u dg` has no mass" is not
  merely sufficient but necessary (`not_tendsto_sub_mul_Phi_of_atom`).
* `tendsto_sub_mul_Phi_of_nullFibre` — the form the proposition uses.
* `angularSep_of_halfSpace` — **the angular separation is non-vacuous**, with constant `1`: a ray
  leaving `b` in a direction `e` such that the values of `f` all lie in the closed half-plane
  `Re((f x - b) ē) ≤ 0` is angularly separated from `f`.  This is the proposition's "choose the ray
  also to avoid the finitely many tangent directions of `g(∂Ω)` at the roots", in the form in which
  it is used.
* `tendsto_sub_mul_of_bddAbove` — the *acquired* terms of step (b) (the `±2πi u(a)` picked up at
  each crossing) contribute nothing to the limit, because they stay bounded.
* `branch_contradiction` — **the skeleton of the proposition**: the arithmetic that turns
  `(a - b) H_g(a) → 0` on every lifted branch into `s H_{P(g)}(s) → 0`, contradicting the required
  value `A ≠ 0` of a witness.  Every analytic input is an explicit hypothesis, so this records
  exactly what steps (a) and (b) have to supply.

Steps (a) and (b) themselves, for the model arc, are in `SemialgMoments/New/BranchJump.lean`;
`tendsto_sub_mul_segCauchy` there is the present file's limit applied to that arc, so neither
hypothesis is vacuous where it is meant to be used.

## Guards

* `not_tendsto_sub_mul_Phi_of_atom` — drop "the measure `u dg` has no mass on `g = b`" and the
  conclusion fails: a unit atom at `b` gives `(a - b) H(a) = 1` identically, while the angular
  separation holds with constant `1`.
* `guard_branch_hO`, `guard_branch_hlim` — the two analytic hypotheses of `branch_contradiction`
  are each load-bearing: dropping either leaves data with `A ≠ 0` satisfying everything else, so
  no contradiction follows.  (`A ≠ 0` is not a hypothesis of `branch_contradiction`: it concludes
  `A = 0`, which is the contradiction only because a witness needs `A ≠ 0`.)

**Not guarded.**  No counterexample is given for dropping the angular separation
`AngularSepOn`.  It is what makes the dominating function constant, and it is used exactly as
Proposition `branch` uses it, but for a bounded density on a rectifiable arc the conclusion is
true without it (local integrability of `1/|z|` in the plane), so a refutation needs an atomic or
unbounded-density example; none is formalised here.
-/

open MeasureTheory Metric Set Filter Topology

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments.Branch

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ} {b : ℂ}

/-! ## Angular separation -/

/-- **Angular separation.**  Every point `a` of the approach set `S` is at least `C⁻¹‖a - b‖` away
from every value of `f`.  In Proposition `branch` `S` is a short piece of the generic ray ending
at `b`, `f` is the polynomial coordinate restricted to the boundary, and the bound is the
proposition's "`|(a-b)/(a-g)|` is uniformly bounded by angular separation near `b`". -/
def AngularSepOn (μ : Measure α) (f : α → ℂ) (b : ℂ) (S : Set ℂ) (C : ℝ) : Prop :=
  ∀ a ∈ S, ∀ᵐ x ∂μ, ‖a - b‖ ≤ C * ‖a - f x‖

/-- The open ray leaving `b` in the direction `e`. -/
def ray (b e : ℂ) : Set ℂ := (fun r : ℝ => b + (r : ℂ) * e) '' Ioi 0

theorem mem_ray {b e : ℂ} {r : ℝ} (hr : 0 < r) : b + (r : ℂ) * e ∈ ray b e := ⟨r, hr, rfl⟩

/-- The ray accumulates at its endpoint, so the limits below are taken along a non-trivial
filter. -/
instance neBot_nhdsWithin_ray (b : ℂ) {e : ℂ} [NeZero e] : (𝓝[ray b e] b).NeBot := by
  have he : e ≠ 0 := NeZero.ne e
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 he
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨b + ((ε / (2 * ‖e‖) : ℝ) : ℂ) * e, mem_ray (by positivity), ?_⟩
  have hb : b - (b + ((ε / (2 * ‖e‖) : ℝ) : ℂ) * e) = -(((ε / (2 * ‖e‖) : ℝ) : ℂ) * e) := by ring
  rw [Complex.dist_eq, hb, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hkey : ε / (2 * ‖e‖) * ‖e‖ = ε / 2 := by field_simp
  rw [hkey]
  linarith

theorem notMem_ray_self {b e : ℂ} (he : e ≠ 0) : b ∉ ray b e := by
  rintro ⟨r, hr, hre⟩
  have : (r : ℂ) * e = 0 := by linear_combination hre
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (Complex.ofReal_eq_zero.1 h) hr.ne'
  · exact he h

/-- **The angular separation is non-vacuous.**  If all the values of `f` lie in the closed
half-plane `Re((f x - b) · conj e) ≤ 0`, then the open ray `b + ℝ_{>0} e` is angularly separated
from `f` with constant `1`.  Geometrically: the ray leaves `b` into the open half-plane on the far
side of every value of `f`.  In Proposition `branch` this is the choice of a ray avoiding the
finitely many tangent directions of the image arcs at `b`. -/
theorem angularSep_of_halfSpace {e : ℂ} (hf : ∀ x, ((f x - b) * (starRingEnd ℂ) e).re ≤ 0) :
    AngularSepOn μ f b (ray b e) 1 := by
  rintro a ⟨r, hr, rfl⟩
  refine Eventually.of_forall fun x => ?_
  have hre : ((r : ℂ) * e) ≠ 0 ∨ True := Or.inr trivial
  set v : ℂ := f x - b with hv
  have hsub : b + (r : ℂ) * e - f x = (r : ℂ) * e - v := by rw [hv]; ring
  have hab : b + (r : ℂ) * e - b = (r : ℂ) * e := by ring
  have hcross : (((r : ℂ) * e) * (starRingEnd ℂ) v).re ≤ 0 := by
    have h1 : (((r : ℂ) * e) * (starRingEnd ℂ) v).re = r * ((v * (starRingEnd ℂ) e).re) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hf x)
  have hsq : ‖b + (r : ℂ) * e - b‖ ^ 2 ≤ ‖b + (r : ℂ) * e - f x‖ ^ 2 := by
    rw [hab, hsub, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    have := Complex.normSq_nonneg v
    linarith
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ## The limit -/

/-- The fibre of `f` over `b`. -/
theorem measurableSet_fibre (hf : Measurable f) (b : ℂ) : MeasurableSet (f ⁻¹' {b}) :=
  hf (measurableSet_singleton b)

/-- **The dominated-convergence limit of Proposition `branch`, in sharp form.**

Under angular separation alone, `(a - b) · H(a)` tends, as `a → b` through the approach set, to the
mass `∫_{f = b} g dμ` the measure carries on the fibre over `b`.  The proposition's hypothesis
"the measure `u dg` has no mass on `g = b`" is therefore exactly the condition for the limit to be
zero — see `tendsto_sub_mul_Phi_of_nullFibre` and `not_tendsto_sub_mul_Phi_of_atom`. -/
theorem tendsto_sub_mul_Phi (hf : Measurable f) (hg : Integrable g μ)
    {S : Set ℂ} {C : ℝ} (hbS : b ∉ S) (hsep : AngularSepOn μ f b S C) :
    Tendsto (fun a => (a - b) * Phi μ f g a) (𝓝[S] b) (𝓝 (∫ x in f ⁻¹' {b}, g x ∂μ)) := by
  classical
  set F : ℂ → α → ℂ := fun a x => (a - b) * ((a - f x)⁻¹ * g x) with hF
  have hSmem : S ∈ 𝓝[S] b := self_mem_nhdsWithin
  have hint : ∀ a : ℂ, ∫ x, F a x ∂μ = (a - b) * Phi μ f g a := by
    intro a
    rw [hF, MeasureTheory.integral_const_mul]
    rfl
  have hdct : Tendsto (fun a => ∫ x, F a x ∂μ) (𝓝[S] b)
      (𝓝 (∫ x, (f ⁻¹' {b}).indicator g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖g x‖) ?_ ?_
      (hg.norm.const_mul C) ?_
    · exact Eventually.of_forall fun a =>
        ((measurable_const.sub hf).inv.aestronglyMeasurable.mul hg.1).const_mul _
    · filter_upwards [hSmem] with a ha
      filter_upwards [hsep a ha] with x hx
      rw [hF]
      by_cases hax : a - f x = 0
      · exfalso
        have h0 : ‖a - b‖ ≤ 0 := by rw [hax] at hx; simpa using hx
        have hab : a = b := by
          have := le_antisymm h0 (norm_nonneg (a - b))
          rwa [norm_eq_zero, sub_eq_zero] at this
        exact hbS (hab ▸ ha)
      · rw [norm_mul, norm_mul, norm_inv]
        have hpos : 0 < ‖a - f x‖ := norm_pos_iff.2 hax
        rw [← mul_assoc]
        gcongr
        rw [mul_inv_le_iff₀ hpos]
        linarith [hx]
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : f x = b
      · rw [Set.indicator_of_mem (show x ∈ f ⁻¹' {b} by simpa using hx)]
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hSmem] with a ha
        have hab : a - b ≠ 0 := sub_ne_zero.2 (fun h => hbS (h ▸ ha))
        show g x = (a - b) * ((a - f x)⁻¹ * g x)
        rw [hx, ← mul_assoc, mul_inv_cancel₀ hab, one_mul]
      · rw [Set.indicator_of_notMem (show x ∉ f ⁻¹' {b} by simpa using hx)]
        have hcont : ContinuousAt (fun a : ℂ => (a - b) * ((a - f x)⁻¹ * g x)) b := by
          have : b - f x ≠ 0 := sub_ne_zero.2 (fun h => hx h.symm)
          fun_prop (disch := assumption)
        have h0 : (b - b) * ((b - f x)⁻¹ * g x) = 0 := by simp
        exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  rw [MeasureTheory.integral_indicator (measurableSet_fibre hf b)] at hdct
  exact hdct.congr hint

/-- **Proposition `branch`, step (c).**  When the measure carries no mass on the fibre over `b`,
`(a - b) H(a) → 0`. -/
theorem tendsto_sub_mul_Phi_of_nullFibre (hf : Measurable f) (hg : Integrable g μ)
    {S : Set ℂ} {C : ℝ} (hbS : b ∉ S) (hsep : AngularSepOn μ f b S C)
    (hnull : μ (f ⁻¹' {b}) = 0) :
    Tendsto (fun a => (a - b) * Phi μ f g a) (𝓝[S] b) (𝓝 0) := by
  have h := tendsto_sub_mul_Phi hf hg hbS hsep
  rwa [MeasureTheory.setIntegral_measure_zero g hnull] at h

/-! ## The acquired terms -/

/-- **The terms acquired at the crossings do not matter.**  Step (b) of Proposition `branch`
replaces the fixed contour integral by itself plus `±2πi` times finitely many local branches
`u(a)`; the proposition's hypothesis is that these "stay bounded at every such `b`".  A bounded
perturbation contributes nothing to the limit of `(a - b)·(…)`. -/
theorem tendsto_sub_mul_of_bddAbove {S : Set ℂ} {E : ℂ → ℂ} {M : ℝ}
    (hE : ∀ a ∈ S, ‖E a‖ ≤ M) :
    Tendsto (fun a => (a - b) * E a) (𝓝[S] b) (𝓝 0) := by
  rcases eq_empty_or_nonempty S with h | ⟨a₀, ha₀⟩
  · subst h
    rw [nhdsWithin_empty]
    exact tendsto_bot
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hE a₀ ha₀)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun a : ℂ => ‖a - b‖ * M) (𝓝[S] b) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℂ => ‖a - b‖) (𝓝[S] b) (𝓝 0) := by
      have : Tendsto (fun a : ℂ => ‖a - b‖) (𝓝 b) (𝓝 ‖b - b‖) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).tendsto b
      simpa using this.mono_left nhdsWithin_le_nhds
    simpa using h1.mul_const M
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hE a ha) (norm_nonneg _)

/-- Fixed contour term plus bounded acquired terms: the limit is still zero. -/
theorem tendsto_sub_mul_continued (hf : Measurable f) (hg : Integrable g μ)
    {S : Set ℂ} {C M : ℝ} (hbS : b ∉ S) (hsep : AngularSepOn μ f b S C)
    (hnull : μ (f ⁻¹' {b}) = 0) {E : ℂ → ℂ} (hE : ∀ a ∈ S, ‖E a‖ ≤ M) :
    Tendsto (fun a => (a - b) * (Phi μ f g a + E a)) (𝓝[S] b) (𝓝 0) := by
  have h := (tendsto_sub_mul_Phi_of_nullFibre hf hg hbS hsep hnull).add
    (tendsto_sub_mul_of_bddAbove (b := b) hE)
  simpa [mul_add] using h

/-! ## Guards -/

/-- **The no-mass hypothesis is load-bearing.**  A unit atom at `b` — the measure `u dg` carrying
mass on the fibre `g = b` — gives `(a - b) H(a) = 1` identically, so the limit is `1`, not `0`,
although the angular separation holds with constant `1` (indeed with equality). -/
theorem not_tendsto_sub_mul_Phi_of_atom (b : ℂ) :
    ∃ (μ : Measure Unit) (f g : Unit → ℂ), Measurable f ∧ Integrable g μ ∧
      AngularSepOn μ f b (ray b 1) 1 ∧
      ¬ Tendsto (fun a => (a - b) * Phi μ f g a) (𝓝[ray b 1] b) (𝓝 0) := by
  classical
  refine ⟨Measure.dirac (), fun _ => b, fun _ => 1, measurable_const, ?_, ?_, ?_⟩
  · exact (integrable_const (1 : ℂ))
  · intro a _
    exact Eventually.of_forall fun _ => by rw [one_mul]
  · intro hcon
    have hval : ∀ a ∈ ray b 1, (a - b) * Phi (Measure.dirac ()) (fun _ => b) (fun _ => 1) a = 1 := by
      rintro a ⟨r, hr, rfl⟩
      have hab : b + (r : ℂ) * 1 - b ≠ 0 := by
        simp only [mul_one, add_sub_cancel_left]
        exact_mod_cast hr.ne'
      simp only [Phi, MeasureTheory.integral_dirac, mul_one]
      exact mul_inv_cancel₀ (by simpa using hab)
    have h1 : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[ray b 1] b) (𝓝 0) :=
      hcon.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha using hval a ha)
    exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)

/-! ## The skeleton of Proposition `branch`

The last paragraph of the proposition reads:

> If the asserted branch does not exist, all the acquired `u(a)` terms stay bounded at every such
> `b`. … Dominated convergence gives `(a - b) H_g(a) → 0` on the continued branch.  Since
> `s/P'(a) = O(a - b)`, we get `s H_{P(g)}(s) → 0`, contradicting the required value `A`.

`branch_contradiction` is exactly that arithmetic, with every analytic input an explicit
hypothesis.  It therefore records precisely what steps (a) — existence of the continued branches
`a i` along the ray — and (b) — the form of the continuation, hence the bound `hlim` through
`tendsto_sub_mul_continued` — have to supply.  The partial-fraction identity
`H_{P(g)}(s) = Σ_{P(a) = s} H_g(a)/P'(a)` is the hypothesis `hsum`. -/

/-- **The skeleton of Proposition `branch`.**  Along a filter `l` (the generic ray approaching
`0`), suppose

* `hval`: the witness identity `s H_{P(g)}(s) = A`;
* `hsum`: the partial-fraction formula `H_{P(g)}(s) = Σ_i H_g(a_i(s))/P'(a_i(s))` over the lifted
  branches;
* `hO`: `s/P'(a_i(s)) = O(a_i(s) - b_i)`, which at a root of multiplicity `e` comes from
  `a - b ∼ c s^{1/e}`;
* `hlim`: `(a_i(s) - b_i) H_g(a_i(s)) → 0`, the conclusion of step (c).

Then `A = 0`: no witness.  -/
theorem branch_contradiction {ι : Type*} [Fintype ι] {l : Filter ℂ} [l.NeBot]
    {A : ℂ} {Hp Hg : ℂ → ℂ} {a : ι → ℂ → ℂ} {bb : ι → ℂ} {Pder : ℂ → ℂ}
    (hval : ∀ᶠ s in l, s * Hp s = A)
    (hsum : ∀ᶠ s in l, Hp s = ∑ i, Hg (a i s) / Pder (a i s))
    (hO : ∀ i, ∃ C : ℝ, ∀ᶠ s in l, ‖s / Pder (a i s)‖ ≤ C * ‖a i s - bb i‖)
    (hlim : ∀ i, Tendsto (fun s => (a i s - bb i) * Hg (a i s)) l (𝓝 0)) :
    A = 0 := by
  classical
  have hterm : ∀ i : ι, Tendsto (fun s => s * (Hg (a i s) / Pder (a i s))) l (𝓝 0) := by
    intro i
    obtain ⟨C, hC⟩ := hO i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun s => C * ‖(a i s - bb i) * Hg (a i s)‖)
      (Eventually.of_forall fun s => norm_nonneg _) ?_ ?_
    · filter_upwards [hC] with s hs
      have he : s * (Hg (a i s) / Pder (a i s)) = (s / Pder (a i s)) * Hg (a i s) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [he, norm_mul, norm_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg (Hg (a i s)))
    · have h2 : Tendsto (fun s => ‖(a i s - bb i) * Hg (a i s)‖) l (𝓝 0) := by
        simpa using (hlim i).norm
      simpa using Filter.Tendsto.const_mul C h2
  have hzero : Tendsto (fun s => s * Hp s) l (𝓝 0) := by
    have hs : Tendsto (fun s => ∑ i, s * (Hg (a i s) / Pder (a i s))) l (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => hterm i
      simpa using this
    refine hs.congr' ?_
    filter_upwards [hsum] with s h
    rw [h, Finset.mul_sum]
  have hA : Tendsto (fun _ : ℂ => A) l (𝓝 0) := hzero.congr' hval
  exact (tendsto_nhds_unique hA tendsto_const_nhds).symm

/-! ## Guards for the skeleton

In each case the conclusion `A = 0` is a *contradiction* only because `A ≠ 0` is what a witness
requires; so dropping a hypothesis is refuted by exhibiting data that satisfies all the others
with `A ≠ 0`.  Each guard below does that. -/

/-- **`hO` is load-bearing.**  With `H_g` constant and `P'(a) = a`, the limit `hlim` holds and the
witness identity holds with `A ≠ 0`, but `s/P'(a(s)) = 1` is not `O(a(s) - b)`. -/
theorem guard_branch_hO (A : ℂ) (hA : A ≠ 0) :
    ∃ (Hp Hg : ℂ → ℂ) (a : Unit → ℂ → ℂ) (bb : Unit → ℂ) (Pder : ℂ → ℂ),
      (∀ᶠ s in 𝓝[ray 0 1] (0 : ℂ), s * Hp s = A) ∧
      (∀ᶠ s in 𝓝[ray 0 1] (0 : ℂ), Hp s = ∑ i, Hg (a i s) / Pder (a i s)) ∧
      (∀ i, Tendsto (fun s => (a i s - bb i) * Hg (a i s)) (𝓝[ray 0 1] (0 : ℂ)) (𝓝 0)) ∧
      A ≠ 0 := by
  refine ⟨fun s => A / s, fun _ => A, fun _ s => s, fun _ => 0, fun s => s, ?_, ?_, ?_, hA⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := by
      rintro rfl; exact notMem_ray_self one_ne_zero hs
    field_simp
  · filter_upwards with s
    simp
  · intro i
    have h1 : Continuous (fun s : ℂ => (s - 0) * A) := by fun_prop
    simpa using (h1.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ray 0 1))

/-- **`hlim` is load-bearing.**  With `H_g(a) = A/a` the partial-fraction identity and the `O`
bound both hold with `A ≠ 0`, and only `(a - b) H_g(a) → 0` fails. -/
theorem guard_branch_hlim (A : ℂ) (hA : A ≠ 0) :
    ∃ (Hp Hg : ℂ → ℂ) (a : Unit → ℂ → ℂ) (bb : Unit → ℂ) (Pder : ℂ → ℂ),
      (∀ᶠ s in 𝓝[ray 0 1] (0 : ℂ), s * Hp s = A) ∧
      (∀ᶠ s in 𝓝[ray 0 1] (0 : ℂ), Hp s = ∑ i, Hg (a i s) / Pder (a i s)) ∧
      (∀ i, ∃ C : ℝ, ∀ᶠ s in 𝓝[ray 0 1] (0 : ℂ),
        ‖s / Pder (a i s)‖ ≤ C * ‖a i s - bb i‖) ∧ A ≠ 0 := by
  refine ⟨fun s => A / s, fun z => A / z, fun _ s => s, fun _ => 0, fun _ => 1, ?_, ?_, ?_, hA⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := by
      rintro rfl; exact notMem_ray_self one_ne_zero hs
    field_simp
  · filter_upwards with s
    simp
  · exact fun _ => ⟨1, Eventually.of_forall fun s => by simp⟩

end SemialgMoments.Branch

end
end
