module

public import SemialgMoments.New.BranchJump
public import SemialgMoments.Uniform
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Crossing an analytic arc: the local form of a Cauchy integral along a curve

Let `φ`, `ρ` be holomorphic near a real point `x₀`, with `φ'(x₀) ≠ 0`, and for real `a < x₀ < b`
close to `x₀` let

```
pathK φ ρ (↑) a b s = ∫ x in a..b, ρ(x) / (s - φ(x))
```

be the Cauchy integral of the form `ρ dx` along the arc `φ([a, b])`.  `crossing` gives its local
structure near the point `s₀ = φ(x₀)` of the arc: with `ξ` the local inverse of `φ`, there is a
function `Jt` holomorphic at `s₀` such that, for `s` near `s₀`,

* `pathK … s = Jt s` when `ξ(s)` is in the upper half plane,
* `pathK … s = Jt s + 2πi · ρ(ξ(s)) / φ'(ξ(s))` when `ξ(s)` is in the lower half plane,
* and `s` is on the arc when `ξ(s)` is real.

The proof subtracts the polar part: for `u` near `x₀`,
`ρ(x) / (φ(u) - φ(x)) = M_u(x) + (ρ(u)/φ'(u)) / (u - x)` with `M_u` holomorphic in `x`
(`Mfun`, a double divided difference).  The integral of `M_u` over `[a, b]` is moved to the three
other sides of a rectangle by Cauchy–Goursat, where it is visibly holomorphic in `u`; the integral
of `1/(u - x)` is the logarithm treated in `New/BranchJump.lean` (`segCont`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral

namespace SemialgMoments.OneVar

open SemialgMoments.Branch

/-- The Cauchy integral of the form `ρ dx` pushed forward by `φ`, along the path `γ` on `[c, d]`
(without the factor `γ'`, which is constant for the paths used here). -/
def pathK (φ ρ : ℂ → ℂ) (γ : ℝ → ℂ) (c d : ℝ) (s : ℂ) : ℂ :=
  ∫ x in c..d, ρ (γ x) / (s - φ (γ x))

/-- A Cauchy-type integral is holomorphic off the image of the path. -/
theorem analyticAt_cauchyType {a b : ℝ} (hab : a ≤ b) {k D : ℝ → ℂ}
    (hk : ContinuousOn k (Icc a b)) (hD : ContinuousOn D (Icc a b)) {s₁ : ℂ}
    (hne : ∀ x ∈ Icc a b, k x ≠ s₁) :
    AnalyticAt ℂ (fun s => ∫ x in a..b, D x / (s - k x)) s₁ := by
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (f := fun x => ‖s₁ - k x‖) ((continuousOn_const.sub hk).norm)
  set η := ‖s₁ - k xm‖ with hη
  have hη0 : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (hne xm hxm).symm)
  have hfun : (fun s => ∫ x in a..b, D x / (s - k x))
      = fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc a b)) := by
    funext s
    rw [integral_of_le hab]
    exact integral_congr_ae (Eventually.of_forall fun x => div_eq_inv_mul _ _)
  rw [hfun]
  have hdiff : DifferentiableOn ℂ
      (fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc a b))) (ball s₁ (η / 2)) := by
    intro s hs
    refine (differentiableAt_transform (η := η / 2)
      ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hD.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (by positivity) ?_).differentiableWithinAt
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have h1 : η ≤ ‖s₁ - k x‖ := hmin (Ioc_subset_Icc_self hx)
    have h2 := norm_sub_norm_le (s₁ - k x) (s - k x)
    rw [sub_sub_sub_cancel_right] at h2
    rw [mem_ball, dist_eq_norm] at hs
    rw [← norm_neg (s₁ - s), neg_sub] at h2
    linarith
  exact hdiff.analyticAt (ball_mem_nhds _ (by positivity))

theorem analyticAt_pathK {φ ρ : ℂ → ℂ} {γ : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hφ : ContinuousOn (fun x => φ (γ x)) (Icc c d))
    (hρ : ContinuousOn (fun x => ρ (γ x)) (Icc c d)) {s₁ : ℂ}
    (hne : ∀ x ∈ Icc c d, φ (γ x) ≠ s₁) : AnalyticAt ℂ (pathK φ ρ γ c d) s₁ :=
  analyticAt_cauchyType hcd hφ hρ hne

/-- The regular part of `x ↦ ρ(x) / (φ(u) - φ(x))` at its pole `x = u`. -/
def Mfun (φ ρ : ℂ → ℂ) (u : ℂ) (y : ℂ) : ℂ :=
  -dslope (fun y => ρ y / dslope φ u y) u y

/-- The hypotheses on a disc around the crossing point. -/
structure CrossData (φ ρ : ℂ → ℂ) (x₀ : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  diff_φ : DifferentiableOn ℂ φ (ball x₀ r)
  diff_ρ : DifferentiableOn ℂ ρ (ball x₀ r)
  inj : InjOn φ (ball x₀ r)
  deriv_ne : ∀ y ∈ ball x₀ r, deriv φ y ≠ 0

namespace CrossData

variable {φ ρ : ℂ → ℂ} {x₀ : ℂ} {r : ℝ} (H : CrossData φ ρ x₀ r)
include H

theorem dslope_ne {u y : ℂ} (hu : u ∈ ball x₀ r) (hy : y ∈ ball x₀ r) : dslope φ u y ≠ 0 := by
  by_cases hyu : y = u
  · rw [hyu, dslope_same]; exact H.deriv_ne u hu
  · rw [dslope_of_ne _ hyu, slope_def_field]
    refine div_ne_zero (sub_ne_zero.2 fun h => hyu (H.inj hy hu h)) (sub_ne_zero.2 hyu)

theorem differentiableOn_Mfun {u : ℂ} (hu : u ∈ ball x₀ r) :
    DifferentiableOn ℂ (Mfun φ ρ u) (ball x₀ r) := by
  have hnb : ball x₀ r ∈ 𝓝 u := isOpen_ball.mem_nhds hu
  have h1 : DifferentiableOn ℂ (dslope φ u) (ball x₀ r) :=
    (Complex.differentiableOn_dslope hnb).2 H.diff_φ
  have h2 : DifferentiableOn ℂ (fun y => ρ y / dslope φ u y) (ball x₀ r) :=
    H.diff_ρ.div h1 fun y hy => H.dslope_ne hu hy
  exact ((Complex.differentiableOn_dslope hnb).2 h2).neg

theorem Mfun_eq {u y : ℂ} (hu : u ∈ ball x₀ r) (hy : y ∈ ball x₀ r) (hyu : y ≠ u) :
    Mfun φ ρ u y = ρ y / (φ u - φ y) - ρ u / deriv φ u / (u - y) := by
  have h1 : φ y - φ u ≠ 0 := sub_ne_zero.2 fun h => hyu (H.inj hy hu h)
  have h2 : y - u ≠ 0 := sub_ne_zero.2 hyu
  have h3 : φ u - φ y ≠ 0 := sub_ne_zero.2 fun h => hyu (H.inj hy hu h.symm)
  have h4 : u - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyu)
  have h5 := H.deriv_ne u hu
  rw [Mfun, dslope_of_ne _ hyu, slope_def_field, dslope_same, dslope_of_ne _ hyu, slope_def_field]
  field_simp
  ring

/-- Splitting the integral of `Mfun` along a path that avoids the pole. -/
theorem integral_Mfun {u : ℂ} (hu : u ∈ ball x₀ r) {γ : ℝ → ℂ} (hγ : Continuous γ) {c d : ℝ}
    (hcd : c ≤ d) (hmem : ∀ x ∈ Icc c d, γ x ∈ ball x₀ r) (hne : ∀ x ∈ Icc c d, γ x ≠ u) :
    ∫ x in c..d, Mfun φ ρ u (γ x)
      = pathK φ ρ γ c d (φ u) - ρ u / deriv φ u * pathK id (fun _ => 1) γ c d u := by
  have hφc : ContinuousOn (fun x => φ (γ x)) (Icc c d) :=
    H.diff_φ.continuousOn.comp hγ.continuousOn hmem
  have hρc : ContinuousOn (fun x => ρ (γ x)) (Icc c d) :=
    H.diff_ρ.continuousOn.comp hγ.continuousOn hmem
  have i1 : IntervalIntegrable (fun x => ρ (γ x) / (φ u - φ (γ x))) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hρc.div (continuousOn_const.sub hφc) fun x hx =>
      sub_ne_zero.2 fun h => hne x hx (H.inj (hmem x hx) hu h.symm)
  have i2 : IntervalIntegrable (fun x => (1 : ℂ) / (u - γ x)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact continuousOn_const.div (continuousOn_const.sub hγ.continuousOn) fun x hx =>
      sub_ne_zero.2 (Ne.symm (hne x hx))
  simp only [pathK, id]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1
    (i2.const_mul _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hcd] at hx
  rw [H.Mfun_eq hu (hmem x hx) (hne x hx)]
  ring

/-- Cauchy–Goursat: the integral of `Mfun` over the bottom side of a rectangle in the disc is the
integral over the three other sides. -/
theorem integral_Mfun_rect {u : ℂ} (hu : u ∈ ball x₀ r) {a b η : ℝ} (hab : a ≤ b) (hη : 0 ≤ η)
    (hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 η, (x : ℂ) + y * Complex.I ∈ ball x₀ r) :
    ∫ x in a..b, Mfun φ ρ u (x : ℂ)
      = (∫ x in a..b, Mfun φ ρ u (x + η * Complex.I))
        - Complex.I * (∫ y in (0 : ℝ)..η, Mfun φ ρ u (b + y * Complex.I))
        + Complex.I * ∫ y in (0 : ℝ)..η, Mfun φ ρ u (a + y * Complex.I) := by
  have hsub : (uIcc ((a : ℝ) : ℂ).re (⟨b, η⟩ : ℂ).re ×ℂ uIcc ((a : ℝ) : ℂ).im (⟨b, η⟩ : ℂ).im)
      ⊆ ball x₀ r := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    simp only [Complex.ofReal_re, Complex.ofReal_im, uIcc_of_le hab, uIcc_of_le hη] at hz
    have := hrect z.re hz.1 z.im hz.2
    rwa [Complex.re_add_im] at this
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (Mfun φ ρ u) (a : ℂ) ⟨b, η⟩
    ((H.differentiableOn_Mfun hu).mono hsub)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero,
    smul_eq_mul] at this
  linear_combination this

/-- The side integrals are holomorphic at the crossing point. -/
theorem analyticAt_side {γ : ℝ → ℂ} (hγ : Continuous γ) {c d : ℝ} (hcd : c ≤ d)
    (hmem : ∀ x ∈ Icc c d, γ x ∈ ball x₀ r) (hne : ∀ x ∈ Icc c d, γ x ≠ x₀) :
    AnalyticAt ℂ (pathK φ ρ γ c d) (φ x₀) ∧ AnalyticAt ℂ (pathK id (fun _ => 1) γ c d) x₀ := by
  refine ⟨analyticAt_pathK hcd (H.diff_φ.continuousOn.comp hγ.continuousOn hmem)
    (H.diff_ρ.continuousOn.comp hγ.continuousOn hmem)
    fun x hx h => hne x hx (H.inj (hmem x hx) (mem_ball_self H.pos) h), ?_⟩
  exact analyticAt_pathK (φ := id) (ρ := fun _ => 1) hcd hγ.continuousOn continuousOn_const hne

end CrossData

/-- A holomorphic function with non-vanishing derivative has a holomorphic local inverse. -/
theorem exists_analytic_inverse {φ : ℂ → ℂ} {x₀ : ℂ} (hφ : AnalyticAt ℂ φ x₀)
    (hd : deriv φ x₀ ≠ 0) :
    ∃ ξ : ℂ → ℂ, AnalyticAt ℂ ξ (φ x₀) ∧ ξ (φ x₀) = x₀ ∧ (∀ᶠ s in 𝓝 (φ x₀), φ (ξ s) = s) ∧
      ∀ᶠ x in 𝓝 x₀, ξ (φ x) = x := by
  have hs : HasStrictDerivAt φ (deriv φ x₀) x₀ := hφ.hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv hd
  have hc : ContDiffAt ℂ 1 φ x₀ := hφ.contDiffAt
  have hinv := hc.to_localInverse hs'.hasFDerivAt one_ne_zero
  have hleft : ∀ᶠ x in 𝓝 x₀, hc.localInverse hs'.hasFDerivAt one_ne_zero (φ x) = x :=
    (hc.hasStrictFDerivAt' hs'.hasFDerivAt one_ne_zero).eventually_left_inverse
  have hright : ∀ᶠ s in 𝓝 (φ x₀), φ (hc.localInverse hs'.hasFDerivAt one_ne_zero s) = s :=
    (hc.hasStrictFDerivAt' hs'.hasFDerivAt one_ne_zero).eventually_right_inverse
  refine ⟨_, ?_, hleft.self_of_nhds, hright, hleft⟩
  have hev := hinv.eventually (by simp)
  have hdiff : DifferentiableOn ℂ (hc.localInverse hs'.hasFDerivAt one_ne_zero)
      {y | ContDiffAt ℂ 1 (hc.localInverse hs'.hasFDerivAt one_ne_zero) y} := fun y hy =>
    (ContDiffAt.differentiableAt (show ContDiffAt ℂ 1 _ y from hy) one_ne_zero).differentiableWithinAt
  exact hdiff.analyticAt hev

theorem pathK_id_one_ofReal (a b : ℝ) (u : ℂ) :
    pathK id (fun _ => 1) (fun x : ℝ => (x : ℂ)) a b u = segCauchy 1 a b u := by
  simp [pathK, segCauchy]

/-- The identity behind the crossing lemma: for `u` near `x₀` off the real axis, the Cauchy
integral at `φ(u)` is a sum of side integrals plus the polar part. -/
theorem CrossData.pathK_eq {φ ρ : ℂ → ℂ} {x₀ : ℝ} {r : ℝ} (H : CrossData φ ρ x₀ r) {a b η : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hη : 0 < η)
    (hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 η, (x : ℂ) + y * Complex.I ∈ ball (x₀ : ℂ) r)
    {u : ℂ} (hu : u ∈ ball (x₀ : ℂ) (min η (min (x₀ - a) (b - x₀)))) (him : u.im ≠ 0) :
    pathK φ ρ (fun x : ℝ => (x : ℂ)) a b (φ u)
      = (pathK φ ρ (fun x : ℝ => (x : ℂ) + η * Complex.I) a b (φ u)
          - ρ u / deriv φ u * pathK id (fun _ => 1) (fun x : ℝ => (x : ℂ) + η * Complex.I) a b u)
        - Complex.I * (pathK φ ρ (fun y : ℝ => (b : ℂ) + y * Complex.I) 0 η (φ u)
          - ρ u / deriv φ u * pathK id (fun _ => 1) (fun y : ℝ => (b : ℂ) + y * Complex.I) 0 η u)
        + Complex.I * (pathK φ ρ (fun y : ℝ => (a : ℂ) + y * Complex.I) 0 η (φ u)
          - ρ u / deriv φ u * pathK id (fun _ => 1) (fun y : ℝ => (a : ℂ) + y * Complex.I) 0 η u)
        + ρ u / deriv φ u * segCauchy 1 a b u := by
  have hab : a ≤ b := (ha.trans hb).le
  have hnorm : ‖u - x₀‖ < min η (min (x₀ - a) (b - x₀)) := by
    rwa [mem_ball, dist_eq_norm] at hu
  have hre : |u.re - x₀| < min η (min (x₀ - a) (b - x₀)) :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - x₀)) hnorm
  have himb : |u.im| < min η (min (x₀ - a) (b - x₀)) :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (u - x₀)) hnorm
  have hre1 : a < u.re := by
    have := (abs_lt.1 hre).1
    have h2 : min η (min (x₀ - a) (b - x₀)) ≤ x₀ - a := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hre2 : u.re < b := by
    have := (abs_lt.1 hre).2
    have h2 : min η (min (x₀ - a) (b - x₀)) ≤ b - x₀ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have him2 : u.im < η := lt_of_le_of_lt (le_abs_self _) (himb.trans_le (min_le_left _ _))
  have hur : u ∈ ball (x₀ : ℂ) r := by
    have h0 : (x₀ : ℂ) + (0 : ℝ) * Complex.I ∈ ball (x₀ : ℂ) r := hrect x₀ ⟨ha.le, hb.le⟩ 0
      ⟨le_rfl, hη.le⟩
    have hx := hrect u.re ⟨hre1.le, hre2.le⟩
    by_cases h0' : 0 ≤ u.im
    · have := hx u.im ⟨h0', him2.le⟩
      rwa [Complex.re_add_im] at this
    · -- reflect: the conjugate point is in the rectangle, and has the same distance to `x₀`
      have := hx (-u.im) ⟨by linarith, by
        have := (abs_lt.1 himb).1
        have h2 := min_le_left η (min (x₀ - a) (b - x₀))
        linarith⟩
      rw [mem_ball, dist_eq_norm] at this ⊢
      have e : ‖u - (x₀ : ℂ)‖ = ‖(u.re : ℂ) + ((-u.im : ℝ) : ℂ) * Complex.I - x₀‖ := by
        rw [← Complex.norm_conj (u - x₀)]
        congr 1
        apply Complex.ext <;> simp
      rw [e]; exact this
  have hbot := H.integral_Mfun hur (γ := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal hab
    (fun x hx => by simpa using hrect x hx 0 ⟨le_rfl, hη.le⟩)
    (fun x _ h => him (by rw [← h]; simp))
  have htop := H.integral_Mfun hur (γ := fun x : ℝ => (x : ℂ) + η * Complex.I) (by fun_prop) hab
    (fun x hx => hrect x hx η ⟨hη.le, le_rfl⟩)
    (fun x _ h => him2.ne (by rw [← h]; simp))
  have hright := H.integral_Mfun hur (γ := fun y : ℝ => (b : ℂ) + y * Complex.I) (by fun_prop)
    hη.le (fun y hy => hrect b ⟨hab, le_rfl⟩ y hy)
    (fun y _ h => hre2.ne (by rw [← h]; simp))
  have hleft := H.integral_Mfun hur (γ := fun y : ℝ => (a : ℂ) + y * Complex.I) (by fun_prop)
    hη.le (fun y hy => hrect a ⟨le_rfl, hab⟩ y hy)
    (fun y _ h => hre1.ne' (by rw [← h]; simp))
  have hrectI := H.integral_Mfun_rect hur hab hη.le hrect
  rw [hbot, htop, hright, hleft, pathK_id_one_ofReal] at hrectI
  linear_combination hrectI

/-- **Crossing an analytic arc.**  Near the point `φ(x₀)` of the arc, the Cauchy integral along
`φ([a, b])` is a holomorphic function `Jt` on one side, and `Jt + 2πi · ρ/φ' ∘ ξ` on the other,
`ξ` being the local inverse of `φ`. -/
theorem crossing {φ ρ : ℂ → ℂ} {x₀ : ℝ} (hφ : AnalyticAt ℂ φ x₀) (hρ : AnalyticAt ℂ ρ x₀)
    (hd : deriv φ x₀ ≠ 0) :
    ∃ δ > 0, ∃ ξ : ℂ → ℂ, AnalyticAt ℂ ξ (φ x₀) ∧ ξ (φ x₀) = x₀ ∧
      (∀ᶠ s in 𝓝 (φ x₀), φ (ξ s) = s) ∧
      (∀ x : ℝ, |x - x₀| < δ → φ x = φ x₀ → x = x₀) ∧
      ∀ a b : ℝ, x₀ - δ < a → a < x₀ → x₀ < b → b < x₀ + δ →
        ∃ Jt : ℂ → ℂ, AnalyticAt ℂ Jt (φ x₀) ∧ ∀ᶠ s in 𝓝 (φ x₀),
          (0 < (ξ s).im → pathK φ ρ (fun x : ℝ => (x : ℂ)) a b s = Jt s) ∧
          ((ξ s).im < 0 → pathK φ ρ (fun x : ℝ => (x : ℂ)) a b s
            = Jt s + 2 * Real.pi * Complex.I * (ρ (ξ s) / deriv φ (ξ s))) ∧
          ((ξ s).im = 0 → ∃ x ∈ Ioo a b, φ (x : ℂ) = s) := by
  obtain ⟨ξ, hξ, hξ0, hright, hleft⟩ := exists_analytic_inverse hφ hd
  have hdc : ∀ᶠ y in 𝓝 (x₀ : ℂ), deriv φ y ≠ 0 := hφ.deriv.continuousAt.eventually_ne hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hφ.eventually_analyticAt.and hρ.eventually_analyticAt).and hleft).and hdc)
  have H : CrossData φ ρ x₀ r :=
    ⟨hr, fun y hy => (hball y hy).1.1.1.differentiableAt.differentiableWithinAt,
      fun y hy => (hball y hy).1.1.2.differentiableAt.differentiableWithinAt,
      fun y hy z hz h => by rw [← (hball y hy).1.2, ← (hball z hz).1.2, h],
      fun y hy => (hball y hy).2⟩
  refine ⟨r / 2, by positivity, ξ, hξ, hξ0, hright, fun x hx h => ?_, fun a b ha1 ha hb hb1 => ?_⟩
  · have hxm : (x : ℂ) ∈ ball (x₀ : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    exact_mod_cast H.inj hxm (mem_ball_self hr) h
  have hab : a ≤ b := (ha.trans hb).le
  have hη : (0 : ℝ) < r / 2 := by positivity
  have hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 (r / 2), (x : ℂ) + y * Complex.I ∈ ball (x₀ : ℂ) r := by
    intro x hx y hy
    rw [mem_ball, dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + y * Complex.I - x₀)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, sub_zero] at h1
    have h2 : |x - x₀| < r / 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : |y| ≤ r / 2 := by rw [abs_of_nonneg hy.1]; exact hy.2
    linarith
  -- the three sides
  obtain ⟨t1, t2⟩ := H.analyticAt_side (γ := fun x : ℝ => (x : ℂ) + (r / 2 : ℝ) * Complex.I)
    (by fun_prop) hab (fun x hx => hrect x hx (r / 2) ⟨hη.le, le_rfl⟩)
    (fun x _ h => hη.ne' (by simpa using congrArg Complex.im h))
  obtain ⟨r1, r2⟩ := H.analyticAt_side (γ := fun y : ℝ => (b : ℂ) + y * Complex.I)
    (by fun_prop) hη.le (fun y hy => hrect b ⟨hab, le_rfl⟩ y hy)
    (fun y _ h => hb.ne' (by simpa using congrArg Complex.re h))
  obtain ⟨l1, l2⟩ := H.analyticAt_side (γ := fun y : ℝ => (a : ℂ) + y * Complex.I)
    (by fun_prop) hη.le (fun y hy => hrect a ⟨le_rfl, hab⟩ y hy)
    (fun y _ h => ha.ne (by simpa using congrArg Complex.re h))
  have hξ' : AnalyticAt ℂ ξ (φ x₀) := hξ
  have hcomp : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f (x₀ : ℂ) → AnalyticAt ℂ (fun s => f (ξ s)) (φ x₀) :=
    fun {f} hf => AnalyticAt.comp (g := f) (f := ξ) (by rw [hξ0]; exact hf) hξ
  have hh : AnalyticAt ℂ (fun s => ρ (ξ s) / deriv φ (ξ s)) (φ x₀) :=
    (hcomp hρ).div (hcomp hφ.deriv) (by rw [hξ0]; exact hd)
  have hseg : AnalyticAt ℂ (segCont 1 a b) (x₀ : ℂ) :=
    (differentiableOn_segCont 1 a b).analyticAt
      ((isOpen_segDom a b).mem_nhds (mem_segDom_of_mem_Ioo ⟨ha, hb⟩))
  refine ⟨fun s => (pathK φ ρ (fun x : ℝ => (x : ℂ) + (r / 2 : ℝ) * Complex.I) a b s
          - ρ (ξ s) / deriv φ (ξ s)
            * pathK id (fun _ => 1) (fun x : ℝ => (x : ℂ) + (r / 2 : ℝ) * Complex.I) a b (ξ s))
        - Complex.I * (pathK φ ρ (fun y : ℝ => (b : ℂ) + y * Complex.I) 0 (r / 2) s
          - ρ (ξ s) / deriv φ (ξ s)
            * pathK id (fun _ => 1) (fun y : ℝ => (b : ℂ) + y * Complex.I) 0 (r / 2) (ξ s))
        + Complex.I * (pathK φ ρ (fun y : ℝ => (a : ℂ) + y * Complex.I) 0 (r / 2) s
          - ρ (ξ s) / deriv φ (ξ s)
            * pathK id (fun _ => 1) (fun y : ℝ => (a : ℂ) + y * Complex.I) 0 (r / 2) (ξ s))
        + ρ (ξ s) / deriv φ (ξ s) * segCont 1 a b (ξ s), ?_, ?_⟩
  · exact (((t1.sub (hh.mul (hcomp t2))).sub (analyticAt_const.mul (r1.sub (hh.mul (hcomp r2))))).add
      (analyticAt_const.mul (l1.sub (hh.mul (hcomp l2))))).add (hh.mul (hcomp hseg))
  · have hε : 0 < min (r / 2) (min (x₀ - a) (b - x₀)) :=
      lt_min hη (lt_min (by linarith) (by linarith))
    have hnear : ∀ᶠ s in 𝓝 (φ x₀), ξ s ∈ ball (x₀ : ℂ) (min (r / 2) (min (x₀ - a) (b - x₀))) := by
      have := hξ.continuousAt
      rw [ContinuousAt, hξ0] at this
      exact this (ball_mem_nhds _ hε)
    filter_upwards [hright, hnear] with s hs hu
    have key : ∀ him : (ξ s).im ≠ 0, _ := fun him => H.pathK_eq ha hb hη hrect hu him
    rw [hs] at key
    refine ⟨fun him => ?_, fun him => ?_, fun him => ?_⟩
    · rw [key him.ne', segCont_eq_of_im_pos 1 a b him]
    · rw [key him.ne, segCont_eq_of_im_neg 1 a b him]
      simp only [Polynomial.eval_one]
      ring
    · have hnorm : ‖ξ s - x₀‖ < min (r / 2) (min (x₀ - a) (b - x₀)) := by
        rwa [mem_ball, dist_eq_norm] at hu
      have hre : |(ξ s).re - x₀| < min (r / 2) (min (x₀ - a) (b - x₀)) :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (ξ s - x₀)) hnorm
      have h2 : min (r / 2) (min (x₀ - a) (b - x₀)) ≤ x₀ - a :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min (r / 2) (min (x₀ - a) (b - x₀)) ≤ b - x₀ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h4 := abs_lt.1 hre
      refine ⟨(ξ s).re, ⟨by linarith, by linarith⟩, ?_⟩
      have : ((ξ s).re : ℂ) = ξ s := Complex.ext (by simp) (by simp [him])
      rw [this, hs]

end SemialgMoments.OneVar
