module

public import SemialgMoments.New.Transform
public import SemialgMoments.New.DiscMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The stadium-lens: Green's formula, its area, and the exceptional cubic's first moment

This file carries out, exactly and unconditionally, the computation that closes §3.3 of
`notes/quadrature/cubic_traces_dec18.md` — the last step of the lens half of survey Claim 8.2 —
together with the concrete-curve substitute for the Green's formula that opens Proposition
`branch` of `notes/shape/structure.tex`.

## The geometry

`lensSet p b = {|y| < b, |x| < √(1 - y²) - p}` is the survey's stadium-lens: the intersection of
the two unit discs centred at `±p`, cut off by two horizontal segments at height `±b`.  With
`p = (cos θ)/2` and `b = sin θ` the two circular arcs each have angular length `2θ`, and
`b² = 1 - 4p²`.  `SemialgMoments.lens` of `New/Transform.lean` is the case `θ = π/3`
(`lens_eq_lensSet`).

## What is proved

* `setIntegral_lensSet` — **Fubini for the lens**: the integral of a continuous function over the
  lens is the iterated integral, height outside.  The transfer `ℂ ≃ ℝ × ℝ` is
  `Complex.volume_preserving_equiv_real_prod`.
* `green_lens` — **Green's formula on the lens, horizontal direction**: `∫_L ∂F/∂x dA` is the
  integral of `F` over the two circular arcs.  Proposition `branch` of `structure.tex` begins
  with Green's formula on the boundary arcs of a bounded semialgebraic domain; the vendored OAI
  library has no Stokes theorem for semialgebraic chains (its triangulation `Geo.Cut.Tri` is
  only `C⁰`, while `Analytic.Form.integrate_d` needs `C^∞`).  For a *concrete* domain presented
  as a region between two graphs none of that is needed: Fubini and the fundamental theorem of
  calculus on each slice give the identity outright, and the two horizontal segments drop out
  because `dy` vanishes on them.
* `survey_lens_area` — `|L| = 2π/3` for the survey's lens, the value the survey states, via
  `lens_area` and `∫ √(1 - y²) = (y√(1-y²) + arcsin y)/2`.  This is an independent check on the
  whole region/Fubini layer: the value is computed here, not assumed.
* `lens_integral_excCubic` — **the first moment of the exceptional cubic on the lens**:
  `∫_L f dA = -(8/3) p² b (1 + 3p²)`, with `f = (z+p)²(w-p) - (z+p)`, `w = conj z`.  This is the
  value asserted in §3.3; the note's own derivation ("integrate in `x` first and use
  `(y(1-y²)^{3/2})' = (1-4y²)√(1-y²)`") is followed step for step.
* `disc_integral_excCubic` — **the same moment on a unit disc centred at a real point `c`** is
  `π (c+p)² (c-p)`, hence `0` at both centres `c = ±p` of the lens' arcs.  This is §3.3's "both
  discs have zero first moment", and it is proved from the disc pairing
  `integral_disc_pow_conj_eq` of `New/DiscMoments.lean`.
* `lens_ne_disc_combination`, `survey_lens_ne_disc_combination` — the conclusion.  §3.3 derives,
  for the one cubic its arithmetic does not exclude, the identity `H_L = (θ/π)(H_{D₁} + H_{D₂})`
  of its equation (2), valid as soon as `H_L` is algebraic.  Comparing the coefficients of
  `s⁻²` turns that into an identity between first moments.  Here the two disc moments vanish
  while the lens moment does not, so **no constant whatever** in place of `θ/π` can make the
  identity hold.  Equation (2) therefore fails for this cubic.

## What is not proved

Equation (2) itself — the passage from "`H_L` algebraic" to the arc-to-full-circle identity —
is not formalised.  Its proof in §3.1 is a monodromy argument on a compact cover (partial
fractions in the parameter, an integral matrix of orders, and the resulting constancy of the
`I_i`), and it needs the monodromy layer of `SemialgMoments/Monodromy/` applied to the specific
boundary curve, which is not done here.  What *is* done is the half of §3.3 that the identity is
used against, in exact form: the two sides are computed and found unequal.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Lens

open MeasureTheory Set Metric Complex

/-! ### The one-dimensional calculus -/

/-- The primitive used for the circular part of the lens integral. -/
def Fprim (t : ℝ) : ℝ := -t * Real.sqrt (1 - t ^ 2) ^ 3

theorem hasDerivAt_Fprim {y : ℝ} (hy : y ^ 2 < 1) :
    HasDerivAt Fprim (Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1)) y := by
  have hw : (0:ℝ) < 1 - y ^ 2 := by linarith
  have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hw.le
  have hspos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 hw
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_sub 1)
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (1 / (2 * Real.sqrt (1 - y ^ 2)) * (-(2 * y))) y :=
    (Real.hasDerivAt_sqrt hw.ne').comp y hu
  have hc : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) ^ 3)
      (3 * Real.sqrt (1 - y ^ 2) ^ 2 * (1 / (2 * Real.sqrt (1 - y ^ 2)) * (-(2 * y)))) y :=
    hs.pow 3
  have hne : Real.sqrt (1 - y ^ 2) ≠ 0 := hspos.ne'
  have hsimp : (3 : ℝ) * Real.sqrt (1 - y ^ 2) ^ 2 *
      (1 / (2 * Real.sqrt (1 - y ^ 2)) * (-(2 * y))) = -3 * y * Real.sqrt (1 - y ^ 2) := by
    field_simp
  rw [hsimp] at hc
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) y := hasDerivAt_neg y
  have hmul := hneg.mul hc
  have h3 : Real.sqrt (1 - y ^ 2) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    rw [pow_succ, hsq]
  have hval : (-1 : ℝ) * Real.sqrt (1 - y ^ 2) ^ 3 + -y * (-3 * y * Real.sqrt (1 - y ^ 2))
      = Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1) := by rw [h3]; ring
  have hFe : Fprim = (fun t : ℝ => -t) * (fun t : ℝ => Real.sqrt (1 - t ^ 2) ^ 3) := by
    funext t; simp [Fprim]
  rw [hFe, ← hval]
  exact hmul

theorem integral_sqrt_quad {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∫ y in Ioo (-b) b, Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1)
      = -2 * b * Real.sqrt (1 - b ^ 2) ^ 3 := by
  have hmem : ∀ y ∈ Set.uIcc (-b) b, y ^ 2 < 1 := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : -1 < y := by have := hy.1; linarith
    have h2 : y < 1 := by have := hy.2; linarith
    nlinarith
  have hcont : ContinuousOn (fun y : ℝ => Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1))
      (Set.uIcc (-b) b) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Fprim) (f' := fun y : ℝ => Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1))
    (a := -b) (b := b) (fun y hy => hasDerivAt_Fprim (hmem y hy))
    (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_of_le (by linarith : (-b:ℝ) ≤ b),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  simp only [Fprim]
  have : (-b) ^ 2 = b ^ 2 := by ring
  rw [this]
  ring

/-! ### The lens as a region between graphs -/

/-- The half-width of the lens at height `y`. -/
def halfWidth (p y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2) - p

/-- The stadium-lens `L(θ)` of the notes, with offset `p` and half-height `b`. -/
def lensSet (p b : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < b ∧ |z.re| < halfWidth p z.im}

/-- The same region in real coordinates `(x, y)`. -/
def lensRegion (p b : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.2| < b ∧ |q.1| < halfWidth p q.2}

/-- The survey's lens is `lensSet (1/4) (√3/2)`. -/
theorem lens_eq_lensSet : SemialgMoments.lens = lensSet (1 / 4) (Real.sqrt 3 / 2) := rfl

theorem isOpen_lensRegion (p b : ℝ) : IsOpen (lensRegion p b) := by
  have h1 : IsOpen {q : ℝ × ℝ | |q.2| < b} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {q : ℝ × ℝ | |q.1| < halfWidth p q.2} := by
    simp only [halfWidth]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem measurableSet_lensRegion (p b : ℝ) : MeasurableSet (lensRegion p b) :=
  (isOpen_lensRegion p b).measurableSet

theorem setIntegral_lensSet_eq (p b : ℝ) (g : ℂ → ℂ) :
    ∫ z in lensSet p b, g z = ∫ q in lensRegion p b, g ⟨q.1, q.2⟩ := by
  have he := Complex.volume_preserving_equiv_real_prod
  exact he.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (fun q : ℝ × ℝ => g ⟨q.1, q.2⟩) (lensRegion p b)

theorem lensRegion_subset {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 1) :
    lensRegion p b ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨hy, hx⟩
  have hs : Real.sqrt (1 - y ^ 2) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg y])
  have hx1 : |x| < 1 := by
    simp only [halfWidth] at hx; linarith
  have hy1 : |y| < 1 := lt_of_lt_of_le hy hb
  exact ⟨⟨(abs_lt.1 hx1).1.le, (abs_lt.1 hx1).2.le⟩, ⟨(abs_lt.1 hy1).1.le, (abs_lt.1 hy1).2.le⟩⟩

theorem integrable_indicator_lensRegion {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 1) {G : ℝ × ℝ → ℂ}
    (hG : Continuous G) : Integrable ((lensRegion p b).indicator G) (volume : Measure (ℝ × ℝ)) := by
  rw [integrable_indicator_iff (measurableSet_lensRegion p b)]
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact (hG.continuousOn.integrableOn_compact hK).mono_set (lensRegion_subset hp hb)

/-- The horizontal slice of the lens at height `y` is the interval `(-halfWidth, halfWidth)`. -/
theorem indicator_lensRegion_slice (p b : ℝ) (G : ℝ × ℝ → ℂ) {y : ℝ} (hy : |y| < b) (x : ℝ) :
    (lensRegion p b).indicator G (x, y)
      = (Ioo (-(halfWidth p y)) (halfWidth p y)).indicator (fun x => G (x, y)) x := by
  by_cases hx : |x| < halfWidth p y
  · rw [Set.indicator_of_mem (show (x, y) ∈ lensRegion p b from ⟨hy, hx⟩),
      Set.indicator_of_mem (Set.mem_Ioo.2 (abs_lt.1 hx))]
  · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ lensRegion p b => hx h.2),
      Set.indicator_of_notMem (fun h : x ∈ Ioo (-(halfWidth p y)) (halfWidth p y) =>
        hx (abs_lt.2 (Set.mem_Ioo.1 h)))]

theorem inner_integral_lens (p b : ℝ) (G : ℝ × ℝ → ℂ) (y : ℝ) :
    ∫ x, (lensRegion p b).indicator G (x, y)
      = (Ioo (-b) b).indicator
          (fun y => ∫ x in Ioo (-(halfWidth p y)) (halfWidth p y), G (x, y)) y := by
  by_cases hy : |y| < b
  · simp_rw [indicator_lensRegion_slice p b G hy]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      Set.indicator_of_mem (Set.mem_Ioo.2 (abs_lt.1 hy))]
  · have hz : ∀ x, (lensRegion p b).indicator G (x, y) = 0 :=
      fun x => Set.indicator_of_notMem (fun h : (x, y) ∈ lensRegion p b => hy h.1) _
    rw [Set.indicator_of_notMem (fun h : y ∈ Ioo (-b) b => hy (abs_lt.2 (Set.mem_Ioo.1 h)))]
    simp [hz]

/-- **Fubini for the lens.**  The integral of a continuous function over the stadium-lens is the
iterated integral, height outside. -/
theorem setIntegral_lensSet {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 1) {g : ℂ → ℂ}
    (hg : Continuous g) :
    ∫ z in lensSet p b, g z
      = ∫ y in Ioo (-b) b, ∫ x in Ioo (-(halfWidth p y)) (halfWidth p y), g ⟨x, y⟩ := by
  classical
  have hmk : (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ))
      = fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
    funext q; exact Complex.mk_eq_add_mul_I q.1 q.2
  have hGc : Continuous (fun q : ℝ × ℝ => g (⟨q.1, q.2⟩ : ℂ)) := by
    have hcomp : (fun q : ℝ × ℝ => g (⟨q.1, q.2⟩ : ℂ))
        = g ∘ (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) := rfl
    rw [hcomp, hmk]
    exact hg.comp (by fun_prop)
  rw [setIntegral_lensSet_eq p b g, ← MeasureTheory.integral_indicator
    (measurableSet_lensRegion p b), Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ (by
      have h := integrable_indicator_lensRegion hp hb hGc
      rwa [Measure.volume_eq_prod] at h)]
  simp_rw [inner_integral_lens p b (fun q : ℝ × ℝ => g (⟨q.1, q.2⟩ : ℂ))]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo]

/-! ### The exceptional cubic -/

/-- The cubic `f = (z + p)²(w − p) − (z + p)` of §3.3 of `cubic_traces_dec18.md`, restricted to
the real plane, where `w = conj z`.  In the notation of that note `L = z + p`, `M = w − p`,
`k = -1`; it is the one candidate the arithmetic of §3.2–§3.3 does not exclude. -/
def excCubic (p : ℝ) (z : ℂ) : ℂ :=
  (z + (p : ℂ)) ^ 2 * ((starRingEnd ℂ) z - (p : ℂ)) - (z + (p : ℂ))

theorem continuous_excCubic (p : ℝ) : Continuous (excCubic p) := by
  unfold excCubic; fun_prop

/-- The cubic in real coordinates: a cubic in `x` whose coefficients are explicit in `y`. -/
theorem excCubic_mk (p x y : ℝ) :
    excCubic p ⟨x, y⟩
      = ((x ^ 3 + p * x ^ 2 + x * (y ^ 2 - p ^ 2 - 1)
            + (3 * p * y ^ 2 - p ^ 3 - p) : ℝ) : ℂ)
        + Complex.I * ((y * (x ^ 2 - 2 * p * x + y ^ 2 - 3 * p ^ 2 - 1) : ℝ) : ℂ) := by
  have hc : (starRingEnd ℂ) ((x : ℂ) + (y : ℂ) * Complex.I)
      = (x : ℂ) - (y : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  rw [excCubic, Complex.mk_eq_add_mul_I, hc]
  push_cast
  linear_combination (-(y : ℂ) ^ 2 * ((x : ℂ) + 3 * (p : ℂ))
    - (y : ℂ) ^ 3 * Complex.I) * Complex.I_sq

/-! ### The two one-dimensional integrals -/

/-- The integral of a cubic over a symmetric interval: only the even part survives. -/
theorem integral_cubic_symm (a₃ a₂ a₁ a₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioo (-c) c, (a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀)
      = a₂ * (2 * c ^ 3 / 3) + a₀ * (2 * c) := by
  have hder : ∀ x ∈ Set.uIcc (-c) c, HasDerivAt
      (fun t : ℝ => a₃ * t ^ 4 / 4 + a₂ * t ^ 3 / 3 + a₁ * t ^ 2 / 2 + a₀ * t)
      (a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) x := by
    intro x _
    have h := ((((hasDerivAt_pow 4 x).const_mul a₃).div_const 4).add
      (((hasDerivAt_pow 3 x).const_mul a₂).div_const 3)) |>.add
      (((hasDerivAt_pow 2 x).const_mul a₁).div_const 2) |>.add
      ((hasDerivAt_id' (x := x)).const_mul a₀)
    convert h using 1
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀)
      (Set.uIcc (-c) c) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by linarith : (-c : ℝ) ≤ c),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  ring

theorem integrableOn_Ioo_of_continuous {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) (a c : ℝ) : IntegrableOn F (Ioo a c) volume :=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc (a := a) (b := c))).mono_set
    Ioo_subset_Icc_self

theorem integral_ofReal_cubic (a₃ a₂ a₁ a₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioo (-c) c, ((a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ : ℝ) : ℂ)
      = ((a₂ * (2 * c ^ 3 / 3) + a₀ * (2 * c) : ℝ) : ℂ) := by
  rw [show (∫ x in Ioo (-c) c, ((a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ : ℝ) : ℂ))
      = ((∫ x in Ioo (-c) c, (a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ : ℝ) : ℝ) : ℂ) from
    integral_ofReal, integral_cubic_symm a₃ a₂ a₁ a₀ hc]

/-- The real part of the inner (horizontal) integral of the cubic, at height `y`. -/
def lensInnerRe (p y : ℝ) : ℝ :=
  p * (2 * halfWidth p y ^ 3 / 3) + (3 * p * y ^ 2 - p ^ 3 - p) * (2 * halfWidth p y)

/-- The imaginary part of the inner (horizontal) integral of the cubic, at height `y`. -/
def lensInnerIm (p y : ℝ) : ℝ :=
  y * (2 * halfWidth p y ^ 3 / 3) + (y * (y ^ 2 - 3 * p ^ 2 - 1)) * (2 * halfWidth p y)

/-- **The horizontal integral.**  Integrating the cubic across the lens at height `y` kills the
odd powers of `x` and leaves `lensInnerRe + i·lensInnerIm`. -/
theorem inner_integral_excCubic (p y : ℝ) (hc : 0 ≤ halfWidth p y) :
    ∫ x in Ioo (-(halfWidth p y)) (halfWidth p y), excCubic p ⟨x, y⟩
      = ((lensInnerRe p y : ℝ) : ℂ) + Complex.I * ((lensInnerIm p y : ℝ) : ℂ) := by
  have hre : ∀ x : ℝ,
      (x ^ 3 + p * x ^ 2 + x * (y ^ 2 - p ^ 2 - 1) + (3 * p * y ^ 2 - p ^ 3 - p))
      = 1 * x ^ 3 + p * x ^ 2 + (y ^ 2 - p ^ 2 - 1) * x + (3 * p * y ^ 2 - p ^ 3 - p) :=
    fun x => by ring
  have him : ∀ x : ℝ, y * (x ^ 2 - 2 * p * x + y ^ 2 - 3 * p ^ 2 - 1)
      = 0 * x ^ 3 + y * x ^ 2 + (-2 * p * y) * x + (y * (y ^ 2 - 3 * p ^ 2 - 1)) :=
    fun x => by ring
  simp_rw [excCubic_mk, hre, him]
  rw [MeasureTheory.integral_add
      (integrableOn_Ioo_of_continuous (by fun_prop) _ _)
      (integrableOn_Ioo_of_continuous (by fun_prop) _ _),
    MeasureTheory.integral_const_mul, integral_ofReal_cubic _ _ _ _ hc,
    integral_ofReal_cubic _ _ _ _ hc]
  simp only [lensInnerRe, lensInnerIm]

/-! ### The vertical integral -/

theorem halfWidth_neg (p y : ℝ) : halfWidth p (-y) = halfWidth p y := by
  simp [halfWidth]

theorem integral_lensInnerIm (p : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ y in Ioo (-b) b, lensInnerIm p y = 0 := by
  have hodd : ∀ y : ℝ, lensInnerIm p (-y) = -lensInnerIm p y := by
    intro y
    simp only [lensInnerIm, halfWidth_neg, neg_sq]
    ring
  have hconv : ∀ f : ℝ → ℝ, ∫ y in Ioo (-b) b, f y = ∫ y in (-b)..b, f y := by
    intro f
    rw [intervalIntegral.integral_of_le (by linarith : (-b : ℝ) ≤ b),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : (∫ y in (-b)..b, lensInnerIm p (-y)) = ∫ y in (-b)..b, lensInnerIm p y := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  simp_rw [hodd] at h2
  rw [intervalIntegral.integral_neg] at h2
  rw [hconv]
  linarith

theorem lensInnerRe_eq {p y : ℝ} (hy : y ^ 2 ≤ 1) :
    lensInnerRe p y
      = (4 / 3) * p * (Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1))
        + (0 * y ^ 3 + (-4 * p ^ 2) * y ^ 2 + 0 * y + (4 / 3) * p ^ 4) := by
  have hs2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  simp only [lensInnerRe, halfWidth]
  linear_combination (p * ((2 / 3) * Real.sqrt (1 - y ^ 2) - 2 * p)) * hs2

theorem integral_lensInnerRe (p : ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∫ y in Ioo (-b) b, lensInnerRe p y
      = (4 / 3) * p * (-2 * b * Real.sqrt (1 - b ^ 2) ^ 3)
        + ((-4 * p ^ 2) * (2 * b ^ 3 / 3) + ((4 / 3) * p ^ 4) * (2 * b)) := by
  have hpt : ∀ y ∈ Ioo (-b) b, lensInnerRe p y
      = (4 / 3) * p * (Real.sqrt (1 - y ^ 2) * (4 * y ^ 2 - 1))
        + (0 * y ^ 3 + (-4 * p ^ 2) * y ^ 2 + 0 * y + (4 / 3) * p ^ 4) := by
    intro y hy
    have hy1 : y ^ 2 ≤ 1 := by
      have h1 : -1 < y := by have := hy.1; linarith
      have h2 : y < 1 := by have := hy.2; linarith
      nlinarith
    exact lensInnerRe_eq hy1
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt,
    MeasureTheory.integral_add
      (integrableOn_Ioo_of_continuous (by fun_prop) _ _)
      (integrableOn_Ioo_of_continuous (by fun_prop) _ _),
    MeasureTheory.integral_const_mul, integral_sqrt_quad hb0 hb1,
    integral_cubic_symm 0 (-4 * p ^ 2) 0 ((4 / 3) * p ^ 4) hb0]

theorem continuous_lensInnerRe (p : ℝ) : Continuous (lensInnerRe p) := by
  unfold lensInnerRe halfWidth; fun_prop

theorem continuous_lensInnerIm (p : ℝ) : Continuous (lensInnerIm p) := by
  unfold lensInnerIm halfWidth; fun_prop

/-- **The first moment of the exceptional cubic on the stadium-lens.**

`∫_{L(θ)} f dA = -(8/3) b p² (1 + 3p²)`, with `p = (cos θ)/2`, `b = sin θ`, the value asserted
in §3.3 of `cubic_traces_dec18.md`.  It is non-zero for `0 < p` and `0 < b`. -/
theorem lens_integral_excCubic {p b : ℝ} (hp : 0 < p) (hb0 : 0 < b) (hb1 : b < 1)
    (hpb : b ^ 2 = 1 - 4 * p ^ 2) :
    ∫ z in lensSet p b, excCubic p z
      = ((-(8 / 3) * p ^ 2 * b * (1 + 3 * p ^ 2) : ℝ) : ℂ) := by
  have hhw : ∀ y ∈ Ioo (-b) b, 0 ≤ halfWidth p y := by
    intro y hy
    have hy2 : y ^ 2 < b ^ 2 := by
      have h1 := hy.1; have h2 := hy.2; nlinarith
    have h1 : Real.sqrt (p ^ 2) ≤ Real.sqrt (1 - y ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq hp.le] at h1
    simp only [halfWidth]; linarith
  have hsb : Real.sqrt (1 - b ^ 2) = 2 * p := by
    rw [show (1 : ℝ) - b ^ 2 = (2 * p) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by linarith)
  have h1 : IntegrableOn (fun y : ℝ => ((lensInnerRe p y : ℝ) : ℂ)) (Ioo (-b) b) volume :=
    integrableOn_Ioo_of_continuous
      (Complex.continuous_ofReal.comp (continuous_lensInnerRe p)) _ _
  have h2 : IntegrableOn (fun y : ℝ => Complex.I * ((lensInnerIm p y : ℝ) : ℂ))
      (Ioo (-b) b) volume :=
    integrableOn_Ioo_of_continuous
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_lensInnerIm p))) _ _
  rw [setIntegral_lensSet hp.le (by linarith) (continuous_excCubic p),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (fun y hy => inner_integral_excCubic p y (hhw y hy)),
    MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_const_mul,
    show (∫ y in Ioo (-b) b, ((lensInnerRe p y : ℝ) : ℂ))
        = ((∫ y in Ioo (-b) b, lensInnerRe p y : ℝ) : ℂ) from integral_ofReal,
    show (∫ y in Ioo (-b) b, ((lensInnerIm p y : ℝ) : ℂ))
        = ((∫ y in Ioo (-b) b, lensInnerIm p y : ℝ) : ℂ) from integral_ofReal,
    integral_lensInnerIm p hb0.le, integral_lensInnerRe p hb0.le hb1, hsb,
    Complex.ofReal_zero, mul_zero, add_zero]
  rw [Complex.ofReal_inj]
  linear_combination (-(8 / 3) * p ^ 2 * b) * hpb

/-! ### The two discs -/

theorem integral_term_disc (k : ℂ) (a b : ℕ) :
    ∫ v : ℂ, k * (v ^ a * (starRingEnd ℂ v) ^ b * disc v)
      = k * (if a = b then ((Real.pi / (a + 1) : ℝ) : ℂ) else 0) := by
  rw [MeasureTheory.integral_const_mul, integral_disc_pow_conj_eq a b]

theorem integrable_term_disc (k : ℂ) (a b : ℕ) :
    Integrable (fun v : ℂ => k * (v ^ a * (starRingEnd ℂ v) ^ b * disc v)) := by
  have hc : Continuous (fun v : ℂ => k * (v ^ a * (starRingEnd ℂ v) ^ b)) :=
    continuous_const.mul ((continuous_pow a).mul (Complex.continuous_conj.pow b))
  simpa [mul_assoc] using integrable_disc_mul hc

/-- Every integral over the unit disc of a polynomial of degree `≤ 2` in `z` plus `conj z` times
such a polynomial: only the `1` and the `z conj z` terms survive. -/
theorem integral_disc_cubic (k₀ k₁ k₂ m₀ m₁ m₂ : ℂ) :
    ∫ v : ℂ, (k₀ + k₁ * v + k₂ * v ^ 2
        + (m₀ + m₁ * v + m₂ * v ^ 2) * (starRingEnd ℂ) v) * disc v
      = (Real.pi : ℂ) * k₀ + ((Real.pi : ℂ) / 2) * m₁ := by
  have hpt : ∀ v : ℂ, (k₀ + k₁ * v + k₂ * v ^ 2
      + (m₀ + m₁ * v + m₂ * v ^ 2) * (starRingEnd ℂ) v) * disc v
      = k₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 0 * disc v)
        + k₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 0 * disc v)
        + k₂ * (v ^ 2 * (starRingEnd ℂ v) ^ 0 * disc v)
        + m₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 1 * disc v)
        + m₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 1 * disc v)
        + m₂ * (v ^ 2 * (starRingEnd ℂ v) ^ 1 * disc v) := by
    intro v; ring
  simp_rw [hpt]
  have i1 := integrable_term_disc k₀ 0 0
  have i2 := integrable_term_disc k₁ 1 0
  have i3 := integrable_term_disc k₂ 2 0
  have i4 := integrable_term_disc m₀ 0 1
  have i5 := integrable_term_disc m₁ 1 1
  have i6 := integrable_term_disc m₂ 2 1
  have s2 : Integrable (fun v : ℂ => k₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 0 * disc v)) := i1.add i2
  have s3 : Integrable (fun v : ℂ => k₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₂ * (v ^ 2 * (starRingEnd ℂ v) ^ 0 * disc v)) := s2.add i3
  have s4 : Integrable (fun v : ℂ => k₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₂ * (v ^ 2 * (starRingEnd ℂ v) ^ 0 * disc v)
      + m₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 1 * disc v)) := s3.add i4
  have s5 : Integrable (fun v : ℂ => k₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 0 * disc v)
      + k₂ * (v ^ 2 * (starRingEnd ℂ v) ^ 0 * disc v)
      + m₀ * (v ^ 0 * (starRingEnd ℂ v) ^ 1 * disc v)
      + m₁ * (v ^ 1 * (starRingEnd ℂ v) ^ 1 * disc v)) := s4.add i5
  rw [MeasureTheory.integral_add s5 i6, MeasureTheory.integral_add s4 i5,
    MeasureTheory.integral_add s3 i4, MeasureTheory.integral_add s2 i3,
    MeasureTheory.integral_add i1 i2,
    integral_term_disc, integral_term_disc, integral_term_disc,
    integral_term_disc, integral_term_disc, integral_term_disc]
  norm_num
  ring

/-- **The first moment of the exceptional cubic on a unit disc centred at a real point.**
It is `π (c + p)² (c − p)`, so it vanishes at both centres `c = ±p` of the lens' circular
arcs — §3.3's "both discs have zero first moment". -/
theorem disc_integral_excCubic (p c : ℝ) :
    ∫ z in ball (c : ℂ) 1, excCubic p z
      = (Real.pi : ℂ) * ((c : ℂ) + (p : ℂ)) ^ 2 * ((c : ℂ) - (p : ℂ)) := by
  have htr : ∫ z in ball (c : ℂ) 1, excCubic p z
      = ∫ v : ℂ, excCubic p ((c : ℂ) + v) * disc v := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball,
      ← MeasureTheory.integral_add_left_eq_self
        (fun z => (ball (c : ℂ) 1).indicator (excCubic p) z) (c : ℂ)]
    congr 1
    funext v
    by_cases hv : v ∈ ball (0 : ℂ) 1
    · have hmem : (c : ℂ) + v ∈ ball (c : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using mem_ball_zero_iff.1 hv
      rw [Set.indicator_of_mem hmem, disc, Set.indicator_of_mem hv, mul_one]
    · have hmem : (c : ℂ) + v ∉ ball (c : ℂ) 1 := by
        intro h
        exact hv (mem_ball_zero_iff.2 (by simpa [Metric.mem_ball, dist_eq_norm] using h))
      rw [Set.indicator_of_notMem hmem, disc, Set.indicator_of_notMem hv, mul_zero]
  have hpt : ∀ v : ℂ, excCubic p ((c : ℂ) + v)
      = ((((c : ℂ) + p) ^ 2 * ((c : ℂ) - p) - ((c : ℂ) + p))
          + (2 * ((c : ℂ) + p) * ((c : ℂ) - p) - 1) * v + ((c : ℂ) - p) * v ^ 2
        + (((c : ℂ) + p) ^ 2 + (2 * ((c : ℂ) + p)) * v + 1 * v ^ 2) * (starRingEnd ℂ) v) := by
    intro v
    have hcj : (starRingEnd ℂ) ((c : ℂ) + v) = (c : ℂ) + (starRingEnd ℂ) v := by
      simp [Complex.conj_ofReal]
    rw [excCubic, hcj]
    ring
  rw [htr]
  simp_rw [hpt]
  rw [integral_disc_cubic]
  ring

/-! ### The contradiction of §3.3 -/

/-- **The lens value is not a multiple of the sum of the two disc values.**

§3.3 of `cubic_traces_dec18.md` reaches, for the one cubic its arithmetic does not exclude, the
identity `H_L = (θ/π)(H_{D₁} + H_{D₂})` of its equation (2) — valid as soon as `H_L` is
algebraic.  Comparing the coefficients of `s⁻²` turns that into a statement about first moments.
Here the two disc moments vanish while the lens moment does not, for *every* constant in place
of `θ/π`; so equation (2) fails for this cubic, and `H_{L,f}` is not algebraic. -/
theorem lens_ne_disc_combination {p b : ℝ} (hp : 0 < p) (hb0 : 0 < b) (hb1 : b < 1)
    (hpb : b ^ 2 = 1 - 4 * p ^ 2) (lam : ℂ) :
    ∫ z in lensSet p b, excCubic p z
      ≠ lam * ((∫ z in ball ((p : ℝ) : ℂ) 1, excCubic p z)
          + ∫ z in ball ((-p : ℝ) : ℂ) 1, excCubic p z) := by
  rw [disc_integral_excCubic p p, disc_integral_excCubic p (-p)]
  have hzero : (Real.pi : ℂ) * (((p : ℝ) : ℂ) + ((p : ℝ) : ℂ)) ^ 2
        * (((p : ℝ) : ℂ) - ((p : ℝ) : ℂ))
      + (Real.pi : ℂ) * ((((-p : ℝ)) : ℂ) + ((p : ℝ) : ℂ)) ^ 2
        * ((((-p : ℝ)) : ℂ) - ((p : ℝ) : ℂ)) = 0 := by
    push_cast
    ring
  rw [hzero, mul_zero, lens_integral_excCubic hp hb0 hb1 hpb]
  intro h
  have hr := Complex.ofReal_eq_zero.1 h
  have h1 : (0 : ℝ) < p ^ 2 := pow_pos hp 2
  have h2 : (0 : ℝ) < 1 + 3 * p ^ 2 := by nlinarith
  nlinarith [mul_pos (mul_pos h1 hb0) h2]



/-! ### Green's formula on the lens

Proposition `branch` of `notes/shape/structure.tex` opens with Green's formula on the boundary
arcs of a bounded semialgebraic domain.  For a *concrete* domain presented as a region between
two graphs, no semialgebraic Stokes theorem is needed: Fubini plus the fundamental theorem of
calculus on each horizontal slice give the identity outright, and the two horizontal segments of
the lens drop out because `dy` vanishes on them.  `green_lens` is that statement.  (The same
works in the vertical direction, where the lens is again a region between graphs, the half-height
at abscissa `x` being `min b (√(1 - (|x| + p)²))`; there the two horizontal segments are what the
`min` contributes.) -/

theorem halfWidth_nonneg {p b : ℝ} (hp : 0 < p) (hpb : b ^ 2 = 1 - 4 * p ^ 2)
    {y : ℝ} (hy : y ∈ Ioo (-b) b) : 0 ≤ halfWidth p y := by
  have hy2 : y ^ 2 < b ^ 2 := by
    have h1 := hy.1; have h2 := hy.2; nlinarith
  have h1 : Real.sqrt (p ^ 2) ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq hp.le] at h1
  simp only [halfWidth]; linarith

/-- **Green's formula on the stadium-lens, horizontal direction.**  If `Fx` is the `x`-derivative
of `F` then the area integral of `Fx` over the lens is the integral of `F` over the two circular
boundary arcs — Fubini and the fundamental theorem of calculus, with no Stokes theorem for
semialgebraic chains. -/
theorem green_lens {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 1)
    (hw : ∀ y ∈ Ioo (-b) b, 0 ≤ halfWidth p y) {F Fx : ℝ → ℝ → ℂ}
    (hder : ∀ x y : ℝ, HasDerivAt (fun t => F t y) (Fx x y) x)
    (hcont : Continuous fun q : ℝ × ℝ => Fx q.1 q.2) :
    ∫ z in lensSet p b, Fx z.re z.im
      = ∫ y in Ioo (-b) b, (F (halfWidth p y) y - F (-(halfWidth p y)) y) := by
  have hg : Continuous fun z : ℂ => Fx z.re z.im :=
    hcont.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  rw [setIntegral_lensSet hp hb hg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hc : (0 : ℝ) ≤ halfWidth p y := hw y hy
  have hcont' : ContinuousOn (fun x : ℝ => Fx x y)
      (Set.uIcc (-(halfWidth p y)) (halfWidth p y)) :=
    (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => F t y) (f' := fun x => Fx x y)
    (a := -(halfWidth p y)) (b := halfWidth p y)
    (fun x _ => hder x y) hcont'.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by linarith : -(halfWidth p y) ≤ halfWidth p y),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
  exact hFTC

/-! ### The survey's lens -/

theorem sqrt_three_half_lt_one : Real.sqrt 3 / 2 < 1 := by
  have h : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem sqrt_three_half_sq : (Real.sqrt 3 / 2) ^ 2 = 1 - 4 * (1 / 4 : ℝ) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- **Survey Claim 8.2, the lens half, final step.**  On the survey's lens
`L = {|y| < √3/2, |x| < √(1-y²) - 1/4}` — the case `θ = π/3`, `p = 1/4` — the first moment of
the exceptional cubic is `-19√3/256 ≠ 0`, while on each of the two unit discs through its
circular arcs it is `0`. -/
theorem survey_lens_integral_excCubic :
    ∫ z in SemialgMoments.lens, excCubic (1 / 4) z
      = ((-(8 / 3) * (1 / 4 : ℝ) ^ 2 * (Real.sqrt 3 / 2)
          * (1 + 3 * (1 / 4 : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [lens_eq_lensSet]
  exact lens_integral_excCubic (by norm_num) (by positivity) sqrt_three_half_lt_one
    sqrt_three_half_sq

theorem survey_lens_ne_disc_combination (lam : ℂ) :
    ∫ z in SemialgMoments.lens, excCubic (1 / 4) z
      ≠ lam * ((∫ z in ball ((1 / 4 : ℝ) : ℂ) 1, excCubic (1 / 4) z)
          + ∫ z in ball ((-(1 / 4) : ℝ) : ℂ) 1, excCubic (1 / 4) z) := by
  rw [lens_eq_lensSet]
  exact lens_ne_disc_combination (by norm_num) (by positivity) sqrt_three_half_lt_one
    sqrt_three_half_sq lam


/-! ### The area of the lens: a cross-check against the survey

The survey (§8, before Claim 8.2) records `|L| = 2π/3` for its lens by direct integration.  That
value is recovered here from the same Fubini machinery, through Green's formula with `F = x`,
and is an independent check on `lensSet`, `setIntegral_lensSet` and `green_lens`. -/

/-- The primitive of `√(1 - y²)`. -/
def Gprim (t : ℝ) : ℝ := (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t) / 2

theorem hasDerivAt_Gprim {y : ℝ} (hy : y ^ 2 < 1) :
    HasDerivAt Gprim (Real.sqrt (1 - y ^ 2)) y := by
  have hw : (0 : ℝ) < 1 - y ^ 2 := by linarith
  have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hw.le
  have hspos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 hw
  have hne : Real.sqrt (1 - y ^ 2) ≠ 0 := hspos.ne'
  have hy1 : y ≠ 1 := by intro h; rw [h] at hy; norm_num at hy
  have hy2 : y ≠ -1 := by intro h; rw [h] at hy; norm_num at hy
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_sub 1)
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (1 / (2 * Real.sqrt (1 - y ^ 2)) * (-(2 * y))) y :=
    (Real.hasDerivAt_sqrt hw.ne').comp y hu
  have hsimp : (1 : ℝ) / (2 * Real.sqrt (1 - y ^ 2)) * (-(2 * y))
      = -y / Real.sqrt (1 - y ^ 2) := by field_simp
  rw [hsimp] at hs
  have hprod := (hasDerivAt_id y).mul hs
  have ha : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - y ^ 2)) y :=
    Real.hasDerivAt_arcsin hy2 hy1
  have hsum := (hprod.add ha).div_const 2
  have hval : (1 * Real.sqrt (1 - y ^ 2) + y * (-y / Real.sqrt (1 - y ^ 2))
      + 1 / Real.sqrt (1 - y ^ 2)) / 2 = Real.sqrt (1 - y ^ 2) := by
    field_simp
    linear_combination -hsq
  have hGe : Gprim = fun t : ℝ => (id t * Real.sqrt (1 - t ^ 2) + Real.arcsin t) / 2 := by
    funext t; simp [Gprim]
  rw [hGe, ← hval]
  exact hsum

theorem integral_sqrt_one_sub_sq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∫ y in Ioo (-b) b, Real.sqrt (1 - y ^ 2)
      = b * Real.sqrt (1 - b ^ 2) + Real.arcsin b := by
  have hmem : ∀ y ∈ Set.uIcc (-b) b, y ^ 2 < 1 := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : -1 < y := by have := hy.1; linarith
    have h2 : y < 1 := by have := hy.2; linarith
    nlinarith
  have hcont : ContinuousOn (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (Set.uIcc (-b) b) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Gprim) (f' := fun y : ℝ => Real.sqrt (1 - y ^ 2)) (a := -b) (b := b)
    (fun y hy => hasDerivAt_Gprim (hmem y hy)) hcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by linarith : (-b : ℝ) ≤ b),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  simp only [Gprim, Real.arcsin_neg]
  rw [show (-b) ^ 2 = b ^ 2 by ring]
  ring

/-- **The area of the stadium-lens.**  `|L| = 2(b√(1-b²) + arcsin b) - 4pb`; for `b = sin θ`,
`p = (cos θ)/2` this is `2θ`. -/
theorem lens_area {p b : ℝ} (hp : 0 ≤ p) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hw : ∀ y ∈ Ioo (-b) b, 0 ≤ halfWidth p y) :
    ∫ _z in lensSet p b, (1 : ℂ)
      = ((2 * (b * Real.sqrt (1 - b ^ 2) + Real.arcsin b) - 4 * p * b : ℝ) : ℂ) := by
  have hgreen := green_lens hp (by linarith) hw
    (F := fun x _ => (x : ℂ)) (Fx := fun _ _ => (1 : ℂ))
    (fun x _ => by simpa using (hasDerivAt_id x).ofReal_comp)
    continuous_const
  rw [hgreen]
  have hpt : ∀ y ∈ Ioo (-b) b,
      ((halfWidth p y : ℝ) : ℂ) - ((-(halfWidth p y) : ℝ) : ℂ)
        = ((2 * Real.sqrt (1 - y ^ 2) - 2 * p : ℝ) : ℂ) := by
    intro y _
    simp only [halfWidth]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt,
    show (∫ y in Ioo (-b) b, ((2 * Real.sqrt (1 - y ^ 2) - 2 * p : ℝ) : ℂ))
      = ((∫ y in Ioo (-b) b, (2 * Real.sqrt (1 - y ^ 2) - 2 * p : ℝ) : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_inj]
  have hint1 : IntegrableOn (fun y : ℝ => 2 * Real.sqrt (1 - y ^ 2)) (Ioo (-b) b) volume :=
    integrableOn_Ioo_of_continuous (by fun_prop) _ _
  have hint2 : IntegrableOn
      (fun y : ℝ => 0 * y ^ 3 + 0 * y ^ 2 + 0 * y + -(2 * p)) (Ioo (-b) b) volume :=
    integrableOn_Ioo_of_continuous (by fun_prop) _ _
  have hsplit : ∀ y : ℝ, (2 * Real.sqrt (1 - y ^ 2) - 2 * p : ℝ)
      = 2 * Real.sqrt (1 - y ^ 2) + (0 * y ^ 3 + 0 * y ^ 2 + 0 * y + -(2 * p)) :=
    fun y => by ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    integral_sqrt_one_sub_sq hb0 hb1, integral_cubic_symm 0 0 0 (-(2 * p)) hb0]
  ring

/-- **`|L| = 2π/3` for the survey's lens**, the value the survey states. -/
theorem survey_lens_area : ∫ _z in SemialgMoments.lens, (1 : ℂ)
    = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
  rw [lens_eq_lensSet]
  have harc : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
    rw [← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsq : Real.sqrt (1 - (Real.sqrt 3 / 2) ^ 2) = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      show (1 : ℝ) - 3 / 2 ^ 2 = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [lens_area (by norm_num) (by positivity) sqrt_three_half_lt_one
    (fun y hy => halfWidth_nonneg (by norm_num) sqrt_three_half_sq hy), hsq, harc]
  rw [Complex.ofReal_inj]
  ring

end SemialgMoments.Lens

end
end
