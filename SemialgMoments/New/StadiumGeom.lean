module

public import SemialgMoments.New.Transform
public import SemialgMoments.New.Semicircle

/-!
# The stadium `S_r`: area and moments (quadrature paper, Theorem `thm:stadium`)

`S_r` (`stadium r`, defined in `New/Transform.lean`) is the set of points at distance `< r` from the
segment `[-cπ, cπ] × {0}`, `c = (1 - r²)/(4r)`.  For `0 < r < 1`:

* `mem_stadium_iff`: `S_r = {|y| < r, |x| < cπ + √(r² - y²)}`;
* `integral_stadium_eq_slab`, `integral_slab`: integrals over `S_r` by vertical slices;
* `integral_stadium_moment`: for rational `r`, `∫_{S_r} x^i y^j` is the finite sum
  `Σ_{l ≤ i+1} coefT r i j l · π^{i+1-l+(l mod 2)}` with rational coefficients `coefT`.
-/

open MeasureTheory Set

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium


theorem mem_stadium_iff {r : ℝ} (hc : 0 ≤ stadiumC r) (z : ℂ) :
    z ∈ stadium r ↔ |z.im| < r ∧ |z.re| < stadiumC r * Real.pi + Real.sqrt (r ^ 2 - z.im ^ 2) := by
  set a := stadiumC r * Real.pi
  have ha : 0 ≤ a := mul_nonneg hc Real.pi_pos.le
  constructor
  · rintro ⟨t, ht, hz⟩
    have h1 : ‖z - (t : ℂ)‖ ^ 2 < r ^ 2 := by
      have := mul_self_lt_mul_self (norm_nonneg _) hz; nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    have h2 : (z.re - t) ^ 2 + z.im ^ 2 < r ^ 2 := by simpa [sq] using h1
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hz
    refine ⟨abs_lt.2 ⟨by nlinarith [sq_nonneg (z.re - t)], by nlinarith [sq_nonneg (z.re - t)]⟩, ?_⟩
    have h3 : |z.re - t| < Real.sqrt (r ^ 2 - z.im ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    calc |z.re| = |(z.re - t) + t| := by ring_nf
      _ ≤ |z.re - t| + |t| := abs_add_le _ _
      _ < _ := by linarith
  · rintro ⟨hy, hx⟩
    have hy2 : z.im ^ 2 < r ^ 2 := by
      have := sq_lt_sq' (abs_lt.1 hy).1 (abs_lt.1 hy).2; nlinarith [sq_abs z.im]
    have hwpos : 0 < Real.sqrt (r ^ 2 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
    set w := Real.sqrt (r ^ 2 - z.im ^ 2) with hw
    have hw2 : w ^ 2 = r ^ 2 - z.im ^ 2 := Real.sq_sqrt (by linarith)
    set t := max (-a) (min a z.re) with htdef
    have hta : |t| ≤ a := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hxt : |z.re - t| < w := by
      rw [abs_lt]
      rcases abs_lt.1 hx with ⟨h1, h2⟩
      constructor
      · by_cases h : z.re ≤ a
        · have : t = max (-a) z.re := by rw [htdef, min_eq_right h]
          rw [this]
          rcases le_total (-a) z.re with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · push Not at h
          have : t = a := by rw [htdef, min_eq_left h.le, max_eq_right (by linarith)]
          rw [this]; linarith
      · by_cases h : z.re ≤ a
        · have : t = max (-a) z.re := by rw [htdef, min_eq_right h]
          rw [this]
          rcases le_total (-a) z.re with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · push Not at h
          have : t = a := by rw [htdef, min_eq_left h.le, max_eq_right (by linarith)]
          rw [this]; linarith
    refine ⟨t, hta, ?_⟩
    have h4 : (z.re - t) ^ 2 < w ^ 2 := by
      have := sq_lt_sq' (abs_lt.1 hxt).1 (abs_lt.1 hxt).2; nlinarith [sq_abs (z.re - t)]
    have h5 : ‖z - (t : ℂ)‖ ^ 2 < r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      nlinarith
    have hr : 0 < r := by
      by_contra h; push Not at h; nlinarith [sq_nonneg z.im, abs_nonneg z.im]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h5

/-- The region `{|y| < r, |x| < a + √(r² - y²)}` in `ℝ × ℝ`. -/
def slab (a r : ℝ) : Set (ℝ × ℝ) := {p | |p.2| < r ∧ |p.1| < a + Real.sqrt (r ^ 2 - p.2 ^ 2)}

theorem continuous_halfWidth (a r : ℝ) : Continuous fun y : ℝ => a + Real.sqrt (r ^ 2 - y ^ 2) :=
  continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))

theorem isOpen_slab (a r : ℝ) : IsOpen (slab a r) :=
  IsOpen.inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    (isOpen_lt (continuous_abs.comp continuous_fst) ((continuous_halfWidth a r).comp continuous_snd))

theorem slab_subset (a r : ℝ) :
    slab a r ⊆ Icc (-(|a| + |r|)) (|a| + |r|) ×ˢ Icc (-|r|) |r| := by
  rintro ⟨x, y⟩ ⟨hy, hx⟩
  have hs : Real.sqrt (r ^ 2 - y ^ 2) ≤ |r| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hr : r ≤ |r| := le_abs_self r
  have ha : a ≤ |a| := le_abs_self a
  refine ⟨⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
    ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩⟩

/-- Integrals over the slab, by vertical slices. -/
theorem integral_slab {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∫ p in slab a r, F p = ∫ y in (-r)..r,
      ∫ x in (-(a + Real.sqrt (r ^ 2 - y ^ 2)))..(a + Real.sqrt (r ^ 2 - y ^ 2)), F (x, y) := by
  have hmeas : MeasurableSet (slab a r) := (isOpen_slab a r).measurableSet
  have hint : Integrable ((slab a r).indicator F) (volume.prod volume) := by
    rw [integrable_indicator_iff hmeas, ← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact
      ((isCompact_Icc).prod isCompact_Icc)).mono_set (slab_subset a r)
  rw [← integral_indicator hmeas, Measure.volume_eq_prod, integral_prod_symm _ hint,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : y ∈ Ioo (-r) r
  · rw [indicator_of_mem hy]
    have hb : 0 ≤ a + Real.sqrt (r ^ 2 - y ^ 2) := add_nonneg ha (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    have hy' : |y| < r := abs_lt.2 hy
    by_cases hx : |x| < a + Real.sqrt (r ^ 2 - y ^ 2)
    · rw [indicator_of_mem (show (x, y) ∈ slab a r from ⟨hy', hx⟩),
        indicator_of_mem (show x ∈ Ioo _ _ from abs_lt.1 hx)]
    · rw [indicator_of_notMem (fun h => hx h.2)]
      exact (indicator_of_notMem (fun h : x ∈ Ioo _ _ => hx (abs_lt.2 h)) _).symm
  · rw [indicator_of_notMem hy]
    have : ∀ x, (slab a r).indicator F (x, y) = 0 := fun x =>
      indicator_of_notMem (fun h => hy (abs_lt.1 h.1)) _
    simp [this]

/-- The stadium is the slab, through `z ↦ (re z, im z)`. -/
theorem integral_stadium_eq_slab {r : ℝ} (hc : 0 ≤ stadiumC r) (F : ℝ × ℝ → ℝ) :
    ∫ z in stadium r, F (z.re, z.im) = ∫ p in slab (stadiumC r * Real.pi) r, F p := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z => F (z.re, z.im)) (stadium r)
  rw [← h]
  have hset : Complex.measurableEquivRealProd.symm ⁻¹' stadium r = slab (stadiumC r * Real.pi) r := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Complex.measurableEquivRealProd_symm_apply]
    rw [mem_stadium_iff hc]
    simp [slab]
  rw [hset]
  rfl


/-- `∫_{-r}^{r} yᵐ √(r² - y²) dy = (r/2)^{m+2} ∫_{-2}^{2} xᵐ √(4 - x²) dx`. -/
theorem integral_pow_sqrt_scale {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∫ y in (-r)..r, y ^ m * Real.sqrt (r ^ 2 - y ^ 2)
      = (r / 2) ^ (m + 2) * ∫ x in (-2 : ℝ)..2, x ^ m * Real.sqrt (4 - x ^ 2) := by
  have hc : r / 2 ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left
    (fun y => y ^ m * Real.sqrt (r ^ 2 - y ^ 2)) (a := -2) (b := 2) hc
  have e1 : r / 2 * -2 = -r := by ring
  have e2 : r / 2 * 2 = r := by ring
  rw [e1, e2] at h
  have h2 : ∀ x : ℝ, (r / 2 * x) ^ m * Real.sqrt (r ^ 2 - (r / 2 * x) ^ 2)
      = (r / 2) ^ (m + 1) * (x ^ m * Real.sqrt (4 - x ^ 2)) := by
    intro x
    have : r ^ 2 - (r / 2 * x) ^ 2 = (r / 2) ^ 2 * (4 - x ^ 2) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_pow]
    ring
  simp only [h2, intervalIntegral.integral_const_mul, smul_eq_mul] at h
  rw [pow_succ] at h
  field_simp at h ⊢
  rw [pow_add]
  linear_combination (-1/4 : ℝ) * h

/-- The moment `∫_{-r}^{r} yᵐ √(r² - y²) dy` is `π` times a rational number when `r` is rational. -/
theorem integral_pow_sqrt_mem (r : ℚ) (hr : 0 < r) (m : ℕ) :
    ∃ q : ℚ, ∫ y in (-(r : ℝ))..r, y ^ m * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) = q * Real.pi := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [integral_pow_sqrt_scale hr' m]
  have hden : ∀ x : ℝ, x ^ m * Real.sqrt (4 - x ^ 2)
      = (2 * Real.pi) * (x ^ m * Semicircle.density x) := by
    intro x; rw [Semicircle.density]; field_simp
  simp only [hden, intervalIntegral.integral_const_mul]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by ring, Semicircle.moment_even]
    refine ⟨(r / 2) ^ (2 * k + 2) * 2 * catalan k, ?_⟩
    push_cast; ring
  · subst hk
    rw [Semicircle.moment_odd]
    exact ⟨0, by simp⟩

/-- Elements of `ℚ · π^e`, closed under sums. -/
theorem exists_rat_sum {ι : Type*} (s : Finset ι) (e : ℕ) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∃ q : ℚ, f i = q * Real.pi ^ e) : ∃ q : ℚ, ∑ i ∈ s, f i = q * Real.pi ^ e := by
  classical
  choose! q hq using h
  exact ⟨∑ i ∈ s, q i, by rw [Rat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl hq⟩

/-- `∫_{-r}^{r} y^j (√(r² - y²))^l dy ∈ ℚ · π^{l mod 2}` for rational `r > 0`. -/
theorem integral_pow_mul_sqrt_pow_mem (r : ℚ) (hr : 0 < r) (j l : ℕ) :
    ∃ q : ℚ, ∫ y in (-(r : ℝ))..r, y ^ j * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ l
      = q * Real.pi ^ (l % 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set k := l / 2
  set e := l % 2
  have hl : l = 2 * k + e := (Nat.div_add_mod l 2).symm
  -- rewrite the integrand on `[-r, r]`
  have hcongr : ∀ y ∈ uIcc (-(r : ℝ)) r, y ^ j * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ l
      = ∑ n ∈ Finset.range (k + 1), ((((r : ℚ) ^ 2) ^ (k - n) * (-1) ^ n * (k.choose n) : ℚ) : ℝ)
          * (y ^ (j + 2 * n) * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ e) := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    have hy2 : 0 ≤ (r : ℝ) ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hexp : ((r : ℝ) ^ 2 - y ^ 2) ^ k = ∑ n ∈ Finset.range (k + 1),
        (-y ^ 2) ^ n * ((r : ℝ) ^ 2) ^ (k - n) * (k.choose n) := by
      rw [show (r : ℝ) ^ 2 - y ^ 2 = -y ^ 2 + (r : ℝ) ^ 2 by ring, add_pow]
    rw [hl, pow_add, pow_mul, Real.sq_sqrt hy2, hexp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum (fun n _ =>
    ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _))]
  refine exists_rat_sum _ _ _ fun n _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have base : ∃ q : ℚ, ∫ y in (-(r : ℝ))..r, y ^ (j + 2 * n) * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ e
      = q * Real.pi ^ e := by
    have he : e = 0 ∨ e = 1 := by omega
    rcases he with he | he
    · rw [he]
      simp only [pow_zero, mul_one]
      rw [integral_pow]
      refine ⟨((r : ℚ) ^ (j + 2 * n + 1) - (-(r : ℚ)) ^ (j + 2 * n + 1)) / (j + 2 * n + 1), ?_⟩
      push_cast; ring
    · rw [he]
      simp only [pow_one]
      exact integral_pow_sqrt_mem r hr _
  obtain ⟨q, hq⟩ := base
  exact ⟨((r : ℚ) ^ 2) ^ (k - n) * (-1) ^ n * (k.choose n) * q, by rw [hq]; push_cast; ring⟩

theorem stadiumC_nonneg {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 ≤ stadiumC r := by
  rw [stadiumC]; have : 0 ≤ 1 - r ^ 2 := by nlinarith
  positivity

/-- The rational number `q` with `∫_{-r}^{r} y^j (√(r² - y²))^l dy = q π^{l mod 2}`. -/
noncomputable def qI (r : ℚ) (j l : ℕ) : ℚ :=
  if hr : 0 < r then Classical.choose (integral_pow_mul_sqrt_pow_mem r hr j l) else 0

theorem qI_spec {r : ℚ} (hr : 0 < r) (j l : ℕ) :
    ∫ y in (-(r : ℝ))..r, y ^ j * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ l
      = qI r j l * Real.pi ^ (l % 2) := by
  simp only [qI, hr, ↓reduceDIte]; exact Classical.choose_spec (integral_pow_mul_sqrt_pow_mem r hr j l)

/-- `(1 - (-1)^{i+1})/(i+1)`, so that `∫_{-b}^{b} x^i dx = κ_i b^{i+1}`. -/
def kappa (i : ℕ) : ℚ := (1 - (-1) ^ (i + 1)) / (i + 1)

theorem kappa_odd {i : ℕ} (hi : Odd i) : kappa i = 0 := by
  rw [kappa, Even.neg_one_pow (by simpa [Nat.even_add_one] using hi)]; simp

theorem integral_pow_symm (b : ℝ) (i : ℕ) : ∫ x in (-b)..b, x ^ i = (kappa i : ℝ) * b ^ (i + 1) := by
  rw [integral_pow, kappa]; push_cast; rw [neg_pow b]; field_simp

/-- The coefficient of the `l`-th term of the moment `∫_{S_r} x^i y^j`. -/
noncomputable def coefT (r : ℚ) (i j l : ℕ) : ℚ :=
  kappa i * (i + 1).choose l * ((1 - r ^ 2) / (4 * r)) ^ (i + 1 - l) * qI r j l

theorem stadiumC_cast (r : ℚ) : stadiumC (r : ℝ) = (((1 - r ^ 2) / (4 * r) : ℚ) : ℝ) := by
  rw [stadiumC]; push_cast; ring

/-- **The moments of the stadium**, as a finite sum. -/
theorem integral_stadium_moment {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (i j : ℕ) :
    ∫ z in stadium (r : ℝ), z.re ^ i * z.im ^ j
      = ∑ l ∈ Finset.range (i + 2), (coefT r i j l : ℝ) * Real.pi ^ (i + 1 - l + l % 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hc := stadiumC_nonneg hr' hr1'
  set a := stadiumC (r : ℝ) * Real.pi with ha
  have ha0 : 0 ≤ a := mul_nonneg hc Real.pi_pos.le
  rw [integral_stadium_eq_slab hc (fun p => p.1 ^ i * p.2 ^ j),
    integral_slab ha0 hr' _ (by fun_prop)]
  have h1 : ∀ y : ℝ, ∫ x in (-(a + Real.sqrt ((r : ℝ) ^ 2 - y ^ 2)))..(a + Real.sqrt ((r : ℝ) ^ 2 - y ^ 2)),
      x ^ i * y ^ j = ∑ l ∈ Finset.range (i + 2),
        ((kappa i * (i + 1).choose l : ℚ) : ℝ) * a ^ (i + 1 - l) *
          (y ^ j * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) ^ l) := by
    intro y
    rw [intervalIntegral.integral_mul_const, integral_pow_symm, add_comm a, add_pow,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum (fun l _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _))]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_const_mul, qI_spec hr, coefT, ha, stadiumC_cast]
  have hl' : l ≤ i + 1 := by have := Finset.mem_range.1 hl; omega
  rw [show i + 1 - l + l % 2 = (i + 1 - l) + l % 2 by rfl, pow_add, mul_pow]
  push_cast; ring

end SemialgMoments.Stadium

end
