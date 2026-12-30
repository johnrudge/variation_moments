module

public import SemialgMoments.Families.NilsCurve
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Local monodromy on functions of the logarithmic coordinate

In the logarithmic coordinate `w` of a chart at a puncture (`t = p + e^w`), the local monodromy
is the translation `w ↦ w + 2πi`. A function `u` is `ShiftPoly e d c u` if, for `Re w < c`, the
values `u (w + 2πi e k)`, `k ∈ ℕ`, are a polynomial of degree at most `d` in `k`. Then
`(T^e - 1)^{d+1} u = 0`, written out as the finite difference `kSum` (`ShiftPoly.kill`).

* `shiftPoly_of_curve`: the degree-tracking form of `nils_of_curve`. A function analytic on a
  half plane with a convergent expansion of degree `≤ J` in `log r` along the curve
  `w = log (r/(1 - a r))` is `ShiftPoly e J`.
* `convExp_trunc`: drop the identically vanishing top coefficients of a convergent expansion.
* `kill_of_family`: a common `e` for a finite family, and the identity on the whole half plane.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Metric Set Polynomial
open SemialgMoments.ThmE.Analytic SemialgMoments.ArithVar

namespace SemialgMoments.MG

/-- The local monodromy step `2πi e` in the logarithmic coordinate. -/
def tp (e : ℕ) : ℂ := 2 * (Real.pi : ℂ) * I * e

/-- The values `u (w + 2πi e k)` are polynomial in `k` of degree `≤ d`, for `Re w < c`. -/
def ShiftPoly (e d : ℕ) (c : ℝ) (u : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, w.re < c → ∃ Q : ℂ[X], Q.natDegree ≤ d ∧ ∀ k : ℕ, u (w + tp e * k) = Q.eval (k : ℂ)

/-- `((T^e - 1)^{d+1} u)(w)`. -/
def kSum (e d : ℕ) (u : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 2), ((-1 : ℂ) ^ (d + 1 - k) * ((d + 1).choose k : ℂ)) * u (w + tp e * k)

theorem re_add_tp (e : ℕ) (w : ℂ) (k : ℕ) : (w + tp e * k).re = w.re := by
  simp [tp]

theorem ShiftPoly.kill {e d : ℕ} {c : ℝ} {u : ℂ → ℂ} (h : ShiftPoly e d c u) {w : ℂ}
    (hw : w.re < c) : kSum e d u w = 0 := by
  obtain ⟨Q, hQ, hQu⟩ := h w hw
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := Q) (n := d + 1) (Nat.lt_succ_of_le hQ)) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h0
  rw [kSum]
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hQu k, zsmul_eq_mul]
  simp

theorem ShiftPoly.mono_c {e d : ℕ} {c c' : ℝ} {u : ℂ → ℂ} (h : ShiftPoly e d c u) (hc : c' ≤ c) :
    ShiftPoly e d c' u := fun w hw => h w (lt_of_lt_of_le hw hc)

theorem ShiftPoly.mono_d {e d d' : ℕ} {c : ℝ} {u : ℂ → ℂ} (h : ShiftPoly e d c u) (hd : d ≤ d') :
    ShiftPoly e d' c u := fun w hw => by
  obtain ⟨Q, hQ, hQu⟩ := h w hw
  exact ⟨Q, hQ.trans hd, hQu⟩

theorem ShiftPoly.dvd {e E d : ℕ} {c : ℝ} {u : ℂ → ℂ} (h : ShiftPoly e d c u) (hE : e ∣ E) :
    ShiftPoly E d c u := fun w hw => by
  obtain ⟨m, rfl⟩ := hE
  obtain ⟨Q, hQ, hQu⟩ := h w hw
  refine ⟨Q.comp (C (m : ℂ) * X), ?_, fun k => ?_⟩
  · refine (natDegree_comp_le).trans ?_
    calc Q.natDegree * (C (m : ℂ) * X).natDegree ≤ d * 1 :=
          Nat.mul_le_mul hQ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = d := mul_one d
  · simp only [eval_comp, eval_mul, eval_C, eval_X]
    rw [show (m : ℂ) * k = ((m * k : ℕ) : ℂ) by push_cast; ring, ← hQu]
    congr 1; simp only [tp]; push_cast; ring

theorem ShiftPoly.add {e d : ℕ} {c : ℝ} {u v : ℂ → ℂ} (hu : ShiftPoly e d c u)
    (hv : ShiftPoly e d c v) : ShiftPoly e d c (fun w => u w + v w) := fun w hw => by
  obtain ⟨Q, hQ, hQu⟩ := hu w hw
  obtain ⟨R, hR, hRv⟩ := hv w hw
  exact ⟨Q + R, (natDegree_add_le _ _).trans (max_le hQ hR), fun k => by
    dsimp only; rw [eval_add, hQu, hRv]⟩

theorem ShiftPoly.const_mul {e d : ℕ} {c : ℝ} {u : ℂ → ℂ} (hu : ShiftPoly e d c u) (a : ℂ) :
    ShiftPoly e d c (fun w => a * u w) := fun w hw => by
  obtain ⟨Q, hQ, hQu⟩ := hu w hw
  exact ⟨C a * Q, (natDegree_C_mul_le _ _).trans hQ, fun k => by dsimp only; rw [eval_mul, eval_C, hQu]⟩

theorem ShiftPoly.zero (e d : ℕ) (c : ℝ) : ShiftPoly e d c (fun _ => 0) := fun w _ =>
  ⟨0, by simp, fun k => by simp⟩

theorem ShiftPoly.congr {e d : ℕ} {c : ℝ} {u v : ℂ → ℂ} (hu : ShiftPoly e d c u)
    (h : ∀ w : ℂ, w.re < c → u w = v w) : ShiftPoly e d c v := fun w hw => by
  obtain ⟨Q, hQ, hQu⟩ := hu w hw
  exact ⟨Q, hQ, fun k => by rw [← h _ (by rw [re_add_tp]; exact hw), hQu]⟩

theorem ShiftPoly.sum {ι : Type*} (s : Finset ι) {e d : ℕ} {c : ℝ} {u : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, ShiftPoly e d c (u i)) : ShiftPoly e d c (fun w => ∑ i ∈ s, u i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ShiftPoly.zero e d c
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine this.congr fun w _ => ?_
    rw [Finset.sum_insert hi]

/-! ### The finite difference on the whole half plane -/

theorem analyticOnNhd_kSum {e d : ℕ} {c : ℝ} {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u {w | w.re < c}) : AnalyticOnNhd ℂ (kSum e d u) {w | w.re < c} := by
  intro w hw
  refine Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun k _ => analyticAt_const.mul ?_
  have h1 : (w + tp e * k) ∈ {w : ℂ | w.re < c} := by
    show (w + tp e * k).re < c; rw [re_add_tp]; exact hw
  exact AnalyticAt.comp (g := u) (f := fun w => w + tp e * k) (hu _ h1)
    (analyticAt_id.add analyticAt_const)

/-- A `ShiftPoly` identity on a smaller half plane extends to the half plane of analyticity. -/
theorem kill_extend {e d : ℕ} {c c' : ℝ} {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u {w | w.re < c})
    (h : ShiftPoly e d c' u) : ∀ w : ℂ, w.re < c → kSum e d u w = 0 := by
  set c₀ : ℝ := min c c' - 1 with hc₀
  have hc₀c : c₀ < c := by have := min_le_left c c'; linarith
  have hD : IsPreconnected {w : ℂ | w.re < c} := (convex_halfSpace_re_lt c).isPreconnected
  have hev : kSum e d u =ᶠ[𝓝 (c₀ : ℂ)] 0 := by
    have hopen : IsOpen {w : ℂ | w.re < min c c'} := isOpen_lt Complex.continuous_re continuous_const
    have hmem : (c₀ : ℂ) ∈ {w : ℂ | w.re < min c c'} := by
      show ((c₀ : ℂ)).re < min c c'; simp only [ofReal_re]; linarith
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact h.kill (lt_of_lt_of_le hw (min_le_right _ _))
  have hmem : (c₀ : ℂ) ∈ {w : ℂ | w.re < c} := by show ((c₀ : ℂ)).re < c; simpa using hc₀c
  intro w hw
  exact (analyticOnNhd_kSum hu).eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hmem hev hw

/-- **A common exponent for a finite family.** If each `u i` is analytic on `Re w < c` and is
`ShiftPoly (e i) d (c' i)`, then for `E = ∏ e i` every linear combination is killed by
`(T^E - 1)^{d+1}` on the whole half plane. -/
theorem kill_of_family {ι : Type*} (s : Finset ι) {d : ℕ} {c : ℝ} {u : ι → ℂ → ℂ}
    (hu : ∀ i ∈ s, AnalyticOnNhd ℂ (u i) {w | w.re < c}) (e : ι → ℕ) (c' : ι → ℝ)
    (h : ∀ i ∈ s, ShiftPoly (e i) d (c' i) (u i)) (a : ι → ℂ) :
    ∀ w : ℂ, w.re < c → kSum (∏ i ∈ s, e i) d (fun z => ∑ i ∈ s, a i * u i z) w = 0 := by
  set c₀ : ℝ := -∑ i ∈ s, |c' i| with hc₀
  have hc₀i : ∀ i ∈ s, c₀ ≤ c' i := by
    intro i hi
    have h1 : |c' i| ≤ ∑ j ∈ s, |c' j| :=
      Finset.single_le_sum (f := fun j => |c' j|) (fun j _ => abs_nonneg _) hi
    have h2 := neg_abs_le (c' i)
    linarith
  have hS : ShiftPoly (∏ i ∈ s, e i) d c₀ (fun z => ∑ i ∈ s, a i * u i z) :=
    ShiftPoly.sum s fun i hi =>
      (((h i hi).mono_c (hc₀i i hi)).dvd (Finset.dvd_prod_of_mem e hi)).const_mul (a i)
  have hA : AnalyticOnNhd ℂ (fun z => ∑ i ∈ s, a i * u i z) {w | w.re < c} := fun w hw =>
    Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun i hi => analyticAt_const.mul (hu i hi w hw)
  exact kill_extend hA hS

/-- `kill_of_family` for any common multiple `E` of the exponents. -/
theorem kill_of_family' {ι : Type*} (s : Finset ι) {d : ℕ} {c : ℝ} {u : ι → ℂ → ℂ}
    (hu : ∀ i ∈ s, AnalyticOnNhd ℂ (u i) {w | w.re < c}) (e : ι → ℕ) (c' : ι → ℝ)
    (h : ∀ i ∈ s, ShiftPoly (e i) d (c' i) (u i)) {E : ℕ} (hE : ∀ i ∈ s, e i ∣ E) (a : ι → ℂ) :
    ∀ w : ℂ, w.re < c → kSum E d (fun z => ∑ i ∈ s, a i * u i z) w = 0 := by
  set c₀ : ℝ := -∑ i ∈ s, |c' i| with hc₀
  have hc₀i : ∀ i ∈ s, c₀ ≤ c' i := by
    intro i hi
    have h1 : |c' i| ≤ ∑ j ∈ s, |c' j| :=
      Finset.single_le_sum (f := fun j => |c' j|) (fun j _ => abs_nonneg _) hi
    have h2 := neg_abs_le (c' i)
    linarith
  have hS : ShiftPoly E d c₀ (fun z => ∑ i ∈ s, a i * u i z) :=
    ShiftPoly.sum s fun i hi => (((h i hi).mono_c (hc₀i i hi)).dvd (hE i hi)).const_mul (a i)
  have hA : AnalyticOnNhd ℂ (fun z => ∑ i ∈ s, a i * u i z) {w | w.re < c} := fun w hw =>
    Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun i hi => analyticAt_const.mul (hu i hi w hw)
  exact kill_extend hA hS

theorem kSum_congr {e d : ℕ} {c : ℝ} {u v : ℂ → ℂ} (h : ∀ z : ℂ, z.re < c → u z = v z) {w : ℂ}
    (hw : w.re < c) : kSum e d u w = kSum e d v w := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h _ (by rw [re_add_tp]; exact hw)]

theorem kSum_add {e d : ℕ} (u v : ℂ → ℂ) (w : ℂ) :
    kSum e d (fun z => u z + v z) w = kSum e d u w + kSum e d v w := by
  simp only [kSum, mul_add, Finset.sum_add_distrib]

theorem kSum_const_mul {e d : ℕ} (a : ℂ) (u : ℂ → ℂ) (w : ℂ) :
    kSum e d (fun z => a * u z) w = a * kSum e d u w := by
  simp only [kSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A `2πi`-periodic function is `ShiftPoly e 0`. -/
theorem shiftPoly_periodic {u : ℂ → ℂ} (h : ∀ w, u (w + 2 * Real.pi * I) = u w) (e : ℕ) (c : ℝ) :
    ShiftPoly e 0 c u := fun w _ => by
  refine ⟨C (u w), by simp, fun k => ?_⟩
  rw [eval_C]
  have : ∀ m : ℕ, u (w + m * (2 * Real.pi * I)) = u w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show w + ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * I) =
        (w + (m : ℂ) * (2 * Real.pi * I)) + 2 * Real.pi * I by push_cast; ring, h, ih]
  rw [show w + tp e * k = w + ((e * k : ℕ) : ℂ) * (2 * Real.pi * I) by simp only [tp]; push_cast; ring,
    this]

/-! ### Truncating a convergent expansion -/

theorem eventually_zero_of_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ m : ℕ, iteratedDeriv m f 0 = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds 0 hr] with z hz
  have hs := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hz
  simp only [h, smul_zero] at hs
  rw [Pi.zero_apply]; exact hs.unique hasSum_zero

theorem convExp_trunc {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hP : ConvExp P e k₀ J g) (d : ℕ)
    (hz : ∀ (k : ℤ) (j : ℕ), j ≤ J → d < j → convCoeff g k₀ k j = 0) :
    ConvExp P e k₀ (min J d) g where
  pos := hP.pos
  an := hP.an
  eq := by
    have hzero : ∀ j ∈ Finset.range (J + 1), d < j → g j =ᶠ[𝓝 0] 0 := by
      intro j hj hdj
      have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine eventually_zero_of_iteratedDeriv (hP.an j) fun m => ?_
      have := hz (k₀ + m) j hjJ hdj
      simp only [convCoeff, le_add_iff_nonneg_right, Nat.cast_nonneg, ite_true,
        add_sub_cancel_left, Int.toNat_natCast] at this
      have hf : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      exact (div_eq_zero_iff.1 this).resolve_right hf
    have hall : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (J + 1), d < j → g j x = 0 := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hdj : d < j
      · filter_upwards [hzero j hj hdj] with x hx _; exact hx
      · exact Eventually.of_forall fun x h => absurd h hdj
    have he : (0 : ℝ) < 1 / (e : ℝ) := by
      have : (0 : ℝ) < e := by exact_mod_cast hP.pos
      positivity
    have htend : Tendsto (fun r : ℝ => ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => r ^ ((1 : ℝ) / (e : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto
        rw [Real.zero_rpow he.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (Complex.continuous_ofReal.tendsto 0).comp h1
      simpa only [Function.comp_def, Complex.ofReal_zero] using this
    filter_upwards [hP.eq, htend.eventually hall] with r hr hg
    rw [hr]
    have hsub : Finset.range (min J d + 1) ⊆ Finset.range (J + 1) :=
      Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))
    rw [← Finset.sum_subset hsub]
    intro j hj hj'
    have hdj : d < j := by
      simp only [Finset.mem_range] at hj hj'
      omega
    rw [hg j hj hdj, mul_zero]

/-- **The degree-tracking form of `nils_of_curve`.** -/
theorem shiftPoly_of_curve {u : ℂ → ℂ} {c : ℝ} (hu : AnalyticOnNhd ℂ u {w | w.re < c}) (a : ℂ)
    {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ} (hP : ConvExp P e k₀ J g)
    (hcurve : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (wc a r) = P r) : ∃ c' : ℝ, ShiftPoly e J c' u := by
  have he := hP.pos
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨ρg, hρg, hg⟩ := exists_unif_radius J
    (P := fun j ρ => AnalyticOnNhd ℂ (g j) (ball 0 ρ))
    (fun j => (hP.an j).exists_ball_analyticOnNhd)
    (fun j ρ ρ' h _ hle => h.mono (ball_subset_ball hle))
  set rad : ℝ := min (min 1 (1 / (2 * (‖a‖ + 1)))) (ρg / 4) with hrad
  have ha1 : 0 < ‖a‖ + 1 := by positivity
  have hrad0 : 0 < rad := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hrad1 : rad ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrada : ‖a‖ * rad < 1 / 2 := by
    have h1 : rad ≤ 1 / (2 * (‖a‖ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    calc ‖a‖ * rad ≤ ‖a‖ * (1 / (2 * (‖a‖ + 1))) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 / 2 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg a]
  have hradg : 2 * rad < ρg := by
    have := min_le_right (min 1 (1 / (2 * (‖a‖ + 1)))) (ρg / 4); linarith
  -- the functions of `q`
  set lam : ℂ → ℂ := fun q => Complex.log (1 + a * q ^ e) with hlam
  set mu : ℂ → ℂ := fun q => cexp (-(lam q) / e) with hmu
  set Nn : ℕ := (-k₀).toNat with hNn
  set m : ℕ := (k₀ + Nn).toNat with hm
  have hkm : (k₀ : ℂ) = (m : ℂ) - Nn := by
    have h1 : ((m : ℤ)) = k₀ + Nn := Int.toNat_of_nonneg (by omega)
    have h2 : (k₀ : ℂ) = ((m : ℤ) : ℂ) - ((Nn : ℤ) : ℂ) := by rw [h1]; push_cast; ring
    rw [h2]; push_cast; ring
  set H : ℕ → ℂ → ℂ := fun j q => q ^ m * cexp (-(k₀ : ℂ) * lam q / e) * g j (q * mu q)
    with hH
  set N : ℂ → ℂ := fun w => ∑ j ∈ Finset.range (J + 1), (w - lam (cexp (w / e))) ^ j *
    (cexp (-((Nn : ℂ) / e) * w) * H j (cexp (w / e))) with hN
  -- small `q`
  have hsmall : ∀ q : ℂ, ‖q‖ < rad → ‖a * q ^ e‖ < 1 / 2 := by
    intro q hq
    have hq1 : ‖q‖ ≤ 1 := by linarith
    have : ‖q ^ e‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hq1 he.ne'
    rw [norm_mul]
    calc ‖a‖ * ‖q ^ e‖ ≤ ‖a‖ * rad :=
          mul_le_mul_of_nonneg_left (this.trans hq.le) (norm_nonneg _)
      _ < 1 / 2 := hrada
  have hslit : ∀ q : ℂ, ‖q‖ < rad → 1 + a * q ^ e ∈ slitPlane := by
    intro q hq
    refine Or.inl ?_
    have h1 : |(a * q ^ e).re| ≤ ‖a * q ^ e‖ := Complex.abs_re_le_norm _
    have h2 := (abs_le.1 h1).1
    have h3 := hsmall q hq
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hlamA : ∀ q : ℂ, ‖q‖ < rad → AnalyticAt ℂ lam q := fun q hq =>
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow e))).clog (hslit q hq)
  have hmuA : ∀ q : ℂ, ‖q‖ < rad → AnalyticAt ℂ mu q := fun q hq =>
    ((hlamA q hq).neg.div_const (c := (e : ℂ))).cexp
  have hmu2 : ∀ q : ℂ, ‖q‖ < rad → ‖mu q‖ ≤ 2 := by
    intro q hq
    have h3 := hsmall q hq
    have hlow : 1 / 2 ≤ ‖1 + a * q ^ e‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(a * q ^ e))
      simp only [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    simp only [hmu, hlam, Complex.norm_exp]
    rw [show (-Complex.log (1 + a * q ^ e) / (e : ℂ)).re =
        -(Real.log ‖1 + a * q ^ e‖) / e by
      rw [Complex.div_natCast_re, Complex.neg_re, Complex.log_re]]
    have hl : -Real.log 2 ≤ Real.log ‖1 + a * q ^ e‖ := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    calc Real.exp (-Real.log ‖1 + a * q ^ e‖ / e) ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ heR]
          nlinarith
      _ = 2 := Real.exp_log (by norm_num)
  have hHA : ∀ j ≤ J, AnalyticOnNhd ℂ (H j) (ball 0 rad) := by
    intro j hj q hq
    rw [mem_ball_zero_iff] at hq
    have hgq : AnalyticAt ℂ (g j) (q * mu q) := by
      apply hg j hj
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖q‖ * ‖mu q‖ ≤ rad * 2 :=
            mul_le_mul hq.le (hmu2 q hq) (norm_nonneg _) hrad0.le
        _ < ρg := by linarith
    exact ((analyticAt_id.pow m).mul
      (((analyticAt_const.mul (hlamA q hq)).div_const (c := (e : ℂ))).cexp)).mul
      (AnalyticAt.comp (g := g j) (f := fun x => x * mu x) hgq (analyticAt_id.mul (hmuA q hq)))
  -- the half plane
  set c' : ℝ := min c (e * Real.log rad) with hc'
  set D : Set ℂ := {w | w.re < c'} with hD
  have hqD : ∀ w ∈ D, ‖cexp (w / e)‖ < rad := fun w hw =>
    norm_q_lt he hrad0 (lt_of_lt_of_le hw (min_le_right _ _))
  have hNA : AnalyticOnNhd ℂ N D := by
    intro w hw
    have hq := hqD w hw
    have hqA : AnalyticAt ℂ (fun w : ℂ => cexp (w / e)) w :=
      (analyticAt_id.div_const (c := (e : ℂ))).cexp
    rw [hN]
    refine Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun j hj => ?_
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact ((analyticAt_id.sub (AnalyticAt.comp (g := lam) (f := fun w : ℂ => cexp (w / e)) (hlamA _ hq) hqA)).pow j).mul
      ((analyticAt_const.mul analyticAt_id).cexp.mul
        (AnalyticAt.comp (g := H j) (f := fun w : ℂ => cexp (w / e)) (hHA j hj' _ (mem_ball_zero_iff.2 hq)) hqA))
  have huD : AnalyticOnNhd ℂ u D := hu.mono fun w (hw : w.re < c') =>
    show w.re < c from lt_of_lt_of_le hw (min_le_left _ _)
  -- `N` on the curve
  have hcurveN : ∀ r : ℝ, 0 < r → ‖a‖ * r < 1 / 2 →
      N (wc a r) = ∑ j ∈ Finset.range (J + 1), ((Real.log r : ℝ) : ℂ) ^ j *
        ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
    intro r hr har
    have h1 := one_sub_ne har hr.le
    set z : ℂ := (r : ℂ) / (1 - a * r) with hz
    have hz0 : z ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h1
    have hexp : cexp (wc a r) = z := Complex.exp_log hz0
    have hqe : cexp (wc a r / e) ^ e = z := by
      rw [← Complex.exp_nat_mul, ← hexp]; congr 1; field_simp
    have hlamv : lam (cexp (wc a r / e)) = Complex.log ((1 - a * r)⁻¹) := by
      simp only [hlam]; rw [hqe]; congr 1; rw [hz]; field_simp; ring
    have hwc : wc a r = (Real.log r : ℂ) + Complex.log ((1 - a * r)⁻¹) := by
      rw [wc, div_eq_mul_inv, Complex.log_ofReal_mul hr (inv_ne_zero h1)]
    have hdiff : wc a r - lam (cexp (wc a r / e)) = (Real.log r : ℂ) := by
      rw [hlamv, hwc]; ring
    have hr1 : ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) = cexp ((Real.log r : ℂ) / e) := by
      rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hrk : ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) =
        cexp ((k₀ : ℂ) * (Real.log r : ℂ) / e) := by
      rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hqmu : cexp (wc a r / e) * mu (cexp (wc a r / e)) = cexp ((Real.log r : ℂ) / e) := by
      simp only [hmu]; rw [← Complex.exp_add, ← hdiff]; congr 1; ring
    have hfac : cexp (-((Nn : ℂ) / e) * wc a r) * (cexp (wc a r / e) ^ m *
        cexp (-(k₀ : ℂ) * lam (cexp (wc a r / e)) / e)) =
          cexp ((k₀ : ℂ) * (Real.log r : ℂ) / e) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← hdiff, hkm]
      congr 1; ring
    rw [hN]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hH]
    rw [hdiff, hr1, hrk, ← hqmu, ← hfac]
    ring
  -- equality along the curve
  have hδ : 0 < min (1 / (2 * (‖a‖ + 1))) (Real.exp c' / 2) :=
    lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖a‖ * r < 1 / 2 ∧ 0 < r ∧ wc a r ∈ D ∧ u (wc a r) = N (wc a r) := by
    filter_upwards [hcurve, hP.eq, Ioo_mem_nhdsGT hδ] with r hr1 hr2 hr3
    obtain ⟨hr, hrδ⟩ := hr3
    have hra : r < 1 / (2 * (‖a‖ + 1)) := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hrc : r < Real.exp c' / 2 := lt_of_lt_of_le hrδ (min_le_right _ _)
    have ha : ‖a‖ * r < 1 / 2 := by
      calc ‖a‖ * r ≤ ‖a‖ * (1 / (2 * (‖a‖ + 1))) := mul_le_mul_of_nonneg_left hra.le (norm_nonneg _)
        _ < 1 / 2 := by
          rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg a]
    have h1 := one_sub_ne ha hr.le
    have hmem : wc a r ∈ D := by
      show (wc a r).re < c'
      have hz0 : (r : ℂ) / (1 - a * r) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h1
      rw [wc, Complex.log_re]
      have hlow : 1 / 2 < ‖1 - a * (r : ℂ)‖ :=
        lt_of_lt_of_le (re_one_sub_pos ha hr.le) (Complex.re_le_norm _)
      have hnz : ‖(r : ℂ) / (1 - a * r)‖ < Real.exp c' := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_iff₀ (by linarith)]
        nlinarith
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 hnz
    refine ⟨ha, hr, hmem, ?_⟩
    rw [hr1, hr2, hcurveN r hr ha]
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hη0 : (0 : ℝ) < η := hη
  set r₀ : ℝ := η / 2 with hr₀def
  have hr₀ : r₀ ∈ Ioo 0 η := ⟨by positivity, by linarith⟩
  obtain ⟨har₀, hr₀p, hz₀D, -⟩ := hηs hr₀
  have hIoo : Ioo 0 η ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀.2
  have hfreq : ∃ᶠ z in 𝓝[≠] (wc a r₀), u z = N z := by
    have h1 : ∀ᶠ r in 𝓝[≠] r₀, u (wc a r) = N (wc a r) :=
      nhdsWithin_le_nhds (Filter.mem_of_superset hIoo fun r hr => (hηs hr).2.2.2)
    have hcont : ContinuousAt (wc a) r₀ := by
      have hs := wc_mem_slit har₀ hr₀p
      have hne := one_sub_ne har₀ hr₀p.le
      have hc1 : ContinuousAt (fun r : ℝ => (r : ℂ) / (1 - a * r)) r₀ :=
        (Complex.continuous_ofReal.continuousAt).div
          (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
          hne
      exact ContinuousAt.comp (f := fun r : ℝ => (r : ℂ) / (1 - a * r)) (continuousAt_clog hs) hc1
    have hinj : ∀ᶠ r in 𝓝[≠] r₀, wc a r ≠ wc a r₀ := by
      filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with r hr hne heq
      obtain ⟨har, hrp, -, -⟩ := hηs hr
      have h1 := one_sub_ne har hrp.le
      have h1' := one_sub_ne har₀ hr₀p.le
      have hz0 : (r : ℂ) / (1 - a * r) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hrp.ne') h1
      have hz0' : (r₀ : ℂ) / (1 - a * r₀) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.2 hr₀p.ne') h1'
      have := congrArg cexp heq
      simp only [wc] at this
      rw [Complex.exp_log hz0, Complex.exp_log hz0', div_eq_div_iff h1 h1'] at this
      have hrr : (r : ℂ) = r₀ := by linear_combination this
      exact hne (Complex.ofReal_injective hrr)
    have htend : Tendsto (wc a) (𝓝[≠] r₀) (𝓝[≠] (wc a r₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, hinj⟩
    exact htend.frequently h1.frequently
  have hDc : IsPreconnected D := (convex_halfSpace_re_lt c').isPreconnected
  have heq := huD.eqOn_of_preconnected_of_frequently_eq hNA hDc hz₀D hfreq
  refine ⟨c', fun w hw => ?_⟩
  have hper : ∀ k : ℕ, cexp ((w + tp e * k) / e) = cexp (w / e) := by
    intro k
    have : (w + tp e * k) / e = w / e + (k : ℂ) * (2 * Real.pi * I) := by
      simp only [tp]; field_simp
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hper2 : ∀ k : ℕ, cexp (-((Nn : ℂ) / e) * (w + tp e * k)) =
      cexp (-((Nn : ℂ) / e) * w) := by
    intro k
    have : -((Nn : ℂ) / e) * (w + tp e * k) =
        -((Nn : ℂ) / e) * w + ((-(Nn * k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [tp]; push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨∑ j ∈ Finset.range (J + 1), (C (w - lam (cexp (w / e))) + C (tp e) * X) ^ j *
    C (cexp (-((Nn : ℂ) / e) * w) * H j (cexp (w / e))), ?_, fun k => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, add_zero]
    refine (natDegree_pow_le).trans ?_
    have h1 : (C (w - lam (cexp (w / e))) + C (tp e) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    calc j * (C (w - lam (cexp (w / e))) + C (tp e) * X).natDegree ≤ j * 1 :=
          Nat.mul_le_mul_left j h1
      _ ≤ J := by rw [mul_one]; exact hj'
  · have hwD : w + tp e * k ∈ D := by show (w + tp e * k).re < c'; rw [re_add_tp]; exact hw
    rw [heq hwD, hN, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, hper, hper2]
    ring

end SemialgMoments.MG
