module

public import SemialgMoments.ThmE.Analytic.NilssonBound
public import SemialgMoments.New.ArithVarDefs

/-!
# Nilsson functions from expansions along a curve

The analytic core of Lemma mg(1). Let `u` be holomorphic on a left half plane of the logarithmic
coordinate `w`, and suppose that along the curve `w(r) = log (r / (1 - a r))`, `r → 0+`, `u`
agrees with a convergent expansion (eqB) `Σ_j (log r)^j r^{k₀/e} g_j(r^{1/e})` (`ConvExp`). Then
`u` is a Nilsson function (`nils_of_curve`).

Indeed, with `q = e^{w/e}`, the function
`N(w) = Σ_j (w - λ(q))^j e^{k₀ (w - λ(q))/e} g_j(q μ(q))`, `λ(q) = log (1 + a q^e)`,
`μ(q) = e^{-λ(q)/e}`, is Nilsson, holomorphic on a left half plane, and equals the expansion on the
curve (where `w - λ(q) = log r` and `q μ(q) = r^{1/e}`). By the identity theorem `u = N`.

For `a = 0` the curve is the real axis `w = log r`; for the chart `t = 1/a + e^w` at the puncture
`t = 1/a` it is the image of the ray `s = a - a² r` of `s = 1/t`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Metric Set
open SemialgMoments.ThmE.Analytic SemialgMoments.ArithVar

namespace SemialgMoments.MG

/-- The curve `w(r) = log (r / (1 - a r))`. -/
def wc (a : ℂ) (r : ℝ) : ℂ := Complex.log ((r : ℂ) / (1 - a * r))

theorem nils_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ} (h : ∀ i ∈ s, Nils (u i)) :
    Nils (fun w => ∑ i ∈ s, u i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Nils.const 0).congr (c := 0) fun w _ => by simp
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact this.congr (c := 0) fun w _ => by simp [Finset.sum_insert hi]

theorem nils_pow {u : ℂ → ℂ} (hu : Nils u) (j : ℕ) : Nils (fun w => u w ^ j) := by
  induction j with
  | zero => exact (Nils.const 1).congr (c := 0) fun w _ => by simp
  | succ j ih => exact (ih.mul hu).congr (c := 0) fun w _ => by simp [pow_succ]

theorem nils_sub {u v : ℂ → ℂ} (hu : Nils u) (hv : Nils v) : Nils (fun w => u w - v w) :=
  (hu.add ((Nils.const (-1)).mul hv)).congr (c := 0) fun w _ => by simp; ring

/-- `e^{-(N/e) w} h(e^{w/e})` is Nilsson for `h` holomorphic at `0`. -/
theorem nils_ramified {e : ℕ} (he : 0 < e) (N : ℕ) {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (ball 0 r)) :
    Nils (fun w => cexp (-((N : ℂ) / e) * w) * h (cexp (w / e))) :=
  ⟨⟨e, he, N, Polynomial.C h, min r 1, lt_min hr one_pos, min_le_right _ _,
    CoeffAn.C (hh.mono (ball_subset_ball (min_le_left _ _))), 0, fun w _ => by rw [ev_C]⟩⟩

theorem exists_unif_radius (J : ℕ) {P : ℕ → ℝ → Prop} (h : ∀ j, ∃ ρ > 0, P j ρ)
    (hmono : ∀ j ρ ρ', P j ρ → 0 < ρ' → ρ' ≤ ρ → P j ρ') : ∃ ρ > 0, ∀ j ≤ J, P j ρ := by
  induction J with
  | zero =>
    obtain ⟨ρ, hρ, h0⟩ := h 0
    refine ⟨ρ, hρ, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact h0
  | succ J ih =>
    obtain ⟨ρ₁, h₁, hP₁⟩ := ih
    obtain ⟨ρ₂, h₂, hP₂⟩ := h (J + 1)
    refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (J + 1) with hj' | hj'
    · exact hmono j _ _ (hP₁ j (by omega)) (lt_min h₁ h₂) (min_le_left _ _)
    · obtain rfl : j = J + 1 := by omega
      exact hmono _ _ _ hP₂ (lt_min h₁ h₂) (min_le_right _ _)

theorem one_sub_ne {a : ℂ} {r : ℝ} (h : ‖a‖ * r < 1 / 2) (hr : 0 ≤ r) : 1 - a * r ≠ 0 := by
  intro h0
  have h1 : a * (r : ℂ) = 1 := (sub_eq_zero.1 h0).symm
  have : ‖a * (r : ℂ)‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at this
  linarith

theorem re_one_sub_pos {a : ℂ} {r : ℝ} (h : ‖a‖ * r < 1 / 2) (hr : 0 ≤ r) :
    1 / 2 < (1 - a * r).re := by
  have h1 : |(a * (r : ℂ)).re| ≤ ‖a * (r : ℂ)‖ := Complex.abs_re_le_norm _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at h1
  have h2 := (abs_le.1 h1).2
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem wc_mem_slit {a : ℂ} {r : ℝ} (h : ‖a‖ * r < 1 / 2) (hr : 0 < r) :
    (r : ℂ) / (1 - a * r) ∈ slitPlane := by
  refine Or.inl ?_
  have hre := re_one_sub_pos h hr.le
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  have hns : 0 < Complex.normSq (1 - a * r) :=
    Complex.normSq_pos.2 (one_sub_ne h hr.le)
  exact mul_pos hr (div_pos (by linarith) hns)

/-- **Nilsson from an expansion along the curve `w = log (r/(1 - a r))`.** -/
theorem nils_of_curve {u : ℂ → ℂ} {c : ℝ} (hu : AnalyticOnNhd ℂ u {w | w.re < c}) (a : ℂ)
    {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ} (hP : ConvExp P e k₀ J g)
    (hcurve : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (wc a r) = P r) : Nils u := by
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
  -- `N` is Nilsson
  have hlamq : AnalyticOnNhd ℂ lam (ball 0 rad) := fun q hq => hlamA q (mem_ball_zero_iff.1 hq)
  have hNils : Nils N := by
    refine nils_sum _ fun j hj => ?_
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : Nils (fun w => lam (cexp (w / e))) :=
      (nils_ramified he 0 hrad0 hlamq).congr (c := 0) fun w _ => by simp
    exact ((nils_pow (nils_sub Nils.id h1) j).mul
      (nils_ramified he Nn hrad0 (hHA j hj'))).congr (c := 0) fun w _ => rfl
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
  exact hNils.congr (c := c') fun w hw => (heq hw).symm

end SemialgMoments.MG
