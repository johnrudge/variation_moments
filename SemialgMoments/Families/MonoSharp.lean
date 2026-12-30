module

public import SemialgMoments.Families.Mono
public import SemialgMoments.New.FiltVarPolylog

/-!
# Corollary mono: the exponents are sharp

For `M_m = 1/(m+1)^n` (a presentation of dimension `n`, `hasPres_inv_pow`), with
`G(t) = Σ t^m/(m+1)^n = Li_n(t)/t`:

* `sharp_V_inf`: every branch `u` of `G` at `∞`, in the coordinate `t = e^{-w}`, has
  `(T^e - 1)^n u ≠ 0` for every `e > 0`. So the exponent `n + 1` for `V` cannot be lowered.
  The proof runs down the tower `t ∂_t Li_k = Li_{k-1}`, `Li_0 = t/(1 - t)`.
* `sharp_W_zero`: the difference of the branch continued once around `t = 1` and `G` itself is,
  near `0`, `-2πi (log t)^{n-1}/((n-1)! t)`, and `(T^e - 1)^{n-1}` does not kill it. So the
  exponent `n` for `W` cannot be lowered.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial
open SemialgMoments.ArithVar SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic
open SemialgMoments.FiltVar

namespace SemialgMoments.MG

/-- `M_m = 1/(m+1)^n` has a presentation of dimension `n`. -/
theorem hasPres_inv_pow (n : ℕ) : HasPres n (fun m => 1 / ((m : ℂ) + 1) ^ n) := by
  have h := hasPres_lerch_sum (n := n) {((1 : ℚ), n)} (fun _ => 1) (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨by norm_num, le_rfl, ?_⟩
    simpa using one_mem_saSpan 0)
  simpa using h

/-! ### Finite differences and derivatives -/

theorem kSum_eq_fwdDiff (e d : ℕ) (u : ℂ → ℂ) (w : ℂ) :
    kSum e d u w = (fwdDiff (tp e))^[d + 1] u w := by
  rw [fwdDiff_iter_eq_sum_shift, kSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_comm (k : ℂ)]
  push_cast; ring

/-- A half plane `Re w < c` is stable under `w ↦ w + 2πi e`. -/
theorem add_tp_mem {c : ℝ} {w : ℂ} (hw : w ∈ {z : ℂ | z.re < c}) (e : ℕ) :
    w + tp e ∈ {z : ℂ | z.re < c} := by
  show (w + tp e).re < c
  have := re_add_tp e w 1
  simp only [Nat.cast_one, mul_one] at this
  rw [this]; exact hw

theorem fwdDiff_iter_analytic {c : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | z.re < c})
    (e : ℕ) : ∀ k : ℕ, AnalyticOnNhd ℂ ((fwdDiff (tp e))^[k] f) {z | z.re < c}
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    intro w hw
    have h := fwdDiff_iter_analytic hf e k
    exact (AnalyticAt.comp (g := (fwdDiff (tp e))^[k] f) (f := fun z => z + tp e)
      (h _ (add_tp_mem hw e)) (analyticAt_id.add analyticAt_const)).sub (h w hw)

theorem deriv_fwdDiff_iter {c : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | z.re < c})
    (e : ℕ) : ∀ k : ℕ, ∀ w ∈ {z : ℂ | z.re < c},
      deriv ((fwdDiff (tp e))^[k] f) w = (fwdDiff (tp e))^[k] (deriv f) w
  | 0, w, _ => rfl
  | k + 1, w, hw => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hA := fwdDiff_iter_analytic hf e k
    have h1 : DifferentiableAt ℂ (fun z => (fwdDiff (tp e))^[k] f (z + tp e)) w :=
      ((hA _ (add_tp_mem hw e)).differentiableAt).comp w
        (differentiableAt_id.add_const (tp e))
    have h2 : DifferentiableAt ℂ ((fwdDiff (tp e))^[k] f) w := (hA w hw).differentiableAt
    show deriv (fun z => (fwdDiff (tp e))^[k] f (z + tp e) - (fwdDiff (tp e))^[k] f z) w =
      (fwdDiff (tp e))^[k] (deriv f) (w + tp e) - (fwdDiff (tp e))^[k] (deriv f) w
    rw [deriv_fun_sub h1 h2, deriv_comp_add_const, deriv_fwdDiff_iter hf e k _ (add_tp_mem hw e),
      deriv_fwdDiff_iter hf e k w hw]

/-- On a half plane, a function with constant derivative `a` is `a w + b`. -/
theorem affine_of_deriv {c : ℝ} {y : ℂ → ℂ} (hy : AnalyticOnNhd ℂ y {z | z.re < c}) {a : ℂ}
    (h : ∀ w ∈ {z : ℂ | z.re < c}, deriv y w = a) :
    ∃ b : ℂ, ∀ w ∈ {z : ℂ | z.re < c}, y w = a * w + b := by
  have hopen : IsOpen {z : ℂ | z.re < c} := isOpen_lt Complex.continuous_re continuous_const
  have hpc : IsPreconnected {z : ℂ | z.re < c} := (convex_halfSpace_re_lt c).isPreconnected
  set g : ℂ → ℂ := fun w => y w - a * w with hg
  have hgd : DifferentiableOn ℂ g {z | z.re < c} := fun w hw =>
    ((hy w hw).differentiableAt.sub ((differentiableAt_id.const_mul a))).differentiableWithinAt
  have hg' : Set.EqOn (deriv g) 0 {z | z.re < c} := by
    intro w hw
    have h1 := (hy w hw).differentiableAt
    show deriv (fun w => y w - a * w) w = 0
    have h2 : HasDerivAt (fun w => y w - a * w) (deriv y w - a * 1) w :=
      h1.hasDerivAt.sub ((hasDerivAt_id' w).const_mul a)
    rw [h2.deriv, h w hw]; ring
  set w₁ : ℂ := ((c - 1 : ℝ) : ℂ) with hw₁
  have hw₁m : w₁ ∈ {z : ℂ | z.re < c} := by show (w₁).re < c; simp [hw₁]
  refine ⟨g w₁, fun w hw => ?_⟩
  have := hopen.is_const_of_deriv_eq_zero hpc hgd hg' hw hw₁m
  simp only [hg] at this
  linear_combination this

/-! ### The tower `t ∂_t Li_k = Li_{k-1}` along a path -/

theorem isCont_derivT {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ}
    (hF : IsContinuation γ F) : IsContinuation γ (fun s t => t * deriv (F s) t) where
  analyticAt s := analyticAt_id.mul (hF.analyticAt s).deriv
  locally_eq s := (hF.locally_eq s).mono fun _ h => EventuallyEq.rfl.mul h.deriv

theorem polyLi_zero {t : ℂ} (ht : ‖t‖ < 1) : polyLi 0 t = t / (1 - t) := by
  have h := (hasSum_geometric_of_norm_lt_one ht).mul_left t
  have h1 : (1 : ℂ) - t ≠ 0 := by
    intro h0
    have : t = 1 := by linear_combination -h0
    rw [this, norm_one] at ht; exact lt_irrefl _ ht
  rw [polyLi, div_eq_mul_inv, ← h.tsum_eq]
  refine tsum_congr fun m => ?_
  simp [pow_succ, mul_comm]

/-- The tower of continuations `t ∂_t` applied `j` times to `t F`. -/
def tow (F : unitInterval → ℂ → ℂ) : ℕ → unitInterval → ℂ → ℂ
  | 0 => fun s t => t * F s t
  | j + 1 => fun s t => t * deriv (tow F j s) t

theorem tow_cont {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ} (hF : IsContinuation γ F) :
    ∀ j, IsContinuation γ (tow F j)
  | 0 => isContinuation_mul (fun _ => analyticAt_id) hF
  | j + 1 => isCont_derivT (tow_cont hF j)

theorem tow_start {t₀ : ℂ} (ht₀ : ‖t₀‖ < 1) {F : unitInterval → ℂ → ℂ} {n : ℕ}
    (h0 : F 0 =ᶠ[𝓝 t₀] polyG n) : ∀ j, j ≤ n → tow F j 0 =ᶠ[𝓝 t₀] polyLi (n - j)
  | 0, _ => by
    filter_upwards [h0] with t ht
    simp only [tow, ht, Nat.sub_zero, polyLi_eq]
  | j + 1, hj => by
    have hball : ∀ᶠ t in 𝓝 t₀, ‖t‖ < 1 :=
      (continuous_norm.tendsto t₀).eventually (gt_mem_nhds ht₀)
    have hd := (tow_start ht₀ h0 j (Nat.le_of_succ_le hj)).deriv
    filter_upwards [hd, hball] with t ht htb
    have hn : n - j = (n - (j + 1)) + 1 := by omega
    simp only [tow]
    rw [ht, hn, (hasDerivAt_polyLi _ htb).deriv, ← polyLi_eq]

/-! ### Sharpness for `V` at infinity -/

theorem deriv_chartInf (w : ℂ) : deriv chartInf w = -chartInf w := by
  have : chartInf = fun w => cexp (-w) := by
    funext w; simp [chartInf, Complex.exp_neg]
  rw [this]
  have h : HasDerivAt (fun w => cexp (-w)) (cexp (-w) * (-1)) w := ((hasDerivAt_id' w).neg).cexp
  show deriv (fun w => cexp (-w)) w = -cexp (-w)
  rw [h.deriv]; ring

/-- **Corollary mono, sharpness for `V`.** Let `n ≥ 1`, `G = Σ t^m/(m+1)^n`, `F` a continuation
of `G` along a path `δ` from `t₀` (`0 < |t₀| < 1`) to `chartInf w₀` avoiding `0` and `1`, and `u`
analytic on a half plane `Re w < c ≤ 0` with the germ of `F 1 ∘ chartInf` at `w₀`. Then for every
`e > 0`, `(T^e - 1)^n u ≠ 0` at every point of the half plane. -/
theorem sharp_V_inf {n : ℕ} (hn : 1 ≤ n) {t₀ : ℂ} (ht₀ : ‖t₀‖ < 1) {c : ℝ} (hc : c ≤ 0)
    {w₀ : ℂ} (hw₀ : w₀.re < c) (δ : Path t₀ (chartInf w₀)) (hδ1 : ∀ s, δ s ≠ 1)
    {F : unitInterval → ℂ → ℂ} (hF : IsContinuation δ F) (h0 : F 0 =ᶠ[𝓝 t₀] polyG n)
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u {w | w.re < c}) (hue : (F 1 ∘ chartInf) =ᶠ[𝓝 w₀] u)
    {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w.re < c) : kSum e (n - 1) u w ≠ 0 := by
  set H : Set ℂ := {w : ℂ | w.re < c} with hH
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hHc : IsPreconnected H := (convex_halfSpace_re_lt c).isPreconnected
  have hw₀H : w₀ ∈ H := hw₀
  have hexp1 : ∀ z ∈ H, cexp z ≠ 1 := by
    intro z hz h1
    have := congrArg Complex.re (congrArg Complex.log h1)
    rw [Complex.log_re, Complex.log_one, Complex.zero_re, Complex.norm_exp,
      Real.log_exp] at this
    have hz' : z.re < c := hz
    linarith
  -- the functions on the half plane
  let U : ℕ → ℂ → ℂ := fun j => Nat.rec (fun w => (cexp w)⁻¹ * u w)
    (fun _ V w => -deriv V w) j
  have hU0 : U 0 = fun w => (cexp w)⁻¹ * u w := rfl
  have hUs : ∀ j, U (j + 1) = fun w => -deriv (U j) w := fun j => rfl
  have hUA : ∀ j, AnalyticOnNhd ℂ (U j) H := by
    intro j
    induction j with
    | zero => exact fun w hw => (analyticAt_cexp.inv (Complex.exp_ne_zero w)).mul (hu w hw)
    | succ j ih => rw [hUs]; exact ih.deriv.neg
  -- near `w₀`, `U j` is the tower of the branch
  have hδ1' : δ 1 = chartInf w₀ := δ.target
  have hT := tow_cont hF
  have hUloc : ∀ j, U j =ᶠ[𝓝 w₀] (tow F j 1 ∘ chartInf) := by
    intro j
    induction j with
    | zero =>
      filter_upwards [hue] with z hz
      simp only [hU0, Function.comp_apply, tow] at hz ⊢
      rw [← hz]; simp [chartInf]
    | succ j ih =>
      have han : AnalyticAt ℂ (tow F j 1) (chartInf w₀) := by
        rw [← hδ1']; exact (hT j).analyticAt 1
      have hcI : ContinuousAt chartInf w₀ := differentiable_chartInf.continuous.continuousAt
      have hev : ∀ᶠ z in 𝓝 w₀, AnalyticAt ℂ (tow F j 1) (chartInf z) :=
        hcI.eventually han.eventually_analyticAt
      filter_upwards [ih.deriv, hev] with z hz hza
      rw [hUs]
      simp only [Function.comp_apply, tow]
      rw [hz, deriv_comp z hza.differentiableAt (differentiable_chartInf z), deriv_chartInf]
      ring
  -- the bottom of the tower is `t/(1-t)`
  have hbot : Set.EqOn (U n) (fun z => 1 / (cexp z - 1)) H := by
    have hδne : ∀ s, AnalyticAt ℂ (fun t : ℂ => t / (1 - t)) (δ s) := fun s =>
      analyticAt_id.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.2 (hδ1 s).symm)
    have hstart : tow F n 0 =ᶠ[𝓝 (δ 0)] fun t => t / (1 - t) := by
      rw [δ.source]
      have hball : ∀ᶠ t in 𝓝 t₀, ‖t‖ < 1 :=
        (continuous_norm.tendsto t₀).eventually (gt_mem_nhds ht₀)
      filter_upwards [tow_start ht₀ h0 n le_rfl, hball] with t ht htb
      rw [ht, Nat.sub_self, polyLi_zero htb]
    have hend := (hT n).eventuallyEq δ.continuous (Monodromy.isContinuation_const hδne) hstart 1
    rw [hδ1'] at hend
    have hloc : U n =ᶠ[𝓝 w₀] fun z => 1 / (cexp z - 1) := by
      have hcI : ContinuousAt chartInf w₀ := differentiable_chartInf.continuous.continuousAt
      filter_upwards [hUloc n, hcI.eventually hend, hHo.mem_nhds hw₀H] with z hz hz2 hzH
      rw [hz, Function.comp_apply, hz2]
      have h1 := Complex.exp_ne_zero z
      have h2 : cexp z - 1 ≠ 0 := sub_ne_zero.2 (hexp1 z hzH)
      simp only [chartInf]
      field_simp
    have hKA : AnalyticOnNhd ℂ (fun z => 1 / (cexp z - 1)) H := fun z hz =>
      analyticAt_const.div (analyticAt_cexp.sub analyticAt_const) (sub_ne_zero.2 (hexp1 z hz))
    exact (hUA n).eqOn_of_preconnected_of_eventuallyEq hKA hHc hw₀H hloc
  -- the explicit primitive `Y = w - log (1 - e^w)`
  have hHL : ∀ z ∈ H, z ∈ LHP := fun z hz => show z.re < 0 from lt_of_lt_of_le hz hc
  set Y : ℂ → ℂ := fun z => z - Complex.log (1 - cexp z) with hYdef
  have hYd : ∀ z ∈ H, HasDerivAt Y (1 / (1 - cexp z)) z := by
    intro z hz
    have hs := one_sub_exp_mem_slitPlane (hHL z hz)
    have hne := one_sub_exp_ne_zero (hHL z hz)
    have h1 : HasDerivAt (fun z => 1 - cexp z) (-cexp z) z := by
      exact (Complex.hasDerivAt_exp z).const_sub 1
    have h2 := (hasDerivAt_id' z).sub (h1.clog hs)
    convert h2 using 1
    field_simp
    ring
  have hYA : AnalyticOnNhd ℂ Y H := fun z hz =>
    analyticAt_id.sub ((analyticAt_const.sub analyticAt_cexp).clog
      (one_sub_exp_mem_slitPlane (hHL z hz)))
  have hexp_tp : ∀ z : ℂ, ∀ k : ℕ, cexp (z + tp e * k) = cexp z := by
    intro z k
    rw [show z + tp e * k = z + ((e * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [tp]; push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hexp_tp1 : ∀ z : ℂ, cexp (z + tp e) = cexp z := fun z => by
    simpa using hexp_tp z 1
  -- `U (n - 1) = Y + b`
  obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 1 := ⟨n - 1, by omega⟩
  have hbase : ∀ z ∈ H, fwdDiff (tp e) (U m₀) z = tp e := by
    have hd : ∀ z ∈ H, deriv (fun z => U m₀ z - Y z) z = 0 := by
      intro z hz
      have h1 : deriv (U m₀) z = -U (m₀ + 1) z := by rw [hUs]; simp
      rw [deriv_fun_sub (hUA m₀ z hz).differentiableAt (hYd z hz).differentiableAt, h1,
        hbot hz, (hYd z hz).deriv]
      have h2 : cexp z - 1 ≠ 0 := sub_ne_zero.2 (hexp1 z hz)
      have h3 : 1 - cexp z ≠ 0 := fun h => h2 (by linear_combination -h)
      field_simp
      ring
    obtain ⟨b, hb⟩ := affine_of_deriv (fun z hz => (hUA m₀ z hz).sub (hYA z hz)) hd
    intro z hz
    have hz' := add_tp_mem hz e
    have e1 := hb z hz
    have e2 := hb _ hz'
    simp only [zero_mul, zero_add, Pi.sub_apply] at e1 e2
    show U m₀ (z + tp e) - U m₀ z = tp e
    have : U m₀ (z + tp e) - U m₀ z = Y (z + tp e) - Y z := by linear_combination e2 - e1
    rw [this, hYdef]
    simp only [hexp_tp1]
    ring
  -- the descending induction
  have hstep : ∀ m, m ≤ m₀ → ∀ z ∈ H,
      (fwdDiff (tp e))^[m + 1] (U (m₀ - m)) z = (-1) ^ m * tp e ^ (m + 1) := by
    intro m
    induction m with
    | zero => intro _ z hz; simpa using hbase z hz
    | succ m ih =>
      intro hm z hz
      set j := m₀ - (m + 1) with hj
      have hj1 : m₀ - m = j + 1 := by omega
      have hderiv : deriv (U j) = fun w => -U (j + 1) w := by
        funext w; rw [hUs]; simp
      have hy : ∀ w ∈ H, deriv ((fwdDiff (tp e))^[m + 1] (U j)) w =
          -((-1) ^ m * tp e ^ (m + 1)) := by
        intro w hw
        rw [deriv_fwdDiff_iter (hUA j) e (m + 1) w hw, hderiv]
        have hneg : (fun w => -U (j + 1) w) = (-1 : ℂ) • U (j + 1) := by
          funext w; simp
        rw [hneg, fwdDiff_iter_const_smul, Pi.smul_apply, ← hj1, ih (by omega) w hw]
        simp
      obtain ⟨b, hb⟩ := affine_of_deriv (fwdDiff_iter_analytic (hUA j) e (m + 1)) hy
      rw [Function.iterate_succ_apply']
      show (fwdDiff (tp e))^[m + 1] (U j) (z + tp e) - (fwdDiff (tp e))^[m + 1] (U j) z = _
      rw [hb _ (add_tp_mem hz e), hb z hz]
      ring
  -- conclusion
  have hfin := hstep m₀ le_rfl w hw
  rw [Nat.sub_self] at hfin
  have hku : kSum e (m₀ + 1 - 1) u w = cexp w * kSum e (m₀ + 1 - 1) (U 0) w := by
    rw [kSum, kSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hU0]
    simp only [hexp_tp]
    field_simp
  rw [hku, kSum_eq_fwdDiff, Nat.add_sub_cancel, hfin]
  have htp : tp e ≠ 0 := by
    simp only [tp]
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
  exact mul_ne_zero (Complex.exp_ne_zero w) (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ htp))

/-! ### Sharpness for `W` at `0` -/

/-- The `j`-th difference of `κ (w + h k)^j` in `k`. -/
theorem kSum_pow {j : ℕ} (hj : 1 ≤ j) {e : ℕ} (he : 0 < e) (κ w : ℂ) :
    ∑ k ∈ Finset.range (j - 1 + 2), ((-1 : ℂ) ^ (j - 1 + 1 - k) * ((j - 1 + 1).choose k : ℂ)) *
      (κ * (w + tp e * k) ^ j) = κ * (tp e ^ j * (j.factorial : ℂ)) := by
  have htp : tp e ≠ 0 := by
    simp only [tp]
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
  set P : ℂ[X] := (C (tp e) * X + C w) ^ j with hP
  have hdeg : P.natDegree = j := by rw [hP, natDegree_pow, natDegree_linear htp, mul_one]
  have hlc : P.leadingCoeff = tp e ^ j := by rw [hP, leadingCoeff_pow, leadingCoeff_linear htp]
  have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [fwdDiff_iter_eq_sum_shift, hdeg, hlc] at h
  have hj' : j - 1 + 1 = j := by omega
  rw [hj']
  simp only [show j - 1 + 2 = j + 1 by omega]
  rw [show (∑ x ∈ Finset.range (j + 1), (-1 : ℂ) ^ (j - x) * ((j.choose x : ℕ) : ℂ) *
      (κ * (w + tp e * x) ^ j)) = κ * ∑ x ∈ Finset.range (j + 1),
      (-1 : ℂ) ^ (j - x) * ((j.choose x : ℕ) : ℂ) * (w + tp e * x) ^ j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.natCast_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul, hP]
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, zero_add, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- **Corollary mono, sharpness for `W`.** Let `n = j + 1 ≥ 2` and `G = Σ t^m/(m+1)^n`. Let `F`
be a continuation of `G` once around `t = 1` along `circ r`, based at `1 - r`. In the coordinate
`t = e^w` at `0`, let `u₁` carry the germ of `F 1` and `u₂` that of `G`, both at
`w₀ = log (1 - r)`, analytic on a half plane `Re w < c` containing `w₀`. Then `u₁ - u₂ ∈ W`,
and for every `e > 0` its image under `(T^e - 1)^{n-1}` is nonzero at every point. -/
theorem sharp_W_zero {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] polyG (j + 1)) {c : ℝ} (hc : Real.log (1 - r) < c)
    {u₁ u₂ : ℂ → ℂ} (hu₁ : AnalyticOnNhd ℂ u₁ {w | w.re < c})
    (hu₂ : AnalyticOnNhd ℂ u₂ {w | w.re < c})
    (hue₁ : (F 1 ∘ chartAt 0) =ᶠ[𝓝 ((Real.log (1 - r) : ℝ) : ℂ)] u₁)
    (hue₂ : (polyG (j + 1) ∘ chartAt 0) =ᶠ[𝓝 ((Real.log (1 - r) : ℝ) : ℂ)] u₂)
    {e : ℕ} (he : 0 < e) {w : ℂ} (hw : w.re < c) :
    kSum e (j - 1) (fun z => u₁ z - u₂ z) w ≠ 0 := by
  set H : Set ℂ := {w : ℂ | w.re < c} with hH
  set w₀ : ℂ := ((Real.log (1 - r) : ℝ) : ℂ) with hw₀
  have hw₀H : w₀ ∈ H := by show w₀.re < c; simpa [hw₀] using hc
  have hHc : IsPreconnected H := (convex_halfSpace_re_lt c).isPreconnected
  have hr' : (0 : ℝ) < 1 - r := by linarith
  have hch : chartAt 0 w₀ = circ r 1 := by
    rw [circ_one]
    simp only [ThmE.Analytic.chartAt, zero_add, hw₀]
    rw [← Complex.ofReal_exp, Real.exp_log hr']; push_cast; ring
  have h0' : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ 0 * polyG (j + 1) t := by
    simpa using h0
  have hvar := polyG_continuation 0 j hr0 hr1 hF h0'
  set D : ℂ → ℂ := fun z => -(2 * Real.pi * Complex.I) / ((j.factorial : ℂ) * cexp z) * z ^ j
    with hD
  have hfac : ((j.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hDA : AnalyticOnNhd ℂ D H := fun z _ =>
    (analyticAt_const.div (analyticAt_const.mul analyticAt_cexp)
      (mul_ne_zero hfac (Complex.exp_ne_zero z))).mul (analyticAt_id.pow j)
  have hcI : ContinuousAt (chartAt 0) w₀ := (differentiable_chartAt 0).continuous.continuousAt
  have him : ∀ᶠ z in 𝓝 w₀, -Real.pi < z.im ∧ z.im ≤ Real.pi := by
    have hc' : ContinuousAt Complex.im w₀ := Complex.continuous_im.continuousAt
    have h1 : w₀.im = 0 := by simp [hw₀]
    filter_upwards [hc'.eventually (lt_mem_nhds (show -Real.pi < w₀.im by
      rw [h1]; linarith [Real.pi_pos])), hc'.eventually (gt_mem_nhds (show w₀.im < Real.pi by
      rw [h1]; exact Real.pi_pos))] with z h1 h2
    exact ⟨h1, h2.le⟩
  have hloc : (fun z => u₁ z - u₂ z) =ᶠ[𝓝 w₀] D := by
    have hv' := hcI.eventually (hch ▸ hvar)
    filter_upwards [hue₁, hue₂, hv', him] with z h1 h2 h3 h4
    rw [← h1, ← h2]
    simp only [Function.comp_apply] at h3 ⊢
    rw [h3]
    simp only [ThmE.Analytic.chartAt, zero_add, Complex.log_exp h4.1 h4.2, hD, pow_zero, one_mul]
    field_simp
    ring
  have hdA : AnalyticOnNhd ℂ (fun z => u₁ z - u₂ z) H := fun z hz => (hu₁ z hz).sub (hu₂ z hz)
  have hEq : Set.EqOn (fun z => u₁ z - u₂ z) D H :=
    hdA.eqOn_of_preconnected_of_eventuallyEq hDA hHc hw₀H hloc
  rw [kSum_congr (c := c) (v := D) (fun z hz => hEq hz) hw]
  have hexp_tp : ∀ z : ℂ, ∀ k : ℕ, cexp (z + tp e * k) = cexp z := by
    intro z k
    rw [show z + tp e * k = z + ((e * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [tp]; push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  set κ : ℂ := -(2 * Real.pi * Complex.I) / ((j.factorial : ℂ) * cexp w) with hκ
  have hterm : ∀ k : ℕ, D (w + tp e * k) = κ * (w + tp e * k) ^ j := fun k => by
    simp only [hD, hκ, hexp_tp]
  rw [kSum]
  simp only [hterm]
  rw [kSum_pow hj he κ w]
  have htp : tp e ≠ 0 := by
    simp only [tp]
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    refine div_ne_zero (neg_ne_zero.2 ?_) (mul_ne_zero (by exact_mod_cast j.factorial_ne_zero)
      (Complex.exp_ne_zero w))
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact mul_ne_zero hκ0 (mul_ne_zero (pow_ne_zero _ htp) (by exact_mod_cast j.factorial_ne_zero))

/-- **Corollary mono, sharpness for `W` when `n = 1`.** For `G = Σ t^m/(m+1)` the difference
`u₁ - u₂ ∈ W` of `sharp_W_zero` vanishes nowhere; so `(T^e - 1)^0 W = W ≠ 0`. -/
theorem sharp_W_zero_one {j : ℕ} (hj : j = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] polyG (j + 1)) {c : ℝ} (hc : Real.log (1 - r) < c)
    {u₁ u₂ : ℂ → ℂ} (hu₁ : AnalyticOnNhd ℂ u₁ {w | w.re < c})
    (hu₂ : AnalyticOnNhd ℂ u₂ {w | w.re < c})
    (hue₁ : (F 1 ∘ chartAt 0) =ᶠ[𝓝 ((Real.log (1 - r) : ℝ) : ℂ)] u₁)
    (hue₂ : (polyG (j + 1) ∘ chartAt 0) =ᶠ[𝓝 ((Real.log (1 - r) : ℝ) : ℂ)] u₂)
    {w : ℂ} (hw : w.re < c) : u₁ w - u₂ w ≠ 0 := by
  set H : Set ℂ := {w : ℂ | w.re < c} with hH
  set w₀ : ℂ := ((Real.log (1 - r) : ℝ) : ℂ) with hw₀
  have hw₀H : w₀ ∈ H := by show w₀.re < c; simpa [hw₀] using hc
  have hHc : IsPreconnected H := (convex_halfSpace_re_lt c).isPreconnected
  have hr' : (0 : ℝ) < 1 - r := by linarith
  have hch : chartAt 0 w₀ = circ r 1 := by
    rw [circ_one]
    simp only [ThmE.Analytic.chartAt, zero_add, hw₀]
    rw [← Complex.ofReal_exp, Real.exp_log hr']; push_cast; ring
  have h0' : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ 0 * polyG (j + 1) t := by
    simpa using h0
  have hvar := polyG_continuation 0 j hr0 hr1 hF h0'
  set D : ℂ → ℂ := fun z => -(2 * Real.pi * Complex.I) / ((j.factorial : ℂ) * cexp z) * z ^ j
    with hD
  have hfac : ((j.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hDA : AnalyticOnNhd ℂ D H := fun z _ =>
    (analyticAt_const.div (analyticAt_const.mul analyticAt_cexp)
      (mul_ne_zero hfac (Complex.exp_ne_zero z))).mul (analyticAt_id.pow j)
  have hcI : ContinuousAt (chartAt 0) w₀ := (differentiable_chartAt 0).continuous.continuousAt
  have him : ∀ᶠ z in 𝓝 w₀, -Real.pi < z.im ∧ z.im ≤ Real.pi := by
    have hc' : ContinuousAt Complex.im w₀ := Complex.continuous_im.continuousAt
    have h1 : w₀.im = 0 := by simp [hw₀]
    filter_upwards [hc'.eventually (lt_mem_nhds (show -Real.pi < w₀.im by
      rw [h1]; linarith [Real.pi_pos])), hc'.eventually (gt_mem_nhds (show w₀.im < Real.pi by
      rw [h1]; exact Real.pi_pos))] with z h1 h2
    exact ⟨h1, h2.le⟩
  have hloc : (fun z => u₁ z - u₂ z) =ᶠ[𝓝 w₀] D := by
    have hv' := hcI.eventually (hch ▸ hvar)
    filter_upwards [hue₁, hue₂, hv', him] with z h1 h2 h3 h4
    rw [← h1, ← h2]
    simp only [Function.comp_apply] at h3 ⊢
    rw [h3]
    simp only [ThmE.Analytic.chartAt, zero_add, Complex.log_exp h4.1 h4.2, hD, pow_zero, one_mul]
    field_simp
    ring
  have hdA : AnalyticOnNhd ℂ (fun z => u₁ z - u₂ z) H := fun z hz => (hu₁ z hz).sub (hu₂ z hz)
  have hEq : Set.EqOn (fun z => u₁ z - u₂ z) D H :=
    hdA.eqOn_of_preconnected_of_eventuallyEq hDA hHc hw₀H hloc
  have hw' := hEq (show w ∈ H from hw)
  simp only at hw'
  rw [hw', hD, hj]
  refine mul_ne_zero (div_ne_zero (neg_ne_zero.2 ?_) (mul_ne_zero (by simp)
    (Complex.exp_ne_zero w))) (by simp)
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end SemialgMoments.MG
