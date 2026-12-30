module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Theorem C, step 1: Mellin transforms of `t^β (log t)^j` on `(0, ε]`

One-variable facts used for the meromorphic continuation in Theorem C.

* `hasMellin_logPow_Ioc`: `∫_0^1 t^{s-1} (log t)^j dt = (-1)^j j! / s^{j+1}` for `Re s > 0`.
* `differentiable_mellinE`: `E_j(s) = ∫_ε^1 t^{s-1} (log t)^j dt` is entire.
* `hasMellin_term`: for `0 < ε ≤ 1` and `Re (s + β) > 0`, the Mellin transform of
  `1_{(0,ε]} t^β (log t)^j` is `termT ε β j s = (-1)^j j!/(s+β)^{j+1} - E_j(s+β)`.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

/-- `(log t)^j`, as a complex function. -/
def logPow (j : ℕ) (t : ℝ) : ℂ := ((Real.log t : ℝ) : ℂ) ^ j

theorem continuousOn_logPow (j : ℕ) : ContinuousOn (logPow j) (Ioi 0) := by
  unfold logPow
  exact ((continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun t (ht : 0 < t) => ht.ne'))).pow j

/-- `log^j · f = O(t^{-b})` at `0+` if `f = O(t^{-a})`, `a < b`. -/
theorem logPow_mul_isBigO {a : ℝ} {f : ℝ → ℂ} (hf : f =O[𝓝[>] 0] (· ^ (-a))) :
    ∀ (j : ℕ) {b : ℝ}, a < b → (fun t => logPow j t * f t) =O[𝓝[>] 0] (· ^ (-b))
  | 0, b, hab => by
    simp only [logPow, pow_zero, one_mul]
    refine hf.trans (Eventually.isBigO ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  | j + 1, b, hab => by
    have ih := logPow_mul_isBigO hf j (b := (a + b) / 2) (by linarith)
    have := isBigO_rpow_zero_log_smul (show (a + b) / 2 < b by linarith) ih
    refine this.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    simp only [logPow, Complex.real_smul, pow_succ]
    ring

theorem isBigO_atTop_of_eventually_zero {f : ℝ → ℂ} (hf : ∀ᶠ t in atTop, f t = 0) (a : ℝ) :
    f =O[atTop] (· ^ (-a)) :=
  (isBigO_zero (fun t : ℝ => t ^ (-a)) atTop).congr' (hf.mono fun t h => by simp [h])
    EventuallyEq.rfl

theorem indicator_Ioc_eventually_zero (c : ℝ) (g : ℝ → ℂ) :
    ∀ᶠ t in atTop, indicator (Ioc 0 c) g t = 0 := by
  filter_upwards [eventually_gt_atTop c] with t ht
  exact indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _

/-- An indicator of a function continuous on `(0,∞)` is locally integrable there. -/
theorem locallyIntegrableOn_indicator {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) {S : Set ℝ}
    (hS : MeasurableSet S) : LocallyIntegrableOn (indicator S g) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkc
  exact ((hg.mono hk).integrableOn_compact hkc).indicator hS

theorem logPow_zero_fun : logPow 0 = fun _ => 1 := by funext t; simp [logPow]

theorem indicator_Ioc_one_isBigO (c : ℝ) :
    indicator (Ioc 0 c) (fun _ : ℝ => (1 : ℂ)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  refine Eventually.isBigO (Eventually.of_forall fun t => ?_)
  rw [neg_zero, Real.rpow_zero]
  by_cases ht : t ∈ Ioc 0 c
  · simp [indicator_of_mem ht]
  · simp [indicator_of_notMem ht]

theorem indicator_logPow_eq (S : Set ℝ) (j : ℕ) :
    indicator S (logPow j) = fun t => logPow j t * indicator S (fun _ => (1 : ℂ)) t := by
  funext t
  by_cases ht : t ∈ S <;> simp [ht]

theorem indicator_Ioc_logPow_isBigO (c : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    indicator (Ioc 0 c) (logPow j) =O[𝓝[>] 0] (· ^ (-b)) := by
  rw [indicator_logPow_eq]
  exact logPow_mul_isBigO (indicator_Ioc_one_isBigO c) j hb

/-- The derivative of `C / s^{j+1}`. -/
theorem hasDerivAt_polar (C : ℂ) (j : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun z : ℂ => C / z ^ (j + 1)) (C * (-((j : ℂ) + 1)) / s ^ (j + 2)) s := by
  have h := ((hasDerivAt_pow (j + 1) s).inv (pow_ne_zero _ hs)).const_mul C
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp [div_eq_mul_inv])
  field_simp
  push_cast
  ring

/-- **`∫_0^1 t^{s-1} (log t)^j dt = (-1)^j j!/s^{j+1}`.** -/
theorem hasMellin_logPow_Ioc : ∀ (j : ℕ) {s : ℂ}, 0 < s.re →
    HasMellin (indicator (Ioc 0 1) (logPow j)) s ((-1) ^ j * (j.factorial : ℂ) / s ^ (j + 1))
  | 0, s, hs => by
    rw [logPow_zero_fun]
    simpa using hasMellin_one_Ioc hs
  | j + 1, s, hs => by
    set f := indicator (Ioc (0 : ℝ) 1) (logPow j)
    have hfc : LocallyIntegrableOn f (Ioi 0) :=
      locallyIntegrableOn_indicator (continuousOn_logPow j) measurableSet_Ioc
    have hb : 0 < s.re / 2 := by linarith
    have hD := mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := s.re / 2) hfc
      (isBigO_atTop_of_eventually_zero (indicator_Ioc_eventually_zero 1 _) _) (by linarith)
      (indicator_Ioc_logPow_isBigO 1 j hb) (by linarith)
    have hfun : (fun t : ℝ => (Real.log t) • f t) = indicator (Ioc 0 1) (logPow (j + 1)) := by
      funext t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [f, indicator_of_mem ht, logPow, Complex.real_smul, pow_succ]; ring
      · simp [f, indicator_of_notMem ht]
    rw [hfun] at hD
    refine ⟨hD.1, ?_⟩
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
    have hev : mellin f =ᶠ[𝓝 s] fun z => (-1) ^ j * (j.factorial : ℂ) / z ^ (j + 1) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact (hasMellin_logPow_Ioc j hz).2
    have h2 := (hasDerivAt_polar ((-1) ^ j * (j.factorial : ℂ)) j hs0).congr_of_eventuallyEq hev
    rw [hD.2.unique h2, Nat.factorial_succ]
    push_cast
    ring

/-- The entire correction `E_j(s) = ∫_ε^1 t^{s-1} (log t)^j dt`. -/
def mellinE (ε : ℝ) (j : ℕ) (s : ℂ) : ℂ := mellin (indicator (Ioc ε 1) (logPow j)) s

theorem indicator_Ioc_pos_eventually_zero {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℂ) :
    indicator (Ioc ε 1) g =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) ∧
      ∀ b : ℝ, indicator (Ioc ε 1) g =O[𝓝[>] 0] (· ^ (-b)) := by
  have h0 : indicator (Ioc ε 1) g =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact indicator_of_notMem (fun h => absurd h.1 (not_lt.2 ht.2.le)) _
  exact ⟨(isBigO_zero _ _).congr' h0.symm EventuallyEq.rfl,
    fun b => (isBigO_zero _ _).congr' h0.symm EventuallyEq.rfl⟩

theorem indicator_Ioc_pos_top (ε : ℝ) (g : ℝ → ℂ) (a : ℝ) :
    indicator (Ioc ε 1) g =O[atTop] (· ^ (-a)) := by
  refine isBigO_atTop_of_eventually_zero ?_ a
  filter_upwards [eventually_gt_atTop 1] with t ht
  exact indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)) _

theorem mellinConvergent_E {ε : ℝ} (hε : 0 < ε) (j : ℕ) (s : ℂ) :
    MellinConvergent (indicator (Ioc ε 1) (logPow j)) s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (locallyIntegrableOn_indicator (continuousOn_logPow j) measurableSet_Ioc)
    (indicator_Ioc_pos_top ε _ _) (by linarith)
    ((indicator_Ioc_pos_eventually_zero hε _).2 _) (by linarith)

theorem differentiable_mellinE {ε : ℝ} (hε : 0 < ε) (j : ℕ) : Differentiable ℂ (mellinE ε j) :=
  fun s => mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (locallyIntegrableOn_indicator (continuousOn_logPow j) measurableSet_Ioc)
    (indicator_Ioc_pos_top ε _ _) (by linarith)
    ((indicator_Ioc_pos_eventually_zero hε _).2 _) (by linarith)

theorem indicator_Ioc_split {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (g : ℝ → ℂ) :
    indicator (Ioc 0 ε) g = fun t => indicator (Ioc 0 1) g t - indicator (Ioc ε 1) g t := by
  funext t
  by_cases h1 : t ∈ Ioc (0 : ℝ) ε
  · have h2 : t ∈ Ioc (0 : ℝ) 1 := ⟨h1.1, h1.2.trans hε1⟩
    have h3 : t ∉ Ioc ε 1 := fun h => absurd h.1 (not_lt.2 h1.2)
    simp [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3]
  · rw [indicator_of_notMem h1]
    by_cases h2 : t ∈ Ioc (0 : ℝ) 1
    · have h3 : t ∈ Ioc ε 1 := ⟨by
        by_contra h; exact h1 ⟨h2.1, not_lt.1 h⟩, h2.2⟩
      simp [indicator_of_mem h2, indicator_of_mem h3]
    · have h3 : t ∉ Ioc ε 1 := fun h => h2 ⟨hε.trans h.1, h.2⟩
      simp [indicator_of_notMem h2, indicator_of_notMem h3]

/-- The Mellin transform of `1_{(0,ε]} (log t)^j`. -/
theorem hasMellin_logPow_Ioc_eps {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (j : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    HasMellin (indicator (Ioc 0 ε) (logPow j)) s
      ((-1) ^ j * (j.factorial : ℂ) / s ^ (j + 1) - mellinE ε j s) := by
  rw [indicator_Ioc_split hε hε1]
  obtain ⟨h1, h2⟩ := hasMellin_sub (hasMellin_logPow_Ioc j hs).1 (mellinConvergent_E hε j s)
  exact ⟨h1, by rw [h2, (hasMellin_logPow_Ioc j hs).2]; rfl⟩

/-- The continued term `(-1)^j j!/(s+β)^{j+1} - E_j(s+β)`. -/
def termT (ε : ℝ) (β : ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  (-1) ^ j * (j.factorial : ℂ) / (s + β) ^ (j + 1) - mellinE ε j (s + β)

/-- **The Mellin transform of `1_{(0,ε]} t^β (log t)^j`** is `termT`, for `Re(s+β) > 0`. -/
theorem hasMellin_term {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (β : ℂ) (j : ℕ) {s : ℂ}
    (hs : 0 < (s + β).re) :
    HasMellin (indicator (Ioc 0 ε) (fun t : ℝ => (t : ℂ) ^ β * logPow j t)) s
      (termT ε β j s) := by
  have h := hasMellin_logPow_Ioc_eps hε hε1 j hs
  have hfun : indicator (Ioc 0 ε) (fun t : ℝ => (t : ℂ) ^ β * logPow j t) =
      fun t : ℝ => (t : ℂ) ^ β • indicator (Ioc 0 ε) (logPow j) t := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) ε <;> simp [ht]
  rw [hfun]
  refine ⟨(MellinConvergent.cpow_smul).2 h.1, ?_⟩
  rw [mellin_cpow_smul, h.2]
  rfl

/-- `termT` is analytic away from `s = -β`. -/
theorem analyticAt_termT {ε : ℝ} (hε : 0 < ε) (β : ℂ) (j : ℕ) {s : ℂ} (hs : s + β ≠ 0) :
    AnalyticAt ℂ (termT ε β j) s := by
  unfold termT
  refine AnalyticAt.sub ?_ ?_
  · exact analyticAt_const.div ((analyticAt_id.add analyticAt_const).pow _) (pow_ne_zero _ hs)
  · exact ((differentiable_mellinE hε j).analyticAt _).comp (f := fun z => z + β)
      (analyticAt_id.add analyticAt_const)

/-- `termT` minus its polar part is entire. -/
theorem analyticAt_termT_sub {ε : ℝ} (hε : 0 < ε) (β : ℂ) (j : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z => termT ε β j z - (-1) ^ j * (j.factorial : ℂ) / (z + β) ^ (j + 1)) s := by
  have : (fun z => termT ε β j z - (-1) ^ j * (j.factorial : ℂ) / (z + β) ^ (j + 1)) =
      fun z => -mellinE ε j (z + β) := by
    funext z; simp only [termT]; ring
  rw [this]
  exact (((differentiable_mellinE hε j).analyticAt _).comp (f := fun z => z + β)
    (analyticAt_id.add analyticAt_const)).neg

end SemialgMoments.ThmCMero
