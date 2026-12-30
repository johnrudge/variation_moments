module

public import SemialgMoments.New.BinomJump

/-!
# Explicit `C¹` test functions on a cone around the positive axis

`Ψ(s) = n^{a/2} pp(n - τ) pp(δ² - n) pp(Re s - K Im s) pp(Re s + K Im s)`, `n = |s|²`,
`pp x = max(x, 0)²`. It is `C¹` for `τ > 0`, supported in `{K|Im s| ≤ Re s, τ ≤ |s|² ≤ δ²}`, and
`∂̄Ψ = bDt` there.
-/

open MeasureTheory Metric Set Filter Topology Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `max(x, 0)²`, a `C¹` function. -/
def pp (x : ℝ) : ℝ := max x 0 ^ 2

theorem pp_nonneg (x : ℝ) : 0 ≤ pp x := sq_nonneg _

theorem pp_eq_zero {x : ℝ} (h : x ≤ 0) : pp x = 0 := by simp [pp, max_eq_right h]

theorem pp_of_nonneg {x : ℝ} (h : 0 ≤ x) : pp x = x ^ 2 := by simp [pp, max_eq_left h]

theorem hasDerivAt_pp (x : ℝ) : HasDerivAt pp (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have : pp =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy using pp_eq_zero hy.le
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq this
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun y : ℝ => y ^ 2) =o[𝓝 0] fun y => y := by
      simpa using Asymptotics.isLittleO_pow_id (n := 2) (by norm_num)
    refine (Asymptotics.IsBigO.trans_isLittleO ?_ h1)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    simp only [zero_add, pp_eq_zero le_rfl, sub_zero, smul_zero, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (pp_nonneg _), abs_of_nonneg (sq_nonneg _), pp]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy]; nlinarith [sq_nonneg y]
    · rw [max_eq_left hy]
  · have : pp =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds h] with y hy using pp_of_nonneg hy.le
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow 2 x).congr_of_eventuallyEq this
    simpa [mul_comm] using this

theorem contDiff_pp : ContDiff ℝ 1 pp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_pp x).differentiableAt, ?_⟩
  have : deriv pp = fun x => 2 * max x 0 := funext fun x => (hasDerivAt_pp x).deriv
  rw [this]; fun_prop

variable (a τ δ K : ℝ)

/-- The test function (real-valued). -/
def bPsi (s : ℂ) : ℝ :=
  Complex.normSq s ^ (a / 2) * pp (Complex.normSq s - τ) * pp (δ ^ 2 - Complex.normSq s) *
    pp (s.re - K * s.im) * pp (s.re + K * s.im)

/-- The cut-off part. -/
def bZ (s : ℂ) : ℝ := pp (δ ^ 2 - Complex.normSq s) * pp (s.re - K * s.im) * pp (s.re + K * s.im)

/-- `∂̄` of the cut-off part. -/
def bdZ (s : ℂ) : ℂ :=
  -(2 * max (δ ^ 2 - Complex.normSq s) 0 : ℝ) * s * (pp (s.re - K * s.im) * pp (s.re + K * s.im) : ℝ)
  + (pp (δ ^ 2 - Complex.normSq s) : ℝ) *
    ((max (s.re - K * s.im) 0 * pp (s.re + K * s.im) : ℝ) * (1 - Complex.I * K)
      + (pp (s.re - K * s.im) * max (s.re + K * s.im) 0 : ℝ) * (1 + Complex.I * K))

/-- `∂̄` of the test function. -/
def bDt (s : ℂ) : ℂ :=
  ((a / 2 * Complex.normSq s ^ (a / 2 - 1) * pp (Complex.normSq s - τ) +
    Complex.normSq s ^ (a / 2) * (2 * max (Complex.normSq s - τ) 0) : ℝ) : ℂ) * s * (bZ δ K s : ℂ)
  + ((Complex.normSq s ^ (a / 2) * pp (Complex.normSq s - τ) : ℝ) : ℂ) * bdZ δ K s

theorem bPsi_eq (s : ℂ) : bPsi a τ δ K s =
    Complex.normSq s ^ (a / 2) * pp (Complex.normSq s - τ) * bZ δ K s := by
  simp only [bPsi, bZ]; ring

theorem hasFDerivAt_normSq (s : ℂ) : HasFDerivAt (fun z : ℂ => Complex.normSq z)
    ((2 * s.re) • Complex.reCLM + (2 * s.im) • Complex.imCLM) s := by
  have h1 := (Complex.reCLM.hasFDerivAt (x := s)).pow 2
  have h2 := (Complex.imCLM.hasFDerivAt (x := s)).pow 2
  have := h1.add h2
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at this
  convert this using 1
  · ext z; simp [Complex.normSq_apply]; ring
  · ext v; simp

theorem dbar_ofReal_of_hasFDerivAt {u : ℂ → ℝ} {u' : ℂ →L[ℝ] ℝ} {s : ℂ} (h : HasFDerivAt u u' s) :
    dbar (fun z => (u z : ℂ)) s = ((u' 1 : ℂ) + Complex.I * (u' Complex.I : ℂ)) / 2 := by
  have h1 : HasFDerivAt (fun z => (u z : ℂ)) (Complex.ofRealCLM.comp u') s :=
    Complex.ofRealCLM.hasFDerivAt.comp s h
  simp [dbar, h1.fderiv]

theorem dbar_bPsi {s : ℂ} (hs : s ≠ 0) :
    dbar (fun z => (bPsi a τ δ K z : ℂ)) s = bDt a τ δ K s := by
  have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs
  have hN := hasFDerivAt_normSq s
  have hL1 : HasFDerivAt (fun z : ℂ => z.re - K * z.im) (Complex.reCLM - K • Complex.imCLM) s := by
    have := (Complex.reCLM - K • Complex.imCLM).hasFDerivAt (x := s)
    convert this using 1
    ext z; simp
  have hL2 : HasFDerivAt (fun z : ℂ => z.re + K * z.im) (Complex.reCLM + K • Complex.imCLM) s := by
    have := (Complex.reCLM + K • Complex.imCLM).hasFDerivAt (x := s)
    convert this using 1
    ext z; simp
  have hr := (Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl hn.ne')).comp_hasFDerivAt s hN
  have h1 := (hasDerivAt_pp _).comp_hasFDerivAt s (hN.sub_const τ)
  have h2 := (hasDerivAt_pp _).comp_hasFDerivAt s (hN.const_sub (δ ^ 2))
  have h3 := (hasDerivAt_pp _).comp_hasFDerivAt s hL1
  have h4 := (hasDerivAt_pp _).comp_hasFDerivAt s hL2
  have hP : HasFDerivAt (bPsi a τ δ K) _ s := ((((hr.mul h1).mul h2).mul h3).mul h4)
  rw [dbar_ofReal_of_hasFDerivAt hP]
  apply Complex.ext
  · simp [bDt, bZ, bdZ]
    ring
  · simp [bDt, bZ, bdZ]
    ring

theorem contDiff_bPsi (hτ : 0 < τ) : ContDiff ℝ 1 (fun z => (bPsi a τ δ K z : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro s
  have hNc : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
    have : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := by
      ext z; rw [Complex.normSq_apply]
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hL1 : ContDiff ℝ 1 (fun z : ℂ => z.re - K * z.im) :=
    Complex.reCLM.contDiff.sub (contDiff_const.mul Complex.imCLM.contDiff)
  have hL2 : ContDiff ℝ 1 (fun z : ℂ => z.re + K * z.im) :=
    Complex.reCLM.contDiff.add (contDiff_const.mul Complex.imCLM.contDiff)
  rcases lt_or_ge (τ / 2) (Complex.normSq s) with h | h
  · have hr : ContDiffAt ℝ 1 (fun z : ℂ => Complex.normSq z ^ (a / 2)) s :=
      (Real.contDiffAt_rpow_const_of_ne (by linarith)).comp s hNc.contDiffAt
    exact ((((hr.mul (contDiff_pp.comp (hNc.sub contDiff_const)).contDiffAt).mul
      (contDiff_pp.comp (contDiff_const.sub hNc)).contDiffAt).mul
      (contDiff_pp.comp hL1).contDiffAt).mul (contDiff_pp.comp hL2).contDiffAt)
  · have : (bPsi a τ δ K) =ᶠ[𝓝 s] fun _ => 0 := by
      have hc : ContinuousAt (fun z : ℂ => Complex.normSq z) s := Complex.continuous_normSq.continuousAt
      filter_upwards [hc.eventually (gt_mem_nhds (show Complex.normSq s < τ by linarith))] with z hz
      simp [bPsi, pp_eq_zero (show Complex.normSq z - τ ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The support. -/
def bSupp : Set ℂ := {s | τ ≤ Complex.normSq s ∧ Complex.normSq s ≤ δ ^ 2 ∧ 0 ≤ s.re - K * s.im ∧
  0 ≤ s.re + K * s.im}

theorem isClosed_bSupp : IsClosed (bSupp τ δ K) := by
  have c := Complex.continuous_normSq
  have h1 : IsClosed {s : ℂ | τ ≤ Complex.normSq s} := isClosed_le continuous_const c
  have h2 : IsClosed {s : ℂ | Complex.normSq s ≤ δ ^ 2} := isClosed_le c continuous_const
  have h3 : IsClosed {s : ℂ | 0 ≤ s.re - K * s.im} := isClosed_le continuous_const
    (Complex.continuous_re.sub (continuous_const.mul Complex.continuous_im))
  have h4 : IsClosed {s : ℂ | 0 ≤ s.re + K * s.im} := isClosed_le continuous_const
    (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im))
  exact h1.inter (h2.inter (h3.inter h4))

theorem isCompact_bSupp : IsCompact (bSupp τ δ K) := by
  refine (isCompact_closedBall (0 : ℂ) |δ|).of_isClosed_subset (isClosed_bSupp τ δ K) fun s hs => ?_
  rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg δ) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, sq_abs]
  exact hs.2.1

theorem tsupport_bPsi : tsupport (fun z => (bPsi a τ δ K z : ℂ)) ⊆ bSupp τ δ K := by
  refine closure_minimal (fun s hs => ?_) (isClosed_bSupp τ δ K)
  by_contra h
  apply hs
  simp only [bSupp, mem_ofPred_eq, not_and_or, not_le] at h
  simp only [bPsi, Complex.ofReal_eq_zero]
  rcases h with h | h | h | h
  · rw [pp_eq_zero (by linarith)]; ring
  · rw [pp_eq_zero (show δ ^ 2 - Complex.normSq s ≤ 0 by linarith)]; ring
  · rw [pp_eq_zero h.le]; ring
  · rw [pp_eq_zero h.le]; ring

end SemialgMoments

end
