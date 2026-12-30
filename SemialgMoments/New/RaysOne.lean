module

public import SemialgMoments.New.Stieltjes
public import SemialgMoments.New.ArithVarInclOneVar
public import SemialgMoments.New.ArithVarNTransportOne
public import SemialgMoments.New.BinomLevel
public import SemialgMoments.New.ArithVarInclMass

/-!
# `RaysHyp 1`: Corollary `rays`(2) on the ray `s = r`, in dimension one

For a semialgebraic pair with all terms of dimension `≤ 1` whose moments are those of
`C · (f₀)_* μ`, the Cauchy transform `H(s) = C ∫ dμ/(s - f₀)` continues across an interval
`(0, ε)` from above and from below, and `(H⁻ - H⁺)/(2πi)` is a semialgebraic germ at `0+`.

Route: `H(s) = s⁻¹ G(1/s)` with `G(t) = Σ M_m t^m`; the arc decomposition of `G`
(`OneVar.exists_arcDecompQ`) shows that the continuations of `G` from the two half-planes to the
far positive axis are admissible germs, whose difference lies in the local system of acquired
terms, hence is `2πi` times an algebraic germ (as in `inTwoPiI_one_of_oneVar`); the local
continuations are patched along the interval.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric Polynomial MeasureTheory Problem26 unitInterval

namespace SemialgMoments.ArithVar

open SemialgMoments.OneVar SemialgMoments.ArithVar.Incl Monodromy
open OAI.NumberTheory.Transcendence

section Cauchy

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

/-- The Cauchy transform is complex differentiable off the real axis. -/
theorem differentiableAt_cT (hf₀ : Measurable f₀) {s₀ : ℂ} (hs : s₀.im ≠ 0) :
    DifferentiableAt ℂ (cT μ f₀) s₀ := by
  set ε := |s₀.im| / 2 with hε
  have hε0 : 0 < ε := by positivity
  have him : ∀ s ∈ ball s₀ ε, ε ≤ |s.im| := fun s hs' => by
    have h1 : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    rw [mem_ball, dist_eq_norm] at hs'
    have := abs_sub_abs_le_abs_sub s₀.im s.im
    rw [abs_sub_comm] at h1
    linarith [abs_sub_comm s₀.im s.im]
  have hne : ∀ s ∈ ball s₀ ε, s.im ≠ 0 := fun s hs' h => by
    have := him s hs'; rw [h, abs_zero] at this; linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun z => (s - (f₀ z : ℂ))⁻¹) μ := fun s =>
    (measurable_const.sub (Complex.measurable_ofReal.comp hf₀)).inv.aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s₀)
    (F := fun s z => (s - (f₀ z : ℂ))⁻¹) (F' := fun s z => -1 / (s - (f₀ z : ℂ)) ^ 2)
    (bound := fun _ => (ε ^ 2)⁻¹) (ball_mem_nhds s₀ hε0)
    (Eventually.of_forall hmeas) (integrable_kernel hf₀ hs)
    ((measurable_const.div ((measurable_const.sub
      (Complex.measurable_ofReal.comp hf₀)).pow_const 2)).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs' => by
      rw [norm_div, norm_neg, norm_one, norm_pow, one_div]
      have h1 := norm_inv_sub_le (hne s hs') (f₀ z)
      rw [norm_inv] at h1
      have h2 : ε ≤ ‖s - (f₀ z : ℂ)‖ := by
        refine (him s hs').trans ?_
        have : (s - (f₀ z : ℂ)).im = s.im := by simp
        rw [← this]; exact Complex.abs_im_le_norm _
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε0.le h2 2))
    (integrable_const _)
    (Eventually.of_forall fun z s hs' => by
      have hsz : s - (f₀ z : ℂ) ≠ 0 := fun h => by
        have : (s - (f₀ z : ℂ)).im = 0 := by rw [h]; simp
        simp at this; exact hne s hs' this
      have := ((hasDerivAt_id s).sub_const (f₀ z : ℂ)).fun_inv hsz
      simpa using this)
  exact key.2.differentiableAt

theorem analyticAt_cT (hf₀ : Measurable f₀) {s₀ : ℂ} (hs : s₀.im ≠ 0) :
    AnalyticAt ℂ (cT μ f₀) s₀ := by
  have hopen : IsOpen {s : ℂ | s.im ≠ 0} :=
    isOpen_ne_fun Complex.continuous_im continuous_const
  exact DifferentiableOn.analyticAt (fun s hs' => (differentiableAt_cT hf₀ hs').differentiableWithinAt)
    (hopen.mem_nhds hs)

/-- The moment series is `t⁻¹ H(1/t)` near `0`. -/
theorem seriesSum_eq_cT (hf₀ : Measurable f₀) {B : ℝ} (hB : ∀ x, |f₀ x| ≤ B) (C : ℂ)
    {M : ℕ → ℂ} (hM : ∀ m, M m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) {t : ℂ} (ht : ‖t‖ * B < 1)
    (ht0 : t ≠ 0) : BranchClaim.seriesSum M t = t⁻¹ * (C * cT μ f₀ t⁻¹) := by
  set F : ℕ → α → ℂ := fun m x => (t * f₀ x) ^ m with hF
  have hFb : ∀ m x, ‖F m x‖ ≤ (‖t‖ * B) ^ m := fun m x => by
    rw [hF, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)) m
  have hFm : ∀ m, Measurable (F m) := fun m =>
    (measurable_const.mul (Complex.measurable_ofReal.comp hf₀)).pow_const m
  have hFi : ∀ m, Integrable (F m) μ := fun m =>
    Integrable.of_bound (hFm m).aestronglyMeasurable ((‖t‖ * B) ^ m)
      (Eventually.of_forall (hFb m))
  have hB0 : 0 ≤ ‖t‖ * B ∨ ∀ x : α, False := by
    by_cases h : Nonempty α
    · obtain ⟨x⟩ := h
      exact Or.inl (mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB x)))
    · exact Or.inr fun x => h ⟨x⟩
  rcases hB0 with hB0 | hempty
  swap
  · have : IsEmpty α := ⟨fun x => hempty x⟩
    have hμ : μ = 0 := Subsingleton.elim _ _
    simp [BranchClaim.seriesSum, hM, hμ, cT]
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _)
      (fun m => ?_) ((summable_geometric_of_lt_one hB0 ht).mul_right (μ.real univ))
    calc ∫ x, ‖F m x‖ ∂μ ≤ ∫ _x, (‖t‖ * B) ^ m ∂μ :=
          integral_mono (hFi m).norm (integrable_const _) fun x => hFb m x
      _ = (‖t‖ * B) ^ m * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hterm : ∀ m, M m * t ^ m = C * ∫ x, F m x ∂μ := fun m => by
    rw [hM, mul_assoc, ← integral_mul_const]
    congr 2; funext x; simp only [hF]; rw [mul_pow, mul_comm]
  have hgeo : ∀ x, ∑' m, F m x = t⁻¹ * (t⁻¹ - (f₀ x : ℂ))⁻¹ := fun x => by
    have hn : ‖t * (f₀ x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_lt ht
    rw [hF, tsum_geometric_of_norm_lt_one hn, ← mul_inv, mul_sub, mul_inv_cancel₀ ht0]
  simp only [BranchClaim.seriesSum, hterm]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hFi hsum, cT, ← integral_const_mul]
  simp only [hgeo]
  rw [integral_const_mul, integral_const_mul]
  ring

end Cauchy

/-! ### Patching local continuations along the real axis -/

theorem convex_half (ς : ℝ) : Convex ℝ {t : ℂ | 0 < ς * t.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · nlinarith [mul_nonneg hb (le_of_lt hy)]

theorem isOpen_half (ς : ℝ) : IsOpen {t : ℂ | 0 < ς * t.im} :=
  isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)

/-- Two continuations from the same half-plane agree where their balls overlap. -/
theorem overlap_eq {ς : ℝ} (hς : ς ≠ 0) {H : ℂ → ℂ} {x x' : ℝ} {ρ ρ' : ℝ} {Φ Φ' : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (ball (x : ℂ) ρ)) (hΦ' : AnalyticOnNhd ℂ Φ' (ball (x' : ℂ) ρ'))
    (hH : ∀ s ∈ ball (x : ℂ) ρ, 0 < ς * s.im → Φ s = H s)
    (hH' : ∀ s ∈ ball (x' : ℂ) ρ', 0 < ς * s.im → Φ' s = H s)
    {s : ℂ} (hs : s ∈ ball (x : ℂ) ρ ∩ ball (x' : ℂ) ρ') : Φ s = Φ' s := by
  set W := ball (x : ℂ) ρ ∩ ball (x' : ℂ) ρ' with hW
  have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
  have hWc : Convex ℝ W := (convex_ball _ _).inter (convex_ball _ _)
  have hconj : ∀ c : ℝ, ∀ r : ℝ, s ∈ ball (c : ℂ) r → (starRingEnd ℂ) s ∈ ball (c : ℂ) r :=
    fun c r h => by
      rw [mem_ball, dist_eq_norm] at h ⊢
      rwa [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]
  have hre : (s.re : ℂ) ∈ W := by
    have := hWc hs ⟨hconj x ρ hs.1, hconj x' ρ' hs.2⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hWo _ hre
  set c := η / (2 * |ς|) with hc
  have hςa : 0 < |ς| := abs_pos.2 hς
  set z₀ : ℂ := (s.re : ℂ) + ((ς * c : ℝ) : ℂ) * Complex.I with hz₀
  have hςc : |ς * c| = η / 2 := by
    rw [abs_mul, hc, abs_of_pos (by positivity : 0 < η / (2 * |ς|))]; field_simp
  have hz₀W : z₀ ∈ W := hball (by
    rw [mem_ball, dist_eq_norm, hz₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, hςc]; linarith)
  have hz₀h : 0 < ς * z₀.im := by
    simp only [hz₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    rw [add_zero, ← mul_assoc]; exact mul_pos (mul_self_pos.2 hς) (by positivity)
  have hev : Φ =ᶠ[𝓝 z₀] Φ' := by
    filter_upwards [hWo.mem_nhds hz₀W, (isOpen_half ς).mem_nhds hz₀h] with z hz hzh
    rw [hH z hz.1 hzh, hH' z hz.2 hzh]
  exact (hΦ.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hΦ'.mono inter_subset_right) hWc.isPreconnected hz₀W hev hs

open Classical in
/-- **Patching.** Local continuations of `H` across real points, from the half-plane
`ς Im s > 0`, glue to one function. -/
theorem exists_patch {ς : ℝ} (hς : ς ≠ 0) {X : Set ℝ} {ρ : ℝ → ℝ} {Φ : ℝ → ℂ → ℂ} {H : ℂ → ℂ}
    (hΦ : ∀ x ∈ X, AnalyticOnNhd ℂ (Φ x) (ball (x : ℂ) (ρ x)))
    (hH : ∀ x ∈ X, ∀ s ∈ ball (x : ℂ) (ρ x), 0 < ς * s.im → Φ x s = H s) :
    ∃ Hp : ℂ → ℂ, (∀ x ∈ X, ∀ s ∈ ball (x : ℂ) (ρ x), Hp s = Φ x s) ∧
      ∀ s, 0 < ς * s.im → Hp s = H s := by
  refine ⟨fun s => if 0 < ς * s.im then H s else
    if h : ∃ x ∈ X, s ∈ ball (x : ℂ) (ρ x) then Φ h.choose s else 0, fun x hx s hs => ?_,
    fun s hs => by simp only [hs, ite_true]⟩
  by_cases h1 : 0 < ς * s.im
  · simp only [h1, ite_true]; exact (hH x hx s hs h1).symm
  · have h2 : ∃ x ∈ X, s ∈ ball (x : ℂ) (ρ x) := ⟨x, hx, hs⟩
    simp only [h1, ite_false, h2, dite_eq_left]
    obtain ⟨hX, hb⟩ := h2.choose_spec
    exact overlap_eq hς (hΦ _ hX) (hΦ x hx) (hH _ hX) (hH x hx) ⟨hb, hs⟩

/-! ### The two continuations at a far point of the positive axis -/

section Local

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

theorem ne_zero_of_half {ς : ℝ} {z : ℂ} (hz : 0 < ς * z.im) : z.im ≠ 0 := fun h => by
  rw [h, mul_zero] at hz; exact lt_irrefl _ hz

theorem abs_sign_eq {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : |ς| = 1 := by
  rcases hς with rfl | rfl <;> norm_num

/-- A function analytic on the half-plane `ς Im > 0`, equal to the moment series near `0`, is an
admissible germ near every point of the half-plane. -/
theorem adm_half (D : ArcDecomp M r φ ρ a b p R S₀) {Gi : ℂ → ℂ}
    (hGa : ∀ t : ℂ, t.im ≠ 0 → AnalyticAt ℂ Gi t) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hser : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum M t = Gi t)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {t : ℂ} (ht : 0 < ς * t.im) :
    ∀ᶠ s in 𝓝[≠] t, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s Gi := by
  have hfin : ((ArcDecomp.singSet φ a b p S₀)ᶜ)ᶜ.Finite := by
    rw [compl_compl]; exact D.singSet_finite
  have hΩo : IsOpen (ArcDecomp.singSet φ a b p S₀)ᶜ := D.singSet_finite.isClosed.isOpen_compl
  have hA := Incl.ArcDecomp.germSystem D
  have hC : ∀ s ∈ (ArcDecomp.singSet φ a b p S₀)ᶜ, ∃ᶠ s' in 𝓝 s, s' ∉ cutSet φ a b :=
    fun s _ => frequently_notMem_cutSet D.arcData s
  have hloc : ∀ s ∈ (ArcDecomp.singSet φ a b p S₀)ᶜ,
      ∃ f, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s f :=
    fun s hs => Incl.ArcDecomp.adm_loc D hs
  set ρ1 := min r ρ0 with hρ1
  have hρ1p : 0 < ρ1 := lt_min D.pos hρ0
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hJ : ∀ z : ℂ, ‖z‖ < ρ1 → z.im ≠ 0 → jFun φ ρ a b R z = Gi z := fun z hz hz' => by
    change R z + ∑ k, momGen (φ k) (ρ k) (a k) (b k) z = Gi z
    rw [← D.sum_eq z (hz.trans_le (min_le_left _ _)),
      hser z (hz.trans_le (min_le_right _ _)) hz']
  set N := ball (0 : ℂ) ρ1 ∩ {z : ℂ | 0 < ς * z.im} with hN
  have hNo : IsOpen N := isOpen_ball.inter (isOpen_half ς)
  have hNadm : ∀ s ∈ N, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s Gi := fun s hs => by
    refine ⟨hGa s (ne_zero_of_half hs.2), ?_⟩
    filter_upwards [hNo.mem_nhds hs] with s' hs' _
    refine ⟨fun _ => 0, hA.zero s', ?_⟩
    filter_upwards [hNo.mem_nhds hs'] with z hz
    rw [hJ z (mem_ball_zero_iff.1 hz.1) (ne_zero_of_half hz.2), add_zero]
  set t₀ : ℂ := ((ς * (ρ1 / 2) : ℝ) : ℂ) * Complex.I with ht₀
  have ht₀im : t₀.im = ς * (ρ1 / 2) := by simp [ht₀]
  have ht₀N : t₀ ∈ N := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [ht₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_sign_eq hς, one_mul, abs_of_pos (by positivity)]
      linarith
    · show 0 < ς * t₀.im
      rw [ht₀im, ← mul_assoc, hς2, one_mul]; positivity
  set γ : I → ℂ := fun τ => t₀ + ((τ : ℝ) : ℂ) * (t - t₀) with hγ
  have hγc : Continuous γ := continuous_const.add (Continuous.mul
    (Complex.continuous_ofReal.comp continuous_subtype_val) continuous_const)
  have hγh : ∀ τ, 0 < ς * (γ τ).im := fun τ => by
    have e : (γ τ).im = (1 - (τ : ℝ)) * t₀.im + (τ : ℝ) * t.im := by
      simp [hγ, Complex.mul_im]; ring
    have h0 : 0 < ς * t₀.im := ht₀N.2
    rw [e]
    have h1 := τ.2.1; have h2 := τ.2.2
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]; simpa using h0
    · nlinarith [mul_pos h ht, mul_nonneg (sub_nonneg.2 h2) h0.le]
  have hF : IsContinuation γ (fun _ => Gi) :=
    Monodromy.isContinuation_const fun τ => hGa _ (ne_zero_of_half (hγh τ))
  have h0 : ∀ᶠ s in 𝓝[≠] (γ 0), Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s Gi := by
    have : γ 0 = t₀ := by simp [hγ]
    rw [this]
    exact (eventually_of_mem (hNo.mem_nhds ht₀N) hNadm).filter_mono nhdsWithin_le_nhds
  have := IsContinuation.adm_punctured hA hC hloc hΩo hfin hγc hF h0 1
  have e1 : γ 1 = t := by simp [hγ]
  rwa [e1] at this

/-- **Continuation from a half-plane across a regular real point.** -/
theorem ext_half (D : ArcDecomp M r φ ρ a b p R S₀) {Gi : ℂ → ℂ}
    (hGa : ∀ t : ℂ, t.im ≠ 0 → AnalyticAt ℂ Gi t) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hser : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum M t = Gi t)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {t₁ : ℝ} {f : ℂ → ℂ}
    (hf : Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) (t₁ : ℂ) f) {rl : ℝ} (hrl : 0 < rl)
    (hloc : ∀ s ∈ ball (t₁ : ℂ) rl, ∀ g, accSys p s g → ∃ g', AnalyticOnNhd ℂ g' (ball (t₁ : ℂ) rl)
      ∧ g' =ᶠ[𝓝 s] g ∧ ∀ s' ∈ ball (t₁ : ℂ) rl, accSys p s' g') :
    ∃ ρ' > 0, ∃ g' : ℂ → ℂ, AnalyticOnNhd ℂ (fun z => f z + g' z) (ball (t₁ : ℂ) ρ') ∧
      (∀ s ∈ ball (t₁ : ℂ) ρ', 0 < ς * s.im → f s + g' s = Gi s) ∧
      (∀ s ∈ ball (t₁ : ℂ) ρ', accSys p s g') := by
  have hfin : ((ArcDecomp.singSet φ a b p S₀)ᶜ)ᶜ.Finite := by
    rw [compl_compl]; exact D.singSet_finite
  have hA := Incl.ArcDecomp.germSystem D
  have hC : ∀ s ∈ (ArcDecomp.singSet φ a b p S₀)ᶜ, ∃ᶠ s' in 𝓝 s, s' ∉ cutSet φ a b :=
    fun s _ => frequently_notMem_cutSet D.arcData s
  obtain ⟨rf, hrf, hfa⟩ := hf.1.exists_ball_analyticOnNhd
  obtain ⟨re, hre, hfe⟩ := Metric.eventually_nhds_iff.1 hf.eventually
  set ρ' := min rl (min rf re) with hρ'
  have hρp : 0 < ρ' := lt_min hrl (lt_min hrf hre)
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  set t₂ : ℂ := (t₁ : ℂ) + ((ς * (ρ' / 4) : ℝ) : ℂ) * Complex.I with ht₂
  have ht₂b : t₂ ∈ ball (t₁ : ℂ) ρ' := by
    rw [mem_ball, dist_eq_norm, ht₂, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sign_eq hς, one_mul,
      abs_of_pos (by positivity)]
    linarith
  have ht₂h : 0 < ς * t₂.im := by
    have : t₂.im = ς * (ρ' / 4) := by simp [ht₂]
    rw [this, ← mul_assoc, hς2, one_mul]; positivity
  obtain ⟨s', ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((adm_half D hGa hρ0 hser hς ht₂h).and
    ((isOpen_ball.eventually_mem ht₂b).filter_mono nhdsWithin_le_nhds)).and
    (((isOpen_half ς).eventually_mem ht₂h).filter_mono nhdsWithin_le_nhds)).and
    (eventually_mem_of_finite_compl hfin t₂) |>.exists
  have hfs' : Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s' f :=
    hfe (lt_of_lt_of_le (mem_ball.1 h2) ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub := Adm.sub_mem hA h4 (hC s' h4) h1 hfs'
  obtain ⟨g', hg'a, hg'e, hg'A⟩ := hloc s' (ball_subset_ball (min_le_left _ _) h2) _ hsub
  have hrf' : ball (t₁ : ℂ) ρ' ⊆ ball (t₁ : ℂ) rf :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrl' : ball (t₁ : ℂ) ρ' ⊆ ball (t₁ : ℂ) rl := ball_subset_ball (min_le_left _ _)
  have hAn : AnalyticOnNhd ℂ (fun z => f z + g' z) (ball (t₁ : ℂ) ρ') := fun z hz =>
    (hfa z (hrf' hz)).add (hg'a z (hrl' hz))
  refine ⟨ρ', hρp, g', hAn, fun s hs hsh => ?_, fun s hs => hg'A s (hrl' hs)⟩
  set V := ball (t₁ : ℂ) ρ' ∩ {z : ℂ | 0 < ς * z.im} with hV
  have hVc : Convex ℝ V := (convex_ball _ _).inter (convex_half ς)
  have hA2 : AnalyticOnNhd ℂ Gi V := fun z hz => hGa z (ne_zero_of_half hz.2)
  have hev2 : (fun z => f z + g' z) =ᶠ[𝓝 s'] Gi := by
    filter_upwards [hg'e] with z hz
    rw [hz]; ring
  exact (hAn.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hA2 hVc.isPreconnected
    ⟨h2, h3⟩ hev2 ⟨hs, hsh⟩

end Local

/-- **The jump at a far regular point.** -/
theorem local_jump (P : SemialgPair) (hP : ∀ i, P.N i ≤ 1) {Gi : ℂ → ℂ}
    (hGa : ∀ t : ℂ, t.im ≠ 0 → AnalyticAt ℂ Gi t) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hser : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum P.moment t = Gi t) :
    ∃ Ω : Set ℂ, Ωᶜ.Finite ∧ ∀ t₁ : ℝ, (t₁ : ℂ) ∈ Ω → ∃ ρ' > 0, ∃ Ψm Ψp : ℂ → ℂ,
      AnalyticOnNhd ℂ Ψm (ball (t₁ : ℂ) ρ') ∧ AnalyticOnNhd ℂ Ψp (ball (t₁ : ℂ) ρ') ∧
      (∀ s ∈ ball (t₁ : ℂ) ρ', s.im < 0 → Ψm s = Gi s) ∧
      (∀ s ∈ ball (t₁ : ℂ) ρ', 0 < s.im → Ψp s = Gi s) ∧
      AlgAt (t₁ : ℂ) (fun z => (Ψp z - Ψm z) / twoPiI) := by
  obtain ⟨r, K, φ, ρ, a, b, p, R, S₀, DQ⟩ := OneVar.exists_arcDecompQ P hP
  have D := DQ.decomp
  refine ⟨(ArcDecomp.singSet φ a b p S₀)ᶜ, by rw [compl_compl]; exact D.singSet_finite,
    fun t₁ ht₁ => ?_⟩
  have hA := Incl.ArcDecomp.germSystem D
  obtain ⟨f, hf⟩ := Incl.ArcDecomp.adm_loc D ht₁
  obtain ⟨rl, hrl, hloc⟩ := hA.loc _ ht₁
  obtain ⟨ρm, hρm, gm, hma, hmG, hmA⟩ := ext_half D hGa hρ0 hser (Or.inr rfl) hf hrl hloc
  obtain ⟨ρp, hρp, gp, hpa, hpG, hpA⟩ := ext_half D hGa hρ0 hser (Or.inl rfl) hf hrl hloc
  refine ⟨min ρm ρp, lt_min hρm hρp, fun z => f z + gm z, fun z => f z + gp z,
    hma.mono (ball_subset_ball (min_le_left _ _)), hpa.mono (ball_subset_ball (min_le_right _ _)),
    fun s hs hs' => hmG s (ball_subset_ball (min_le_left _ _) hs) (by linarith),
    fun s hs hs' => hpG s (ball_subset_ball (min_le_right _ _) hs) (by linarith), ?_⟩
  have hD : accSys p (t₁ : ℂ) (fun z => (f z + gp z) - (f z + gm z)) := by
    refine hA.congr (hA.add (hpA _ (mem_ball_self hρp)) (hA.neg (hmA _ (mem_ball_self hρm)))) ?_
    exact Eventually.of_forall fun z => by dsimp only; ring
  obtain ⟨g', hg', heq⟩ := hD
  have hs₁' : (t₁ : ℂ) ∉ ArcDecomp.singSet φ a b p S₀ := ht₁
  have hs₁0 : (t₁ : ℂ) ≠ 0 := ne_zero_of_notMem_singSet hs₁'
  have hreg : ∀ k, (t₁ : ℂ)⁻¹ ∈ Regular (p k) := regular_of_notMem_singSet hs₁'
  have hn : ∀ k, ∃ n : Fin (p k).natDegree → ℤ, g' k =ᶠ[𝓝 (t₁ : ℂ)⁻¹]
      fun z => twoPiI * ∑ j, (n j : ℂ) * (localBranches (hreg k)).φ j z := fun k =>
    (hg' k).exists_eq_sum _ (localBranches (hreg k)).center_mem
  choose n hn using hn
  show AlgAt (t₁ : ℂ) (fun z => ((f z + gp z) - (f z + gm z)) / twoPiI)
  have hHdeq : (fun z => ((f z + gp z) - (f z + gm z)) / twoPiI) =ᶠ[𝓝 (t₁ : ℂ)] fun z =>
      ∑ k, ∑ j, ((n k j : ℤ) : ℂ) * acqFun p hreg ⟨k, j⟩ z := by
    have hinv : ∀ k, ∀ᶠ z in 𝓝 (t₁ : ℂ), g' k z⁻¹ =
        twoPiI * ∑ j, (n k j : ℂ) * (localBranches (hreg k)).φ j z⁻¹ := fun k =>
      (continuousAt_inv₀ hs₁0).eventually (hn k)
    filter_upwards [heq, eventually_all.2 hinv] with z e1 e2
    simp only [e1, acqFun]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e2 k, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : twoPiI ≠ 0 := twoPiI_ne_zero
    field_simp
  refine AlgAt.congr ?_ (hHdeq.symm.filter_mono nhdsWithin_le_nhds)
  refine AlgAt.fun_sum _ fun k _ => AlgAt.fun_sum _ fun j _ => ?_
  exact (algAt_const _ (intCast_mem_qbar _)).fun_mul (algAt_acqFun DQ.qbar hs₁0 hreg ⟨k, j⟩)

/-! ### Back to the variable `s = 1/t` -/

theorem analyticAt_inv' {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ => w⁻¹) z :=
  analyticAt_inv hz

theorem im_inv_neg {s : ℂ} (hs : 0 < s.im) : (s⁻¹).im < 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_im] at hs; exact lt_irrefl _ hs
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hs) (Complex.normSq_pos.2 hs0)

theorem im_inv_pos {s : ℂ} (hs : s.im < 0) : 0 < (s⁻¹).im := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_im] at hs; exact lt_irrefl _ hs
  rw [Complex.inv_im]
  exact div_pos (neg_pos.2 hs) (Complex.normSq_pos.2 hs0)

/-- The local continuations at `1/x` give local continuations of `H` at `x`. -/
theorem s_local {H : ℂ → ℂ} {x : ℝ} (hx : 0 < x) {ρt : ℝ} (hρt : 0 < ρt) {Ψm Ψp : ℂ → ℂ}
    (hma : AnalyticOnNhd ℂ Ψm (ball (x : ℂ)⁻¹ ρt)) (hpa : AnalyticOnNhd ℂ Ψp (ball (x : ℂ)⁻¹ ρt))
    (hmG : ∀ s ∈ ball (x : ℂ)⁻¹ ρt, s.im < 0 → Ψm s = s⁻¹ * H s⁻¹)
    (hpG : ∀ s ∈ ball (x : ℂ)⁻¹ ρt, 0 < s.im → Ψp s = s⁻¹ * H s⁻¹)
    (halg : AlgAt (x : ℂ)⁻¹ (fun z => (Ψp z - Ψm z) / twoPiI)) :
    ∃ ρs > 0, AnalyticOnNhd ℂ (fun s => s⁻¹ * Ψm s⁻¹) (ball (x : ℂ) ρs) ∧
      AnalyticOnNhd ℂ (fun s => s⁻¹ * Ψp s⁻¹) (ball (x : ℂ) ρs) ∧
      (∀ s ∈ ball (x : ℂ) ρs, 0 < s.im → s⁻¹ * Ψm s⁻¹ = H s) ∧
      (∀ s ∈ ball (x : ℂ) ρs, s.im < 0 → s⁻¹ * Ψp s⁻¹ = H s) ∧
      AlgAt (x : ℂ) (fun s => (s⁻¹ * Ψp s⁻¹ - s⁻¹ * Ψm s⁻¹) / (2 * (Real.pi : ℂ) * Complex.I)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 (continuousAt_inv₀ hx0) ρt hρt
  set ρs := min δ (x / 2) with hρs
  have hρsp : 0 < ρs := lt_min hδ (by positivity)
  have hne : ∀ s ∈ ball (x : ℂ) ρs, s ≠ 0 := fun s hs h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx] at hs
    linarith [min_le_right δ (x / 2)]
  have hinvb : ∀ s ∈ ball (x : ℂ) ρs, s⁻¹ ∈ ball (x : ℂ)⁻¹ ρt := fun s hs =>
    hδb (lt_of_lt_of_le hs (min_le_left _ _))
  refine ⟨ρs, hρsp, fun s hs => (analyticAt_inv' (hne s hs)).mul
      ((hma _ (hinvb s hs)).comp (analyticAt_inv' (hne s hs))),
    fun s hs => (analyticAt_inv' (hne s hs)).mul
      ((hpa _ (hinvb s hs)).comp (analyticAt_inv' (hne s hs))), fun s hs hs' => ?_,
    fun s hs hs' => ?_, ?_⟩
  · rw [hmG _ (hinvb s hs) (im_inv_neg hs'), inv_inv, ← mul_assoc, inv_mul_cancel₀ (hne s hs),
      one_mul]
  · rw [hpG _ (hinvb s hs) (im_inv_pos hs'), inv_inv, ← mul_assoc, inv_mul_cancel₀ (hne s hs),
      one_mul]
  · have h1 := VarN.algAt_comp_inv (inv_ne_zero hx0) halg
    have h2 := VarN.algAt_comp_inv (inv_ne_zero hx0) (algAt_id (x : ℂ)⁻¹)
    rw [inv_inv] at h1 h2
    refine (h2.fun_mul h1).congr (Eventually.of_forall fun z => ?_)
    simp only [twoPiI]
    ring

/-! ### The theorem -/

/-- **`RaysHyp 1`** (Corollary `rays`(2) on the ray `s = r`, with Proposition `continuation`, in
dimension one): unconditional. -/
theorem raysHyp_one : RaysHyp 1 := by
  intro P hN α _ μ _ f₀ C hf₀ _ hbd hmom
  obtain ⟨B, hB⟩ := hbd
  set H : ℂ → ℂ := fun s => C * cT μ f₀ s with hH
  set Gi : ℂ → ℂ := fun t => t⁻¹ * H t⁻¹ with hGi
  have hGa : ∀ t : ℂ, t.im ≠ 0 → AnalyticAt ℂ Gi t := fun t ht => by
    have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_im] at ht; exact ht rfl
    have hi : (t⁻¹).im ≠ 0 := by
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.2 ht) (Complex.normSq_pos.2 ht0).ne'
    exact (analyticAt_inv' ht0).mul (analyticAt_const.mul
      ((analyticAt_cT hf₀ hi).comp (analyticAt_inv' ht0)))
  set ρ0 : ℝ := (|B| + 1)⁻¹ with hρ0
  have hρ0p : 0 < ρ0 := by positivity
  have hser : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum P.moment t = Gi t :=
    fun t ht hti => by
      have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_im] at hti; exact hti rfl
      refine seriesSum_eq_cT hf₀ hB C hmom ?_ ht0
      have hpos : (0 : ℝ) < |B| + 1 := by positivity
      have h1 : ‖t‖ * (|B| + 1) < 1 := by
        have := mul_lt_mul_of_pos_right ht hpos
        rwa [hρ0, inv_mul_cancel₀ hpos.ne'] at this
      nlinarith [norm_nonneg t, le_abs_self B]
  obtain ⟨Ω, hfin, hloc⟩ := local_jump P hN hGa hρ0p hser
  -- the interval
  have hbad : ((fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) ⁻¹' Ωᶜ).Finite :=
    hfin.preimage fun x _ y _ h => inv_injective (Complex.ofReal_injective h)
  obtain ⟨ε, hε, -, hεB⟩ := Incl.exists_Ioo_avoid hbad one_pos
  have hdat : ∀ x ∈ Ioo 0 ε, ∃ ρs > 0, ∃ Φp Φm : ℂ → ℂ,
      AnalyticOnNhd ℂ Φp (ball (x : ℂ) ρs) ∧ AnalyticOnNhd ℂ Φm (ball (x : ℂ) ρs) ∧
      (∀ s ∈ ball (x : ℂ) ρs, 0 < s.im → Φp s = H s) ∧
      (∀ s ∈ ball (x : ℂ) ρs, s.im < 0 → Φm s = H s) ∧
      AlgAt (x : ℂ) (fun s => (Φm s - Φp s) / (2 * (Real.pi : ℂ) * Complex.I)) := by
    intro x hx
    have hxΩ : ((x⁻¹ : ℝ) : ℂ) ∈ Ω := by
      by_contra h; exact hεB x hx h
    obtain ⟨ρt, hρt, Ψm, Ψp, hma, hpa, hmG, hpG, halg⟩ := hloc _ hxΩ
    rw [Complex.ofReal_inv] at hma hpa hmG hpG halg
    obtain ⟨ρs, hρs, h1, h2, h3, h4, h5⟩ := s_local (H := H) hx.1 hρt hma hpa hmG hpG halg
    exact ⟨ρs, hρs, _, _, h1, h2, h3, h4, h5⟩
  choose! ρs hρs Φp Φm hpa hma hpH hmH halg using hdat
  obtain ⟨Hp, hHpΦ, hHpH⟩ := exists_patch (ς := 1) one_ne_zero hpa
    (fun x hx s hs h => hpH x hx s hs (by linarith))
  obtain ⟨Hm, hHmΦ, hHmH⟩ := exists_patch (ς := -1) (by norm_num) hma
    (fun x hx s hs h => hmH x hx s hs (by linarith))
  set U : Set ℂ := ⋃ x ∈ Ioo 0 ε, ball (x : ℂ) (ρs x) with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hHpa : ∀ s ∈ U, AnalyticAt ℂ Hp s := fun s hs => by
    obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 hs
    refine (hpa x hx s hsx).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hsx] with z hz using (hHpΦ x hx z hz).symm
  have hHma : ∀ s ∈ U, AnalyticAt ℂ Hm s := fun s hs => by
    obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 hs
    refine (hma x hx s hsx).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hsx] with z hz using (hHmΦ x hx z hz).symm
  have hxU : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U := fun x hx =>
    mem_iUnion₂.2 ⟨x, hx, mem_ball_self (hρs x hx)⟩
  refine ⟨ε, hε, U, Hp, Hm, hUo, hxU, fun s hs => (hHpa s hs).continuousAt.continuousWithinAt,
    fun s hs => (hHma s hs).continuousAt.continuousWithinAt,
    fun s _ h => hHpH s (by linarith), fun s _ h => hHmH s (by linarith),
    fun h => absurd h one_ne_zero, fun q hq => ?_⟩
  obtain rfl : q = 0 := by omega
  set x₁ := ε / 2 with hx₁
  have hx₁I : x₁ ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
  have hres := VarN.inI_zero_of_algAt (x₁ := x₁) (by positivity)
    (G := fun z => (Hm z - Hp z) / (2 * (Real.pi : ℂ) * Complex.I))
    (fun x hx hx' => ((hHma _ (hxU x ⟨hx, by linarith⟩)).sub
      (hHpa _ (hxU x ⟨hx, by linarith⟩))).div_const)
    ((halg x₁ hx₁I).congr (by
      filter_upwards [(isOpen_ball.eventually_mem (mem_ball_self (hρs x₁ hx₁I))).filter_mono
        nhdsWithin_le_nhds] with z hz
      rw [hHpΦ x₁ hx₁I z hz, hHmΦ x₁ hx₁I z hz]))
  exact hres

/-! ### Unconditional consequences in dimension one -/

/-- **`DensHyp 1`**, by Lemma `stieltjes`. -/
theorem densHyp_one : DensHyp 1 := densHyp_of_raysHyp raysHyp_one

theorem massHyp_of_one : ∀ q, 1 = q + 1 → MassHyp q := fun q hq => by
  obtain rfl : q = 0 := by omega
  exact massHyp_zero

/-- **Theorem C in dimension one, unconditionally**: for a measure `C · (f₀)_* μ` whose moments have
a presentation of dimension `≤ 1`, the principal part of the Mellin transform at a rational point
has at most a simple pole, with residue in `𝒮_0`. -/
theorem thmC_polar_one (P : SemialgPair) (hN : ∀ i, P.N i ≤ 1) {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ)
    (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) (β : ℚ)
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    (A : ℕ → ℂ) (J : ℕ)
    (hpol : (fun w : ℝ => C * (∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ) - polarPart A J w)
      =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ)) :
    ∀ j ≤ J, A j ∈ saSpan (1 - (j + 1)) ∧ (1 < j + 1 → A j = 0) :=
  thmC_polar densHyp_one massHyp_of_one P hN μ hf₀ hpos hb C hmom β hint A J hpol

/-- **`π^r binom(2m, m)^k` has no presentation of dimension `≤ 1` when `r ≥ 2`**, unconditionally. -/
theorem binom_not_pres_one {r k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ¬ HasPres 1 (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) := fun h => by
  have := binom_level hk densHyp_one massHyp_of_one h
  omega

theorem catalan_not_pres_one {r k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ¬ HasPres 1 (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) := fun h => by
  have := catalan_level hk densHyp_one massHyp_of_one h
  omega

end SemialgMoments.ArithVar
