module

public import SemialgMoments.Families.RayZ3
public import SemialgMoments.New.RaysOne

/-!
# `RaysHyp n`, I: continuation from a half-plane

* `isPreconnected_half_diff`: a half-plane minus a finite set is preconnected.
* `BranchSys.propagate`: membership in a local system spreads over a preconnected open set on
  which the function is analytic.
* `local_cont`: a function analytic on a half-plane whose germs there lie in a local system has, at
  a real point of the system's domain, a continuation across the axis lying in the system.
* `inv_local`: the passage `t ↔ s = 1/t` for such continuations.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric

namespace SemialgMoments.ArithVar.VarN

/-- **A half-plane minus a finite set is preconnected.** -/
theorem isPreconnected_half_diff {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected ({t : ℂ | 0 < ς * t.im} \ S) := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  set φ : ℂ → ℂ := fun z => (z.re : ℂ) + ((ς * Real.exp z.im : ℝ) : ℂ) * I with hφ
  have hφc : Continuous φ := by
    refine (continuous_ofReal.comp continuous_re).add ?_
    exact (continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_im))).mul
      continuous_const
  have hre : ∀ z, (φ z).re = z.re := fun z => by simp only [hφ, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
  have him : ∀ z, (φ z).im = ς * Real.exp z.im := fun z => by simp only [hφ, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
  have hinj : Function.Injective φ := by
    intro z w h
    apply Complex.ext
    · rw [← hre z, ← hre w, h]
    · have h1 : ς * Real.exp z.im = ς * Real.exp w.im := by rw [← him z, ← him w, h]
      have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
      exact Real.exp_injective (mul_left_cancel₀ hς0 h1)
  have hcount : (φ ⁻¹' S).Countable := hS.countable.preimage hinj
  have hconn : IsConnected (φ ⁻¹' S)ᶜ :=
    hcount.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : φ '' (φ ⁻¹' S)ᶜ = {t : ℂ | 0 < ς * t.im} \ S := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, hz⟩
      show 0 < ς * (φ z).im
      rw [him, ← mul_assoc, hς2, one_mul]; exact Real.exp_pos _
    · rintro ⟨ht, htS⟩
      have ht' : 0 < ς * t.im := ht
      refine ⟨(t.re : ℂ) + ((Real.log (ς * t.im) : ℝ) : ℂ) * I, ?_, ?_⟩
      · show φ _ ∉ S
        have : φ ((t.re : ℂ) + ((Real.log (ς * t.im) : ℝ) : ℂ) * I) = t := by
          apply Complex.ext
          · rw [hre]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
          · rw [him]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
            rw [Real.exp_log ht', ← mul_assoc, hς2, one_mul]
        rw [this]; exact htS
      · apply Complex.ext
        · rw [hre]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
        · rw [him]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
          rw [Real.exp_log ht', ← mul_assoc, hς2, one_mul]
  rw [← himg]
  exact (hconn.image φ hφc.continuousOn).isPreconnected

variable {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop}

/-- **Propagation in a local system** over a preconnected open set. -/
theorem BranchSys.propagate (hB : BranchSys Ω B) {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hVΩ : V ⊆ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {s₀ : ℂ}
    (hs₀ : s₀ ∈ V) (h0 : B s₀ f) : ∀ s ∈ V, B s f := by
  set u : Set ℂ := {s | s ∈ V ∧ B s f} with hu
  set v : Set ℂ := {s | s ∈ V ∧ ¬ B s f} with hv
  have huo : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro s ⟨hsV, hsB⟩
    obtain ⟨ρ, hρ, hball, hall⟩ := hB.ball_all hVo hf hsV (hVΩ hsV)
    exact ⟨ρ, hρ, fun s' hs' => ⟨hball hs', hall s (mem_ball_self hρ) hsB s' hs'⟩⟩
  have hvo : IsOpen v := by
    rw [Metric.isOpen_iff]
    rintro s ⟨hsV, hsB⟩
    obtain ⟨ρ, hρ, hball, hall⟩ := hB.ball_all hVo hf hsV (hVΩ hsV)
    exact ⟨ρ, hρ, fun s' hs' => ⟨hball hs', fun h => hsB (hall s' hs' h s (mem_ball_self hρ))⟩⟩
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro s ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hcov : V ⊆ u ∪ v := fun s hs => by
    by_cases h : B s f
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  have hsub := hVc.subset_left_of_subset_union huo hvo hdisj hcov ⟨s₀, hs₀, hs₀, h0⟩
  exact fun s hs => (hsub hs).2

/-- **A continuation across a real point** from one half-plane, inside a local system. -/
theorem local_cont (hB : BranchSys Ω B) (hfin : Ωᶜ.Finite) {G : ℂ → ℂ} {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) (hGa : ∀ t : ℂ, 0 < ς * t.im → AnalyticAt ℂ G t)
    (hG : ∀ t ∈ Ω, 0 < ς * t.im → B t G) {t₁ : ℝ} (ht₁ : (t₁ : ℂ) ∈ Ω) :
    ∃ r > 0, ∃ Ψ : ℂ → ℂ, AnalyticOnNhd ℂ Ψ (ball (t₁ : ℂ) r) ∧
      (∀ s ∈ ball (t₁ : ℂ) r, 0 < ς * s.im → Ψ s = G s) ∧ B t₁ Ψ := by
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨r, hr, hloc⟩ := hB.loc _ ht₁
  -- a point of `Ω` in the upper (`ς`) half of the ball
  set pt : ℝ → ℂ := fun c => (t₁ : ℂ) + ((ς * c : ℝ) : ℂ) * I with hpt
  have hbad : {c : ℝ | pt c ∉ Ω}.Finite := by
    refine (hfin.preimage fun c _ c' _ h => ?_)
    have h1 : (pt c).im = (pt c').im := congrArg Complex.im h
    simp only [hpt, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self] at h1
    have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
    exact mul_left_cancel₀ hς0 h1
  obtain ⟨ε, hε, hεr, hεB⟩ := Incl.exists_Ioo_avoid hbad hr
  set c := ε / 2 with hc
  have hcI : c ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
  have hsΩ : pt c ∈ Ω := by
    have := hεB c hcI
    simpa only [mem_ofPred_eq, not_not] using this
  have hsb : pt c ∈ ball (t₁ : ℂ) r := by
    rw [mem_ball, dist_eq_norm, hpt, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_mul, hς1, one_mul, abs_of_pos hcI.1]
    linarith [hcI.2]
  have hsh : 0 < ς * (pt c).im := by
    simp only [hpt, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul, sub_self]
    rw [← mul_assoc, hς2, one_mul]; exact hcI.1
  obtain ⟨f', hf'a, hf'e, hf'B⟩ := hloc _ hsb G (hG _ hsΩ hsh)
  refine ⟨r, hr, f', hf'a, fun s hs hsh' => ?_, hf'B _ (mem_ball_self hr)⟩
  set W := ball (t₁ : ℂ) r ∩ {t : ℂ | 0 < ς * t.im} with hW
  have hWc : Convex ℝ W := (convex_ball _ _).inter (ArithVar.convex_half ς)
  have hGW : AnalyticOnNhd ℂ G W := fun z hz => hGa z hz.2
  have hev : f' =ᶠ[𝓝 (pt c)] G := hf'e
  exact (hf'a.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hGW
    hWc.isPreconnected ⟨hsb, hsh⟩ hev ⟨hs, hsh'⟩

/-- **The passage `t ↔ s = 1/t`** for a continuation from a half-plane. -/
theorem inv_local {x : ℝ} (hx : 0 < x) {ρt : ℝ} (hρt : 0 < ρt) {Ψ H : ℂ → ℂ} {ς : ℝ}
    (hΨ : AnalyticOnNhd ℂ Ψ (ball (x : ℂ)⁻¹ ρt))
    (hΨG : ∀ s ∈ ball (x : ℂ)⁻¹ ρt, 0 < ς * s.im → Ψ s = s⁻¹ * H s⁻¹) :
    ∃ ρs > 0, (∀ s ∈ ball (x : ℂ) ρs, s ≠ 0 ∧ s⁻¹ ∈ ball (x : ℂ)⁻¹ ρt) ∧
      AnalyticOnNhd ℂ (fun s => s⁻¹ * Ψ s⁻¹) (ball (x : ℂ) ρs) ∧
      ∀ s ∈ ball (x : ℂ) ρs, 0 < (-ς) * s.im → s⁻¹ * Ψ s⁻¹ = H s := by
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
  refine ⟨ρs, hρsp, fun s hs => ⟨hne s hs, hinvb s hs⟩, fun s hs =>
    (analyticAt_inv (hne s hs)).mul ((hΨ _ (hinvb s hs)).comp (analyticAt_inv (hne s hs))),
    fun s hs hs' => ?_⟩
  have hs0 := hne s hs
  have him : 0 < ς * (s⁻¹).im := by
    rw [Complex.inv_im]
    have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs0
    rw [mul_div_assoc', lt_div_iff₀ hn, zero_mul]
    linarith
  rw [hΨG _ (hinvb s hs) him, inv_inv, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]

end SemialgMoments.ArithVar.VarN
