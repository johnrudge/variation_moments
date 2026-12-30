module

public import SemialgMoments.ThmE.Analytic.NilsRing
public import SemialgMoments.Monodromy.Singular
public import SemialgMoments.Monodromy.Continuation

/-!
# Algebraic functions are of Nilsson class

Let `p(z, w)` have finite singular set inside `S`. A germ `f` at a regular point `t₀`, with
`p(z, f(z)) = 0`, continues along every path avoiding `S` (`cont_of_root`). Every continuation
to a punctured neighbourhood of a puncture or of `∞` is, in the logarithmic coordinate, a
convergent Puiseux series in `exp (w / e)` (`nilsAt_puiseux`), hence Nilsson. So `f` lies in the
Nilsson ring (`root_mem_NR`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial unitInterval LaurentSeries
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ} {p : ℂ[X][X]}

/-! ### Continuation of algebraic germs -/

theorem cont_of_root (hreg : (Regular p)ᶜ ⊆ S) (ht₀ : t₀ ∉ S) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f t₀) (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (f z) = 0) :
    Cont S t₀ f := by
  have hreg' : ∀ z, z ∉ S → z ∈ Regular p := fun z hz => by
    by_contra h; exact hz (hreg h)
  refine ⟨hf, fun x δ hδ => ?_⟩
  let γ : C(I, Regular p) := ⟨fun t => ⟨δ t, hreg' _ (hδ t)⟩, by fun_prop⟩
  let e : Curve p := ⟨(t₀, f t₀), hreg' t₀ ht₀, hroot.self_of_nhds⟩
  have h0 : γ 0 = e.proj := Subtype.ext (by simp [γ, e, Curve.proj])
  obtain ⟨F, hF, hF0, -⟩ := SemialgMoments.Monodromy.exists_continuation γ e h0
  refine ⟨F, hF, ?_⟩
  rw [hF0]
  exact (e.branch_unique hf.continuousAt rfl hroot).symm

/-- `z ↦ p(z, F z)` as a continuation. -/
theorem isContinuation_spec {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F) :
    IsContinuation γ (fun t z => (spec p z).eval (F t z)) := by
  have hrw : ∀ t, (fun z => (spec p z).eval (F t z)) =
      fun z => ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n).eval z * F t z ^ n :=
    fun t => funext fun z => spec_eval z (F t z)
  constructor
  · intro t
    rw [hrw]
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      ((p.coeff n).differentiable.analyticAt _).mul ((hF.analyticAt t).pow n)
  · intro t
    filter_upwards [hF.locally_eq t] with s hs
    filter_upwards [hs] with z hz
    simp only [hz]

/-- Continuations of root germs are root germs. -/
theorem root_of_continuation {γ : I → ℂ} (hγ : Continuous γ) {F : I → ℂ → ℂ}
    (hF : IsContinuation γ F) (h0 : ∀ᶠ z in 𝓝 (γ 0), (spec p z).eval (F 0 z) = 0) (t : I) :
    ∀ᶠ z in 𝓝 (γ t), (spec p z).eval (F t z) = 0 := by
  have := (isContinuation_spec (p := p) hF).eventuallyEq hγ
    (isContinuation_const (f := 0) fun _ => analyticAt_const) (t₀ := 0) h0 t
  exact this

/-! ### Laurent series in the logarithmic coordinate -/

theorem nils_of_represents {s : ℂ⸨X⸩} {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hs : Represents s r f)
    {e : ℕ} (he : 0 < e) : Nils (fun w => f (cexp (w / e))) := by
  obtain ⟨g, hg, hfg, -⟩ := hs.normal
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  have hgb : AnalyticOnNhd ℂ g (ball 0 r') := fun z hz => hg z (ball_subset_ball (min_le_left _ _) hz)
  have hcut : ∀ w : ℂ, w.re < e * Real.log r' → cexp (w / e) ∈ punctured r := by
    intro w hw
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp]
    have : (w / e).re = w.re / e := by simp [Complex.div_re]; field_simp
    rw [this]
    have hepos : (0 : ℝ) < e := by exact_mod_cast he
    calc Real.exp (w.re / e) < Real.exp (Real.log r') := by
          apply Real.exp_lt_exp.2; rw [div_lt_iff₀ hepos]; linarith
      _ = r' := Real.exp_log hr'
      _ ≤ r := min_le_left _ _
  have hmem : ∀ w : ℂ, w.re < e * Real.log r' → cexp (w / e) ∈ ball (0 : ℂ) r' := by
    intro w hw
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have : (w / e).re = w.re / e := by simp [Complex.div_re]; field_simp
    rw [this]
    have hepos : (0 : ℝ) < e := by exact_mod_cast he
    calc Real.exp (w.re / e) < Real.exp (Real.log r') := by
          apply Real.exp_lt_exp.2; rw [div_lt_iff₀ hepos]; linarith
      _ = r' := Real.exp_log hr'
  have hpow : ∀ w : ℂ, cexp (w / e) ^ s.order = cexp ((s.order : ℂ) * (w / e)) :=
    fun w => (Complex.exp_int_mul _ _).symm
  rcases le_or_gt 0 s.order with hord | hord
  · -- holomorphic at the puncture
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hord
    refine ⟨⟨e, he, 0, Polynomial.C (fun q => q ^ n * g q), r', hr', min_le_right _ _,
      CoeffAn.C ((analyticOnNhd_id.pow n).mul hgb), e * Real.log r', fun w hw => ?_⟩⟩
    simp only [ev_C, Nat.cast_zero, zero_div, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [hfg (hcut w hw)]
    simp only [hn, zpow_natCast]
  · -- a pole of order `N`
    obtain ⟨N, hN⟩ := Int.exists_eq_neg_ofNat hord.le
    refine ⟨⟨e, he, N, Polynomial.C g, r', hr', min_le_right _ _, CoeffAn.C hgb,
      e * Real.log r', fun w hw => ?_⟩⟩
    simp only [ev_C]
    rw [hfg (hcut w hw)]
    show cexp (w / e) ^ s.order * g (cexp (w / e)) = _
    rw [hpow, hN]
    congr 2
    push_cast; ring

/-- A continuous function which near `w₀` always equals one of finitely many continuous
functions, which are distinct at `w₀`, equals one of them near `w₀`. -/
theorem eventuallyEq_of_choice {ι : Type*} (T : Finset ι) (h : ι → ℂ → ℂ) {w₀ : ℂ}
    (hc : ∀ i ∈ T, ContinuousAt (h i) w₀) (hinj : Set.InjOn (fun i => h i w₀) T) {g : ℂ → ℂ}
    (hg : ContinuousAt g w₀) (hmem : ∀ᶠ w in 𝓝 w₀, ∃ i ∈ T, g w = h i w) {j : ι} (hj : j ∈ T)
    (h0 : g w₀ = h j w₀) : g =ᶠ[𝓝 w₀] h j := by
  have hne : ∀ᶠ w in 𝓝 w₀, ∀ i ∈ T, i ≠ j → g w ≠ h i w := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hcc : ContinuousAt (fun w => g w - h i w) w₀ := hg.sub (hc i hi)
      have hne0 : g w₀ - h i w₀ ≠ 0 := by
        rw [h0]; exact sub_ne_zero.mpr fun h' => hij (hinj hi hj h'.symm)
      filter_upwards [hcc.eventually_ne hne0] with w hw _ using sub_ne_zero.mp hw
  filter_upwards [hne, hmem] with w hw hm
  obtain ⟨i, hi, hgi⟩ := hm
  by_cases hij : i = j
  · rw [hgi, hij]
  · exact absurd hgi (hw i hi hij)

/-! ### Puiseux expansions give Nilsson functions -/

theorem tau_pow {e : ℕ} (he : 0 < e) (w : ℂ) : cexp (w / e) ^ e = cexp w := by
  rw [← Complex.exp_nat_mul]; congr 1
  have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp

theorem norm_tau {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w.re < e * Real.log r) :
    ‖cexp (w / e)‖ < r := by
  rw [Complex.norm_exp]
  have : (w / e).re = w.re / e := by simp [Complex.div_re]; field_simp
  rw [this]
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  calc Real.exp (w.re / e) < Real.exp (Real.log r) := by
        apply Real.exp_lt_exp.2; rw [div_lt_iff₀ hepos]; linarith
    _ = r := Real.exp_log hr

/-- **Algebraic germs are Nilsson at a puncture.** -/
theorem nilsAt_puiseux {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ} (D : PuiseuxData p ι γ)
    (hDreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    (hSe : ∃ c : ℝ, ∀ w : ℂ, w.re < c → γ (cexp w) ∉ S)
    (hch : Continuous fun w => γ (cexp w)) {φ : O S t₀}
    (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (rep φ z) = 0) :
    NilsAt φ (fun w => γ (cexp w)) := by
  obtain ⟨c₁, hc₁⟩ := hSe
  set e : ℕ := (D.e : ℕ)
  have he : 0 < e := D.e.pos
  set c := min c₁ (e * Real.log D.r)
  set τ : ℂ → ℂ := fun w => cexp (w / e)
  have hτc : Continuous τ := by fun_prop
  have hτ0 : ∀ w, τ w ≠ 0 := fun w => Complex.exp_ne_zero _
  have hτr : ∀ w : ℂ, w.re < c → ‖τ w‖ < D.r := fun w hw =>
    norm_tau he D.pos (lt_of_lt_of_le hw (min_le_right _ _))
  have hτe : ∀ w, γ (τ w ^ e) = γ (cexp w) := fun w => by simp only [τ, tau_pow he]
  refine ⟨c, fun w hw => hc₁ w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hend := root_of_continuation (p := p) δ.continuous hF
    (by rw [δ.source]; filter_upwards [hF0, hroot] with z h1 h2; rw [h1]; exact h2) 1
  rw [δ.target] at hend
  set g : ℂ → ℂ := F 1 ∘ fun w => γ (cexp w)
  set T := (puiseuxRoots p ι D.e).toFinset
  have hopen : ∀ᶠ w in 𝓝 w₀, w.re < c :=
    (isOpen_lt continuous_re continuous_const).mem_nhds hw₀
  have hmem : ∀ᶠ w in 𝓝 w₀, ∃ s ∈ T, g w = s.sumAt (τ w) := by
    filter_upwards [hch.continuousAt.eventually hend, hopen] with w hw hwc
    have hreg := hDreg (τ w) (hτ0 w) (hτr w hwc)
    rw [hτe] at hreg
    have hw' : (spec p (γ (τ w ^ (D.e : ℕ)))).eval (g w) = 0 := by
      rw [hτe]; exact hw
    obtain ⟨s, hs, hsv⟩ := D.exists_eq_sumAt (hτ0 w) (hτr w hwc) (by rw [hτe]; exact hreg.1) hw'
    exact ⟨s, Multiset.mem_toFinset.2 hs, hsv⟩
  obtain ⟨s₀, hs₀, h0⟩ := hmem.self_of_nhds
  have hs₀' : s₀ ∈ puiseuxRoots p ι D.e := Multiset.mem_toFinset.1 hs₀
  have hpunct : ∀ w : ℂ, w.re < c → τ w ∈ punctured D.r := fun w hw => ⟨hτ0 w, hτr w hw⟩
  have hanal : ∀ s ∈ puiseuxRoots p ι D.e, ∀ w : ℂ, w.re < c →
      AnalyticAt ℂ (fun w => s.sumAt (τ w)) w := fun s hs w hw =>
    ((D.represents s hs).analyticOnNhd _ (hpunct w hw)).comp
      ((analyticAt_id.div_const (c := (e : ℂ))).cexp)
  have hinj : Set.InjOn (fun s : ℂ⸨X⸩ => s.sumAt (τ w₀)) T := by
    intro s₁ h₁ s₂ h₂ h12
    have hreg := hDreg (τ w₀) (hτ0 w₀) (hτr w₀ hw₀)
    have hnd := nodup_roots hreg.2
    rw [D.roots_spec (hτ0 w₀) (hτr w₀ hw₀) hreg.1] at hnd
    exact Multiset.inj_on_of_nodup_map hnd s₁ (Multiset.mem_toFinset.1 h₁) s₂
      (Multiset.mem_toFinset.1 h₂) h12
  have hgc : ContinuousAt g w₀ := by
    have := (hF.analyticAt 1).continuousAt
    rw [δ.target] at this
    exact ContinuousAt.comp (g := F 1) (f := fun w => γ (cexp w)) this hch.continuousAt
  have heq := eventuallyEq_of_choice T (fun s w => s.sumAt (τ w))
    (fun s hs => (hanal s (Multiset.mem_toFinset.1 hs) w₀ hw₀).continuousAt) hinj hgc hmem hs₀ h0
  refine ⟨fun w => s₀.sumAt (τ w), nils_of_represents D.pos (D.represents s₀ hs₀') he,
    fun w hw => hanal s₀ hs₀' w hw, heq⟩

theorem continuous_chartAt (c : ℂ) : Continuous (chartAt c) := (differentiable_chartAt c).continuous

theorem continuous_chartInf : Continuous chartInf := differentiable_chartInf.continuous

/-- **Algebraic germs lie in the Nilsson ring.** -/
theorem root_mem_NR (hS : S.Finite) (hreg : (Regular p)ᶜ ⊆ S) {φ : O S t₀}
    (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (rep φ z) = 0) : φ ∈ NR t₀ hS := by
  have hfin : (Regular p)ᶜ.Finite := hS.subset hreg
  refine ⟨fun c _ => ?_, ?_⟩
  · obtain ⟨D, hD⟩ := exists_puiseuxData_regular_at hfin c
    exact nilsAt_puiseux D hD (chartAt_avoid hS c) (continuous_chartAt c) hroot
  · obtain ⟨D, hD⟩ := exists_puiseuxData_regular_infty hfin
    exact nilsAt_puiseux D hD (chartInf_avoid hS) continuous_chartInf hroot

/-- An algebraic germ as an element of the Nilsson ring. -/
def algN (hS : S.Finite) (hreg : (Regular p)ᶜ ⊆ S) (ht₀ : t₀ ∉ S) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f t₀) (hroot : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (f z) = 0) : NR t₀ hS :=
  ⟨Analytic.mk (cont_of_root hreg ht₀ hf hroot), root_mem_NR hS hreg (by
    filter_upwards [rep_mk (cont_of_root hreg ht₀ hf hroot), hroot] with z h1 h2
    rw [h1]; exact h2)⟩

end SemialgMoments.ThmE.Analytic
