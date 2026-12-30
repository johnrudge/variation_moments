module

public import SemialgMoments.ThmE.Analytic.AlgNils
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import SemialgMoments.Monodromy.Continuation

/-!
# Continuation of logarithms

`cont_log_path`: if `G` is a continuation along `δ` which does not vanish on the path, a
logarithm continues along `δ`: there is a continuation `F` with `exp ∘ F = G`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval Real
open scoped Classical

namespace SemialgMoments.ThmE.LogN

open SemialgMoments.Monodromy

theorem IsContinuation.exp {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F) :
    IsContinuation γ fun s z => cexp (F s z) :=
  ⟨fun t => (hF.analyticAt t).cexp, fun t => (hF.locally_eq t).mono fun s hs =>
    hs.fun_comp cexp⟩

/-- Two continuous functions with the same exponential, equal at a point, agree near it. -/
theorem eventuallyEq_of_exp {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {a : X} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : ∀ᶠ z in 𝓝 a, cexp (f z) = cexp (g z)) (ha : f a = g a) : f =ᶠ[𝓝 a] g := by
  have hd : ContinuousAt (fun z => f z - g z) a := hf.sub hg
  have hsmall : ∀ᶠ z in 𝓝 a, ‖f z - g z‖ < 2 * π := by
    exact hd.norm.eventually (gt_mem_nhds (show ‖f a - g a‖ < 2 * π by
      rw [ha, sub_self, norm_zero]; positivity))
  filter_upwards [he, hsmall] with z h1 h2
  have h3 : cexp (f z - g z) = 1 := by rw [Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
  have hn0 : n = 0 := by
    by_contra hne
    rw [hn] at h2
    have : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
      simp [norm_mul, Complex.norm_I, abs_of_pos pi_pos]
    rw [this] at h2
    have h1' : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith [pi_pos]
  rw [hn0] at hn
  simpa [sub_eq_zero] using hn

/-- A local logarithm of a nonvanishing analytic function. -/
def locLog (G : ℂ → ℂ) (a lam : ℂ) : ℂ → ℂ := fun z => lam + Complex.log (G z / G a)

theorem locLog_spec {G : ℂ → ℂ} {a lam : ℂ} (hG : AnalyticAt ℂ G a) (h0 : G a ≠ 0)
    (hlam : cexp lam = G a) :
    AnalyticAt ℂ (locLog G a lam) a ∧ locLog G a lam a = lam ∧
      ∀ᶠ z in 𝓝 a, cexp (locLog G a lam z) = G z := by
  have hc : ContinuousAt (fun z => G z / G a) a := hG.continuousAt.div_const _
  have h1 : G a / G a ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
  have hev : ∀ᶠ z in 𝓝 a, G z / G a ∈ slitPlane := hc.eventually (isOpen_slitPlane.mem_nhds h1)
  refine ⟨analyticAt_const.add ((AnalyticAt.div_const hG).clog h1), by simp [locLog, div_self h0], ?_⟩
  filter_upwards [hev] with z hz
  have hz0 : G z / G a ≠ 0 := slitPlane_ne_zero hz
  rw [locLog, Complex.exp_add, Complex.exp_log hz0, hlam]
  field_simp

theorem continuous_eval_path {γ : I → ℂ} (hγ : Continuous γ) {G : I → ℂ → ℂ}
    (hG : IsContinuation γ G) : Continuous fun s => G s (γ s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : ContinuousAt (fun s' => G s (γ s')) s :=
    ((hG.analyticAt s).continuousAt).comp hγ.continuousAt
  refine h1.congr ?_
  filter_upwards [hG.locally_eq s] with s' hs'
  exact (hs'.self_of_nhds).symm

/-- **Logarithms continue along paths avoiding zeros.** -/
theorem cont_log_path {γ : I → ℂ} (hγ : Continuous γ) {G : I → ℂ → ℂ} (hG : IsContinuation γ G)
    (hne : ∀ s, G s (γ s) ≠ 0) {lam : ℂ} (hlam : cexp lam = G 0 (γ 0)) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 (γ 0) = lam ∧
      ∀ s, ∀ᶠ z in 𝓝 (γ s), cexp (F s z) = G s z := by
  set gp : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨G s (γ s), hne s⟩, (continuous_eval_path hγ hG).subtype_mk _⟩
  obtain ⟨Λ, hΛ, hΛ0⟩ := isCoveringMap_exp.exists_path_lifts gp lam (Subtype.ext hlam.symm)
  have hΛe : ∀ s, cexp (Λ s) = G s (γ s) := fun s => congrArg Subtype.val (congrFun hΛ s)
  set F : I → ℂ → ℂ := fun s => locLog (G s) (γ s) (Λ s)
  have hspec := fun s => locLog_spec (hG.analyticAt s) (hne s) (hΛe s)
  refine ⟨F, ⟨fun s => (hspec s).1, fun s => ?_⟩, (hspec 0).2.1.trans hΛ0, fun s => (hspec s).2.2⟩
  -- local agreement
  have hcontΛ : ContinuousAt (fun s' => Λ s') s := Λ.continuous.continuousAt
  have hcontF : ContinuousAt (fun s' => F s (γ s')) s :=
    ((hspec s).1.continuousAt).comp hγ.continuousAt
  have hval : ∀ᶠ s' in 𝓝 s, F s (γ s') = Λ s' := by
    have hev1 : ∀ᶠ s' in 𝓝 s, cexp (F s (γ s')) = cexp (Λ s') := by
      filter_upwards [hγ.continuousAt.eventually (hspec s).2.2, hG.locally_eq s] with s' h1 h2
      rw [h1, hΛe, h2.self_of_nhds]
    exact eventuallyEq_of_exp hcontF hcontΛ hev1 (hspec s).2.1
  -- the germs of `F s'` and `F s` agree near `γ s'`
  have hnear : ∀ᶠ s' in 𝓝 s, ∀ᶠ z in 𝓝 (γ s'), cexp (F s z) = G s z :=
    hγ.continuousAt.eventually (hspec s).2.2.eventually_nhds
  filter_upwards [hval, hnear, hG.locally_eq s,
    hγ.continuousAt.eventually (hspec s).1.eventually_analyticAt] with s' h1 h2 h3 h4
  refine eventuallyEq_of_exp (hspec s').1.continuousAt h4.continuousAt ?_ ?_
  · filter_upwards [(hspec s').2.2, h2, h3] with z a1 a2 a3
    rw [a1, a2, a3]
  · exact (hspec s').2.1.trans h1.symm

end SemialgMoments.ThmE.LogN
