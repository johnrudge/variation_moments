module

public import SemialgMoments.Families.LiftQuot

/-!
# Lemma lift: analytic function algebras on a connected open `Ω ⊆ ℝ^p`

* `anC Ω`: the `ℂ`-algebra of restrictions to `Ω` of complex-valued real-analytic functions;
  `anC_isDomain`.
* **`glue_quot`**: if `f, g` are analytic on `Ω`, `g ≢ 0`, and `f / g` is integral over the
  analytic functions, then `f = h g` with `h` analytic on `Ω` (local quotients from
  `analytic_of_integral_quot_p`, glued by uniqueness of limits).
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.Families.LiftFun

variable {p : ℕ}

/-- Complex-valued analytic functions on `Ω`. -/
def anC (Ω : Set (Fin p → ℝ)) : Subalgebra ℂ (Ω → ℂ) where
  carrier := {h | ∃ F : (Fin p → ℝ) → ℂ, AnalyticOnNhd ℝ F Ω ∧ ∀ x : Ω, h x = F x}
  mul_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F * G, fun x hx => (hF x hx).mul (hG x hx), fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F + G, fun x hx => (hF x hx).add (hG x hx), fun x => by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨fun _ => r, fun _ _ => analyticAt_const, fun x => rfl⟩

theorem mem_anC {Ω : Set (Fin p → ℝ)} {h : Ω → ℂ} :
    h ∈ anC Ω ↔ ∃ F : (Fin p → ℝ) → ℂ, AnalyticOnNhd ℝ F Ω ∧ ∀ x : Ω, h x = F x := Iff.rfl

theorem anC_eq_zero {Ω : Set (Fin p → ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {F : (Fin p → ℝ) → ℂ} (hF : AnalyticOnNhd ℝ F Ω) {c : Fin p → ℝ} (hc : c ∈ Ω)
    (hev : ∀ᶠ z in 𝓝 c, F z = 0) : ∀ x ∈ Ω, F x = 0 :=
  fun x hx => hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hc hev hx

theorem anC_isDomain {Ω : Set (Fin p → ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) : IsDomain (anC Ω) := by
  have : Nontrivial (anC Ω) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := hne
    have := congrArg (fun a : anC Ω => (a : Ω → ℂ) ⟨x, hx⟩) h
    simp at this
  have : NoZeroDivisors (anC Ω) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨F, hF, ha⟩ := a.2
    obtain ⟨G, hG, hb⟩ := b.2
    have hFG : ∀ x ∈ Ω, F x * G x = 0 := fun x hx => by
      have := congrArg (fun c : anC Ω => (c : Ω → ℂ) ⟨x, hx⟩) hab
      simpa [ha, hb] using this
    rcases LiftRing.eq_zero_or_eq_zero_of_mul_eq_zero' hΩ hΩc hF hG hFG with h | h
    · left; ext x; simp [ha, h x x.2]
    · right; ext x; simp [hb, h x x.2]
  exact NoZeroDivisors.to_isDomain _

/-- Two functions continuous at `y` with `f = hᵢ g` near `y`, `g` not locally zero, agree at `y`. -/
theorem quot_unique {f g h₁ h₂ : (Fin p → ℝ) → ℂ} {y : Fin p → ℝ}
    (hgy : ¬ ∀ᶠ z in 𝓝 y, g z = 0) (h₁c : ContinuousAt h₁ y) (h₂c : ContinuousAt h₂ y)
    (e₁ : ∀ᶠ z in 𝓝 y, f z = h₁ z * g z) (e₂ : ∀ᶠ z in 𝓝 y, f z = h₂ z * g z) :
    h₁ y = h₂ y := by
  set s := {z | g z ≠ 0}
  have hcl : y ∈ closure s := by
    rw [mem_closure_iff_frequently]
    exact Filter.not_eventually.1 hgy
  haveI : (𝓝[s] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have heq : h₁ =ᶠ[𝓝[s] y] h₂ := by
    filter_upwards [nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds e₂, self_mem_nhdsWithin]
      with z hz1 hz2 hz
    exact mul_right_cancel₀ hz (hz1.symm.trans hz2)
  exact tendsto_nhds_unique (h₁c.tendsto.mono_left nhdsWithin_le_nhds)
    ((h₂c.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)

/-- **Global analytic quotient.** -/
theorem glue_quot {Ω : Set (Fin p → ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {d : ℕ}
    {f g : (Fin p → ℝ) → ℂ} {a : Fin d → (Fin p → ℝ) → ℂ}
    (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω) (hg0 : ∃ x ∈ Ω, g x ≠ 0)
    (ha : ∀ i, AnalyticOnNhd ℝ (a i) Ω)
    (hrel : ∀ x ∈ Ω, f x ^ d + ∑ i, a i x * f x ^ (i : ℕ) * g x ^ (d - i) = 0) :
    ∃ h : (Fin p → ℝ) → ℂ, AnalyticOnNhd ℝ h Ω ∧ ∀ x ∈ Ω, f x = h x * g x := by
  have hgn : ∀ c ∈ Ω, ¬ ∀ᶠ z in 𝓝 c, g z = 0 := by
    intro c hc hev
    obtain ⟨x, hx, hgx⟩ := hg0
    exact hgx (anC_eq_zero hΩ hΩc hg hc hev x hx)
  have loc : ∀ c ∈ Ω, ∃ h : (Fin p → ℝ) → ℂ, AnalyticAt ℝ h c ∧
      ∀ᶠ z in 𝓝 c, f z = h z * g z := fun c hc =>
    LiftQuot.analytic_of_integral_quot_p (hf c hc) (hg c hc) (hgn c hc) (fun i => ha i c hc)
      (Filter.eventually_of_mem (hΩ.mem_nhds hc) hrel)
  choose! H hH hHe using loc
  refine ⟨fun y => H y y, fun c hc => ?_, fun y hy => (hHe y hy).self_of_nhds⟩
  have : (fun y => H y y) =ᶠ[𝓝 c] H c := by
    filter_upwards [hΩ.mem_nhds hc, (hH c hc).eventually_analyticAt,
      (hHe c hc).eventually_nhds] with y hy han hev
    exact quot_unique (hgn y hy) (hH y hy).continuousAt han.continuousAt (hHe y hy) hev
  exact (hH c hc).congr this.symm

end SemialgMoments.Families.LiftFun
