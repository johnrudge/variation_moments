module

public import SemialgMoments.New.CurveContour
public import SemialgMoments.New.BranchClaimStatement

/-!
# Continuation of the moment generating function of analytic arcs

`momGen φ ρ a b t = ∫ x in a..b, ρ(x) / (1 - t φ(x))` is the generating function
`Σ_m t^m ∫_a^b φ^m ρ` of the moments of the arc.  For `t ≠ 0` it is `t⁻¹ · cau(t⁻¹)`
(`momGen_eq`), so `ArcData.cau_continuation` transfers:

* `ArcData.momGen_continuation`: along every path `γ` in `ℂ \ {0}` whose inverse avoids the
  exceptional set, `momGen` continues, with terminal germ
  `momGen t + t⁻¹ · g(t⁻¹)`, `g ∈ 2πi · ℤ⟨branches of p at 1/γ(1)⟩`.
* `sum_momGen_continuation`: the same for `R + Σ_k momGen_k` with `R` holomorphic along the path
  (the rational part) – the shape of the moment series of a one-variable pair after the
  decomposition into analytic arcs (`OneVarArcDecomp` in `New/OneVarPieces.lean`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy

/-- Transport of a continuation under `t ↦ 1/t`, with the factor `1/t`. -/
theorem isContinuation_inv {γ : I → ℂ} {F : I → ℂ → ℂ} (h0 : ∀ t, γ t ≠ 0)
    (hF : IsContinuation (fun t => (γ t)⁻¹) F) :
    IsContinuation γ fun t z => z⁻¹ * F t z⁻¹ where
  analyticAt t := (analyticAt_inv (h0 t)).mul
    (AnalyticAt.comp (g := F t) (f := Inv.inv) (hF.analyticAt t) (analyticAt_inv (h0 t)))
  locally_eq t := (hF.locally_eq t).mono fun s hs =>
    ((continuousAt_inv₀ (h0 s)).tendsto.eventually hs).mono fun z hz => by
      change z⁻¹ * F s z⁻¹ = z⁻¹ * F t z⁻¹
      rw [hz]

/-- The moment generating function of the arc. -/
def momGen (φ ρ : ℂ → ℂ) (a b : ℝ) (t : ℂ) : ℂ := ∫ x in a..b, ρ (x : ℂ) / (1 - t * φ (x : ℂ))

theorem momGen_eq (φ ρ : ℂ → ℂ) (a b : ℝ) {t : ℂ} (ht : t ≠ 0) :
    momGen φ ρ a b t = t⁻¹ * cau φ ρ a b t⁻¹ := by
  rw [momGen, cau, pathK, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : t⁻¹ - φ (x : ℂ) = t⁻¹ * (1 - t * φ (x : ℂ)) := by field_simp
  by_cases h : 1 - t * φ (x : ℂ) = 0
  · rw [e, h]; simp
  · rw [e]; field_simp

variable {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]}

/-- **Continuation of the moment generating function of an analytic arc.** -/
theorem ArcData.momGen_continuation (H : ArcData φ ρ a b p) {γ : I → ℂ} (hγ : Continuous γ)
    (h0 : ∀ t, γ t ≠ 0) (hE : ∀ t, (γ t)⁻¹ ∉ excSet φ a b p)
    (ha0 : (γ 0)⁻¹ ∉ arc φ a b) (ha1 : (γ 1)⁻¹ ∉ arc φ a b) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] momGen φ ρ a b ∧
      ∃ g, AlgZ p twoPiI (γ 1)⁻¹ g ∧
        F 1 =ᶠ[𝓝 (γ 1)] fun t => momGen φ ρ a b t + t⁻¹ * g t⁻¹ := by
  obtain ⟨F, hF, hF0, g, hg, hF1⟩ :=
    H.cau_continuation (γ := fun t => (γ t)⁻¹) (hγ.inv₀ h0) hE ha0 ha1
  refine ⟨_, isContinuation_inv h0 hF, ?_, g, hg, ?_⟩
  · filter_upwards [(continuousAt_inv₀ (h0 0)).tendsto.eventually hF0,
      continuousAt_id.eventually_ne (h0 0)] with z hz hne
    rw [momGen_eq φ ρ a b (show z ≠ 0 from hne), hz]
  · filter_upwards [(continuousAt_inv₀ (h0 1)).tendsto.eventually hF1,
      continuousAt_id.eventually_ne (h0 1)] with z hz hne
    rw [momGen_eq φ ρ a b (show z ≠ 0 from hne), hz]
    ring

/-- **Continuation of a rational part plus finitely many arc terms.**  The terminal germ is the
initial function plus `Σ_k t⁻¹ g_k(t⁻¹)`, each `g_k` being `2πi` times an integer combination of
branches of `p_k` at `1/γ(1)`. -/
theorem sum_momGen_continuation {ι : Type*} (T : Finset ι) {φ ρ : ι → ℂ → ℂ} {a b : ι → ℝ}
    {p : ι → ℂ[X][X]} (H : ∀ k ∈ T, ArcData (φ k) (ρ k) (a k) (b k) (p k)) {R : ℂ → ℂ}
    {γ : I → ℂ} (hγ : Continuous γ) (hR : ∀ t, AnalyticAt ℂ R (γ t)) (h0 : ∀ t, γ t ≠ 0)
    (hE : ∀ k ∈ T, ∀ t, (γ t)⁻¹ ∉ excSet (φ k) (a k) (b k) (p k))
    (ha0 : ∀ k ∈ T, (γ 0)⁻¹ ∉ arc (φ k) (a k) (b k))
    (ha1 : ∀ k ∈ T, (γ 1)⁻¹ ∉ arc (φ k) (a k) (b k)) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      F 0 =ᶠ[𝓝 (γ 0)] (fun t => R t + ∑ k ∈ T, momGen (φ k) (ρ k) (a k) (b k) t) ∧
      ∃ g : ι → ℂ → ℂ, (∀ k ∈ T, AlgZ (p k) twoPiI (γ 1)⁻¹ (g k)) ∧
        F 1 =ᶠ[𝓝 (γ 1)] fun t => (R t + ∑ k ∈ T, momGen (φ k) (ρ k) (a k) (b k) t)
          + ∑ k ∈ T, t⁻¹ * g k t⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => R, isContinuation_const hR, by simp, fun _ _ => 0, by simp, by simp⟩
  | insert k T hk ih =>
    obtain ⟨F, hF, hF0, g, hg, hF1⟩ := ih (fun j hj => H j (Finset.mem_insert_of_mem hj))
      (fun j hj => hE j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    obtain ⟨F', hF', hF0', g', hg', hF1'⟩ := (H k (Finset.mem_insert_self _ _)).momGen_continuation
      hγ h0 (hE k (Finset.mem_insert_self _ _)) (ha0 k (Finset.mem_insert_self _ _))
      (ha1 k (Finset.mem_insert_self _ _))
    refine ⟨_, hF.add hF', ?_, Function.update g k g', fun j hj => ?_, ?_⟩
    · filter_upwards [hF0, hF0'] with z e1 e2
      simp only [Pi.add_apply, e1, e2, Finset.sum_insert hk]
      ring
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · simpa using hg'
      · rw [Function.update_of_ne (fun h : j = k => hk (h ▸ hj))]
        exact hg j hj
    · filter_upwards [hF1, hF1'] with z e1 e2
      have hs : ∑ j ∈ T, z⁻¹ * Function.update g k g' j z⁻¹ = ∑ j ∈ T, z⁻¹ * g j z⁻¹ :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (fun h : j = k => hk (h ▸ hj))]
      simp only [Pi.add_apply, e1, e2, Finset.sum_insert hk, hs, Function.update_self]
      ring

end SemialgMoments.OneVar
