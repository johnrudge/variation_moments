module

public import SemialgMoments.Families.HardtLine

/-!
# Root functions on convex sets extend to the closure

Triangulation, stage T1.

* **`extend_root`**: let `A ⊆ ℝⁿ` be convex and `f` continuous and bounded on `A`, with
  `F(x, f x) = 0` on `A`, where `F` is continuous with finite fibres over `closure A`. Then `f`
  extends to a continuous function `f̄` on `closure A`, with `F(b, f̄ b) = 0` there.
* `extend_le`: the extension preserves `f ≤ g`.

This applies to the roots of a polynomial in a good direction over open simplices. It is the
continuity input for lifting a triangulation of the base along the cylinder.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_locConn {A : Set E} (hA : Convex ℝ A) (b : E) :
    ∀ δ > 0, IsPreconnected (A ∩ ball b δ) := fun δ _ =>
  (hA.inter (convex_ball b δ)).isPreconnected

/-- **Continuous extension of a root function from a convex set to its closure.** -/
theorem extend_root {A : Set E} (hA : Convex ℝ A) {f : E → ℝ}
    (hf : ContinuousOn f A) {F : E × ℝ → ℝ} (hF : Continuous F)
    (hzero : ∀ x ∈ A, F (x, f x) = 0) (hZ : ∀ b ∈ closure A, {y | F (b, y) = 0}.Finite)
    {B : ℝ} (hB : ∀ x ∈ A, |f x| ≤ B) :
    ContinuousOn (extendFrom A f) (closure A) ∧ (∀ x ∈ A, extendFrom A f x = f x) ∧
      (∀ b ∈ closure A, F (b, extendFrom A f b) = 0) ∧
      (∀ b ∈ closure A, Tendsto f (𝓝[A] b) (𝓝 (extendFrom A f b))) := by
  have hlim : ∀ b ∈ closure A, ∃ L, Tendsto f (𝓝[A] b) (𝓝 L) := fun b hb =>
    tendsto_root hb hf hF hzero (hZ b hb) hB (convex_locConn hA b)
  have htend : ∀ b ∈ closure A, Tendsto f (𝓝[A] b) (𝓝 (extendFrom A f b)) := fun b hb =>
    tendsto_extendFrom (hlim b hb)
  refine ⟨continuousOn_extendFrom subset_rfl hlim, extendFrom_extends hf, fun b hb => ?_, htend⟩
  haveI : (𝓝[A] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
  have h1 : Tendsto (fun x => F (x, f x)) (𝓝[A] b) (𝓝 (F (b, extendFrom A f b))) :=
    (hF.tendsto _).comp ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds (htend b hb))
  have h2 : Tendsto (fun x => F (x, f x)) (𝓝[A] b) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hzero x hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- The extensions preserve inequalities. -/
theorem extend_le {A : Set E} {f g : E → ℝ} (hfg : ∀ x ∈ A, f x ≤ g x)
    {b : E} (hb : b ∈ closure A)
    (hf : Tendsto f (𝓝[A] b) (𝓝 (extendFrom A f b)))
    (hg : Tendsto g (𝓝[A] b) (𝓝 (extendFrom A g b))) :
    extendFrom A f b ≤ extendFrom A g b := by
  haveI : (𝓝[A] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
  exact le_of_tendsto_of_tendsto hf hg (eventually_nhdsWithin_of_forall hfg)

end SemialgMoments.Families.OMin
