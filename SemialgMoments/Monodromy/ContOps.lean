module

public import SemialgMoments.Monodromy.Continuation

/-!
# Operations on continuations

Reparametrisation and sums of continuations, shared by the branch-representation files
(`New/BranchClaimStatement`) and the Nilsson framework of Theorem E (`ThmE/Analytic/Germ`).
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments.Monodromy

theorem IsContinuation.comp {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    {φ : I → I} (hφ : Continuous φ) : IsContinuation (γ ∘ φ) (F ∘ φ) where
  analyticAt t := hF.analyticAt (φ t)
  locally_eq t := hφ.continuousAt.eventually (hF.locally_eq (φ t))

theorem IsContinuation.add {γ : I → ℂ} {F G : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (hG : IsContinuation γ G) : IsContinuation γ (fun t => F t + G t) where
  analyticAt t := (hF.analyticAt t).add (hG.analyticAt t)
  locally_eq t := by
    filter_upwards [hF.locally_eq t, hG.locally_eq t] with s h1 h2
    exact h1.add h2

end SemialgMoments.Monodromy
