module

public import SemialgMoments.ThmE.Analytic.ModelN
public import SemialgMoments.ThmE.SpecialW

/-!
# Theorem E from the analytic input

`InputHyp`: at every algebraic point, the moment and diagonal series admit a `ModelInput`
(convergence with Nilsson sums — Lemma mg(1); the period rings of
Lemma invpi/Theorem B; Lemma lattice and Lemma twocoeff for the sums).

`theoremE₃`: Theorem E from `CertIndepHyp` and `InputHyp`. Compared with `theoremE₂`, the model
(Nilsson field, monodromy group, `ℂ(t)` as fixed field, expansion at `0`, the field `A₀`, the field
homomorphism) is now constructed.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries
open SemialgMoments.ThmE.Concrete

namespace SemialgMoments.ThmE.Analytic

/-- The analytic input at every algebraic point. -/
def InputHyp : Prop :=
  ∀ (Param : Type) (c : Param → ℂ), (∀ p, IsAlgebraic ℚ (c p)) →
    ∀ (ι' ι'' : Type) [Fintype ι'] [Fintype ι''] (s' : ι' → MSym Param)
      (s'' : ι'' → DSym Param), Nonempty (ModelInput c s' s'')

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

theorem modelHyp₁_of_input (hemb : Function.Injective emb) (h : InputHyp) : ModelHyp₁ emb := by
  intro Param c hc ι' ι'' _ _ s' s''
  obtain ⟨M⟩ := h Param c hc ι' ι'' s' s''
  exact ⟨modelN M hc hemb⟩

/-- **Theorem E** from `CertIndepHyp` and the analytic input. -/
theorem theoremE₃ (hemb : Function.Injective emb) (hS : CertIndepHyp emb) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₂ emb hemb hS (modelHyp₁_of_input emb hemb hI)

end SemialgMoments.ThmE.Analytic
