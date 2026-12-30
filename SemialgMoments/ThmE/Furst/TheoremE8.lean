module

public import SemialgMoments.ThmE.Analytic.TheoremE4
public import SemialgMoments.ThmE.Furst.Furst

/-!
# Theorem E without Furstenberg's hypothesis

`theoremE₈`: Theorem E from `AtomHyp₂` (continuation data for the moment series and the
diagonals in at least three variables) and `InputHyp`. Furstenberg's theorem is now proved
(`furstenbergHyp`).
-/

@[expose] public section
noncomputable section

open scoped PowerSeries
open SemialgMoments.ThmE.Concrete SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Furst

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

theorem theoremE₈ (hemb : Function.Injective emb) (hA : AtomHyp₂) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₇ emb hemb furstenbergHyp hA hI

end SemialgMoments.ThmE.Furst
