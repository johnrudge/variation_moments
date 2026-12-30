module

public import SemialgMoments.ThmE.Furst.TheoremE8
public import SemialgMoments.ThmE.Mom1.AtomMain

/-!
# Theorem E with the one-variable moments proved

`atomData_moment_one'` proves the continuation data for the moment series in one variable, so
the atomic hypothesis reduces to `AtomHyp₃`: moments in at least two variables and diagonals in
at least three. `theoremE₉`: Theorem E from `AtomHyp₃` and `InputHyp`.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries
open SemialgMoments.ThmE.Concrete SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Mom1

/-- The remaining atomic hypothesis. -/
def AtomHyp₃ : Prop :=
  (∀ n, 2 ≤ n → ∀ f h : MvPolynomial (Fin n) ℂ, AtomData (momentSeries n f h)) ∧
    (∀ n, 3 ≤ n → ∀ P Q : MvPolynomial (Fin n) ℂ, MvPolynomial.constantCoeff Q = 1 →
      AtomData (diagSeries n P Q))

theorem atomHyp₂_of_atomHyp₃ (h : AtomHyp₃) : AtomHyp₂ := by
  refine ⟨fun n hn f g => ?_, h.2⟩
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    exact atomData_moment_one' f g
  · exact h.1 n hn2 f g

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

theorem theoremE₉ (hemb : Function.Injective emb) (hA : AtomHyp₃) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  Furst.theoremE₈ emb hemb (atomHyp₂_of_atomHyp₃ hA) hI

end SemialgMoments.ThmE.Mom1
