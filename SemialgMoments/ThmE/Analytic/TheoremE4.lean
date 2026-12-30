module

public import SemialgMoments.ThmE.Analytic.TheoremE
public import SemialgMoments.ThmE.Analytic.SpecialMain
public import SemialgMoments.ThmE.Analytic.ComplexData
public import SemialgMoments.ThmE.Analytic.RationalAtom
public import SemialgMoments.ThmE.Analytic.AlgAtom

/-!
# Theorem E from Lemma complexdata and the analytic input

`theoremE₄`: Theorem E from `ComplexDataHyp` (Lemma complexdata) and `InputHyp`
(Lemmas mg(1), invpi/Theorem B, lattice, twocoeff). Compared with `theoremE₃`, Lemma special
(`CertIndepHyp`) is now proved: `certIndep_of_complexData`.

`theoremE₅`: Theorem E from `AtomHyp` (the continuation data of Lemma complexdata for the atomic
series `G_{f,h}` and `D_R` alone) and `InputHyp`; the closure step of Lemma complexdata is
`complexData_of_atoms`.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries
open SemialgMoments.ThmE.Concrete

namespace SemialgMoments.ThmE.Analytic

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- **Theorem E** from Lemma complexdata and the analytic input. -/
theorem theoremE₄ (hemb : Function.Injective emb) (hC : ComplexDataHyp) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₃ emb hemb (certIndep_of_complexData emb hC hemb) hI

/-- **Theorem E** from the continuation data of the atomic series and the analytic input. -/
theorem theoremE₅ (hemb : Function.Injective emb) (hA : AtomHyp) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₄ emb hemb (complexData_of_atoms hA) hI

/-- **Theorem E** from the continuation data of the moment series in `≥ 1` and the diagonals in
`≥ 2` variables, and the analytic input (the other atoms are rational). -/
theorem theoremE₆ (hemb : Function.Injective emb) (hA : AtomHyp₁) (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₅ emb hemb (atomHyp_of_atomHyp₁ hA) hI

/-- **Theorem E** from Furstenberg's theorem, the continuation data of the moment series in `≥ 1`
and the diagonals in `≥ 3` variables, and the analytic input. -/
theorem theoremE₇ (hemb : Function.Injective emb) (hF : FurstenbergHyp) (hA : AtomHyp₂)
    (hI : InputHyp) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₆ emb hemb (atomHyp₁_of_atomHyp₂ hF hA) hI

end SemialgMoments.ThmE.Analytic
