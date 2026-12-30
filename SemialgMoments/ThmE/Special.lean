module

public import SemialgMoments.ThmE.AlgPoint

/-!
# Lemma special from its analytic core

`StabilityHyp` is the analytic part of the proof of Lemma `special` (certificates, the differential
equations and stability). Points of a variety `𝒵` over `ℚ` near the data keep the three
properties; the parameters outside the finitely many used ones are set to `0`. The last step of
the proof, finding a point of `𝒵` with algebraic coordinates near the data (Tarski–Seidenberg in
the manuscript), is `AlgPoint.exists_algebraic_point`. `specialHyp_of_stability` derives
`SpecialHyp`, and `theoremE'` is Theorem E from `StabilityHyp` and `ModelHyp`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Concrete

open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

/-- Extend a point of `ℂ^{n+m}` to all parameters: the `j`-th used parameter `u j` gets the
`j`-th coordinate, the others `0`. -/
def extPt {Param : Type} {n m : ℕ} (u : Fin n → Param) (z : Fin n ⊕ Fin m → ℂ) : Param → ℂ :=
  fun p => if h : ∃ j, u j = p then z (Sum.inl (Classical.choose h)) else 0

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- The analytic core of Lemma special: a variety `𝒵` over `ℚ` in the used parameters `u` and
auxiliary coordinates (the coefficients of the differential operators), through the data, and an
open set on whose points of `𝒵` the three properties persist. -/
def StabilityHyp : Prop :=
  ∀ (Param : Type) (ι ι' : Type) [Fintype ι] [Fintype ι'] (Y : ι → Fam Param)
    (Y' : ι' → Fam Param) (W : Fam Param) (c : Param → ℂ),
    fval c W = 0 → LinearIndependent (Kt emb) (fun i => emb (fval c (Y i))) →
    LinearIndependent (Kt emb) (fun i => emb (fval c (Y' i))) →
    ∃ (n m : ℕ) (u : Fin n → Param) (a : Fin m → ℂ) (Z : Finset (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (U : Set (Fin n ⊕ Fin m → ℂ)), IsOpen U ∧ Sum.elim (c ∘ u) a ∈ U ∧
      (∀ G ∈ Z, MvPolynomial.aeval (Sum.elim (c ∘ u) a) G = 0) ∧
      ∀ z ∈ U, (∀ G ∈ Z, MvPolynomial.aeval z G = 0) →
        fval (extPt u z) W = 0 ∧
        LinearIndependent (Kt emb) (fun i => emb (fval (extPt u z) (Y i))) ∧
        LinearIndependent (Kt emb) (fun i => emb (fval (extPt u z) (Y' i)))

/-- **Lemma special** from its analytic core and the algebraic point theorem. -/
theorem specialHyp_of_stability (h : StabilityHyp emb) : SpecialHyp emb := by
  intro Param ι ι' _ _ Y Y' W c hW hY hY'
  obtain ⟨n, m, u, a, Z, U, hU, hpU, hZ, hstab⟩ := h Param ι ι' Y Y' W c hW hY hY'
  obtain ⟨z, hzU, hzZ, hzalg⟩ := AlgPoint.exists_algebraic_point Z _ hZ U hU hpU
  obtain ⟨h1, h2, h3⟩ := hstab z hzU hzZ
  refine ⟨extPt u z, fun p => ?_, h1, h2, h3⟩
  unfold extPt
  split_ifs
  · exact hzalg _
  · exact isAlgebraic_zero

/-- **Theorem E** from the analytic core of Lemma special and the analytic package. -/
theorem theoremE' (hemb : Function.Injective emb) (hS : StabilityHyp emb) (hM : ModelHyp emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE hemb (specialHyp_of_stability emb hS) hM

end SemialgMoments.ThmE.Concrete
