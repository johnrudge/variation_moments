module

public import SemialgMoments.ThmE.ConstantsProof
public import SemialgMoments.ThmE.Coeff

/-!
# The relation `𝒲 = 0` in Lemma special

The coefficients of `𝒲(c)` are polynomials over `ℚ` in the parameters (`PF.fval`), and finitely
many of them cut out `𝒲 = 0` (`exists_finite_eqns`). Adding these to `𝒵` makes `𝒲 = 0` hold on
`𝒵`. The analytic core of Lemma special is then only the persistence of the certificates of
independence (`CertIndepHyp`). `theoremE₂` is Theorem E from `CertIndepHyp` and `ModelHyp₁`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Concrete

open MvPolynomial
open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- The analytic core of Lemma special: a variety `𝒵` over `ℚ` through the data, whose coordinates
include given parameters `S`, on whose nearby points both lists have certificates of
independence. -/
def CertIndepHyp : Prop :=
  ∀ (Param : Type) (ι ι' : Type) [Fintype ι] [Fintype ι'] (Y : ι → Fam Param)
    (Y' : ι' → Fam Param) (c : Param → ℂ) (S : Finset Param),
    LinearIndependent (Kt emb) (fun i => emb (fval c (Y i))) →
    LinearIndependent (Kt emb) (fun i => emb (fval c (Y' i))) →
    ∃ (n m : ℕ) (u : Fin n → Param) (a : Fin m → ℂ) (Z : Finset (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (U : Set (Fin n ⊕ Fin m → ℂ)), (∀ s ∈ S, ∃ j, u j = s) ∧ IsOpen U ∧
      Sum.elim (c ∘ u) a ∈ U ∧ (∀ G ∈ Z, MvPolynomial.aeval (Sum.elim (c ∘ u) a) G = 0) ∧
      ∀ z ∈ U, (∀ G ∈ Z, MvPolynomial.aeval z G = 0) →
        Cert emb (fun i => emb (fval (extPt u z) (Y i))) ∧
        Cert emb (fun i => emb (fval (extPt u z) (Y' i)))

theorem certStability_of_indep (h : CertIndepHyp emb) : CertStabilityHyp emb := by
  intro Param ι ι' _ _ Y Y' W c hW hY hY'
  obtain ⟨T, hT1, hT2⟩ := exists_finite_eqns (PF.fval W)
  obtain ⟨n, m, u, a, Z, U, hS, hU, hpU, hZ, hst⟩ := h Param ι ι' Y Y' c (paramsF W) hY hY'
  let g : Param → MvPolynomial (Fin n ⊕ Fin m) ℚ := fun p =>
    if h : ∃ j, u j = p then MvPolynomial.X (Sum.inl (Classical.choose h)) else 0
  have hg : ∀ (z : Fin n ⊕ Fin m → ℂ) (q : MvPolynomial Param ℚ),
      aeval z (aeval g q) = aeval (extPt u z) q := by
    intro z q
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext p
    simp only [g, extPt]
    split_ifs <;> simp
  refine ⟨n, m, u, a, Z ∪ T.image (aeval g), U, hU, hpU, ?_, fun z hz hzZ => ?_⟩
  · intro G hG
    rcases Finset.mem_union.1 hG with hG | hG
    · exact hZ G hG
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hG
      rw [hg, aeval_eq_of_vars q _ c (fun p hp => ?_)]
      · exact (hT1 q hq).2 c hW
      · have hex := hS p (by exact_mod_cast mem_supported.1 (hT1 q hq).1 hp)
        simp only [extPt, dite_eq_left hex, Sum.elim_inl, Function.comp_apply]
        exact congrArg c (Classical.choose_spec hex)
  · obtain ⟨h2, h3⟩ := hst z hz (fun G hG => hzZ G (Finset.mem_union_left _ hG))
    refine ⟨hT2 _ fun q hq => ?_, h2, h3⟩
    rw [← hg]
    exact hzZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))

/-- **Theorem E** from `CertIndepHyp` and `ModelHyp₁`. -/
theorem theoremE₂ (hemb : Function.Injective emb) (hS : CertIndepHyp emb) (hM : ModelHyp₁ emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₁ emb hemb (certStability_of_indep emb hS) hM

end SemialgMoments.ThmE.Concrete
