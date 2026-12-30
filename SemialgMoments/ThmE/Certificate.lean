module

public import SemialgMoments.ThmE.Special

/-!
# Certificates of linear independence (Lemma invariants(3), first half)

Germs whose continuations along loops `γ_1, …, γ_r` have a nonzero determinant are linearly
independent over the field of invariants. `CertStabilityHyp` is the analytic core of Lemma special
with this conclusion: points of `𝒵` near the data keep `𝒲 = 0`. It also gives certificates, which
are an embedding into a field of germs with a group action fixing `K` and loops with a nonzero
determinant. `theoremE''` is Theorem E from `CertStabilityHyp` and `ModelHyp`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Concrete

open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

/-- **Lemma invariants(3)**, first half. -/
theorem linearIndependent_of_det {F Γ : Type*} [Field F] [Group Γ] [MulSemiringAction Γ F]
    (K : Subfield F) (hK : ∀ γ : Γ, ∀ x ∈ K, γ • x = x) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → F) (g : ι → Γ) (hdet : (Matrix.of fun j i => g j • y i).det ≠ 0) :
    LinearIndependent K y := by
  rw [Fintype.linearIndependent_iff]
  intro k hk
  have hM : (Matrix.of fun j i => g j • y i).mulVec (fun i => (k i : F)) = 0 := by
    funext j
    have := congrArg (fun z => g j • z) hk
    simp only [smul_zero, Finset.smul_sum] at this
    rw [Pi.zero_apply, ← this]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, smul_mul', hK _ _ (k i).2, mul_comm]
    all_goals try rfl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hM
  intro i
  exact Subtype.ext (congrFun h0 i)

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- A certificate of independence over `K` for finitely many elements of `Ω`: an embedding of a
subfield containing `K` and the elements into a field of germs with a group action fixing `K`, and
loops along which the continuations have a nonzero determinant. -/
def Cert {ι : Type} [Fintype ι] (v : ι → Ω) : Prop :=
  ∃ (F : Type) (_ : Field F) (Γ : Type) (_ : Group Γ) (_ : MulSemiringAction Γ F) (E : Subfield Ω)
    (φ : E →+* F), (∀ x ∈ Kt emb, x ∈ E) ∧ (∀ i, v i ∈ E) ∧
    (∀ γ : Γ, ∀ x : E, (x : Ω) ∈ Kt emb → γ • φ x = φ x) ∧
    ∃ (y : ι → E) (g : ι → Γ), (∀ i, (y i : Ω) = v i) ∧
      (Matrix.of fun j i => g j • φ (y i)).det ≠ 0

theorem linearIndependent_of_cert {ι : Type} [Fintype ι] {v : ι → Ω} (h : Cert emb v) :
    LinearIndependent (Kt emb) v := by
  obtain ⟨F, _, Γ, _, _, E, φ, hKE, -, hfix, y, g, hy, hdet⟩ := h
  -- the image of `K` in `F`
  set K' : Subfield F := (Subfield.comap (E.subtype) (Kt emb).toSubfield).map φ
  have hK' : ∀ γ : Γ, ∀ x ∈ K', γ • x = x := by
    rintro γ _ ⟨x, hx, rfl⟩
    exact hfix γ x hx
  have hli := linearIndependent_of_det K' hK' (fun i => φ (y i)) g hdet
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro k hk i
  have hk' : ∑ i, φ ⟨k i, hKE _ (k i).2⟩ * φ (y i) = 0 := by
    have : ∑ i, (⟨k i, hKE _ (k i).2⟩ : E) * y i = 0 := by
      apply Subtype.ext
      rw [show ((∑ i, (⟨k i, hKE _ (k i).2⟩ : E) * y i : E) : Ω) = ∑ i, (k i : Ω) * (y i : Ω) from
        map_sum E.subtype _ _ |>.trans (by simp)]
      simp only [hy, ZeroMemClass.coe_zero]
      exact hk
    rw [← map_zero φ, ← this, map_sum]
    simp only [map_mul]
  have := hli (fun i => ⟨φ ⟨k i, hKE _ (k i).2⟩, ⟨⟨k i, hKE _ (k i).2⟩, (k i).2, rfl⟩⟩) hk' i
  have h1 : φ ⟨k i, hKE _ (k i).2⟩ = 0 := congrArg Subtype.val this
  have h2 : (⟨k i, hKE _ (k i).2⟩ : E) = 0 := φ.injective (by rw [h1, map_zero])
  exact Subtype.ext (by simpa using congrArg Subtype.val h2)

/-- The analytic core of Lemma special, with certificates: a variety `𝒵` over `ℚ` through the data
on whose nearby points `𝒲` vanishes and both lists have certificates of independence. -/
def CertStabilityHyp : Prop :=
  ∀ (Param : Type) (ι ι' : Type) [Fintype ι] [Fintype ι'] (Y : ι → Fam Param)
    (Y' : ι' → Fam Param) (W : Fam Param) (c : Param → ℂ),
    fval c W = 0 → LinearIndependent (Kt emb) (fun i => emb (fval c (Y i))) →
    LinearIndependent (Kt emb) (fun i => emb (fval c (Y' i))) →
    ∃ (n m : ℕ) (u : Fin n → Param) (a : Fin m → ℂ) (Z : Finset (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (U : Set (Fin n ⊕ Fin m → ℂ)), IsOpen U ∧ Sum.elim (c ∘ u) a ∈ U ∧
      (∀ G ∈ Z, MvPolynomial.aeval (Sum.elim (c ∘ u) a) G = 0) ∧
      ∀ z ∈ U, (∀ G ∈ Z, MvPolynomial.aeval z G = 0) →
        fval (extPt u z) W = 0 ∧
        Cert emb (fun i => emb (fval (extPt u z) (Y i))) ∧
        Cert emb (fun i => emb (fval (extPt u z) (Y' i)))

theorem stability_of_cert (h : CertStabilityHyp emb) : StabilityHyp emb := by
  intro Param ι ι' _ _ Y Y' W c hW hY hY'
  obtain ⟨n, m, u, a, Z, U, hU, hpU, hZ, hstab⟩ := h Param ι ι' Y Y' W c hW hY hY'
  refine ⟨n, m, u, a, Z, U, hU, hpU, hZ, fun z hz hzZ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hstab z hz hzZ
  exact ⟨h1, linearIndependent_of_cert emb h2, linearIndependent_of_cert emb h3⟩

/-- **Theorem E** from the certified analytic core of Lemma special and the analytic package. -/
theorem theoremE'' (hemb : Function.Injective emb) (hS : CertStabilityHyp emb)
    (hM : ModelHyp emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE' emb hemb (stability_of_cert emb hS) hM

end SemialgMoments.ThmE.Concrete
