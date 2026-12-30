module

public import SemialgMoments.ThmE.Certificate

/-!
# Lemma constants as linear disjointness

Lemma constants is used in two forms: `K ∩ A₀ = K₀`, and elements of `A₀` algebraically
independent over `K₀` stay independent over `K`. Both follow from the linear disjointness of
`A₀` and `K` over `K₀`. `ModelHyp₀` asks for this single statement; `modelHyp_of_modelHyp₀`
recovers `ModelHyp`, and `theoremE₀` is Theorem E from `CertStabilityHyp` and `ModelHyp₀`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharZero F]

/-- A subfield containing `K₀` as an intermediate field over `K₀`. -/
def asIF (K0 S : Subfield F) (h : K0 ≤ S) : IntermediateField K0 F :=
  S.toIntermediateField (fun x => h x.2)

theorem constants_of_ld {K0 A0 K : Subfield F} (hA : K0 ≤ A0) (hK : K0 ≤ K)
    (ld : (asIF K0 A0 hA).LinearDisjoint (asIF K0 K hK)) : ∀ x ∈ K, x ∈ A0 → x ∈ K0 := by
  intro x hxK hxA
  have : x ∈ asIF K0 A0 hA ⊓ asIF K0 K hK := ⟨hxA, hxK⟩
  rw [ld.inf_eq_bot, IntermediateField.mem_bot] at this
  obtain ⟨y, rfl⟩ := this
  exact y.2

theorem constants_alg_of_ld {K0 A0 K : Subfield F} (hA : K0 ≤ A0) (hK : K0 ≤ K)
    (ld : (asIF K0 A0 hA).LinearDisjoint (asIF K0 K hK)) {ι : Type*} (w : ι → F)
    (hw : ∀ a, w a ∈ A0) (hind : AlgebraicIndependent K0 w) : AlgebraicIndependent K w := by
  apply algebraicIndependent_of_monos
  have hmem : ∀ μ, monos w μ ∈ asIF K0 A0 hA := fun μ =>
    prod_mem fun i _ => pow_mem (hw i) _
  have h1 : LinearIndependent K0 (fun μ => (⟨monos w μ, hmem μ⟩ : asIF K0 A0 hA)) :=
    LinearIndependent.of_comp (asIF K0 A0 hA).val.toLinearMap (linearIndependent_monos hind)
  have h2 := ld.linearIndependent_left h1
  rw [linearIndependent_iff'] at h2 ⊢
  intro s g hg i hi
  have := h2 s (fun μ => ⟨g μ, (g μ).2⟩) hg i hi
  exact Subtype.ext (congrArg Subtype.val this)

/-- `AlgCaseData` with Lemma constants as linear disjointness. -/
structure AlgCaseData₀ (F : Type*) [Field F] (Γ : Type*) [Group Γ] [MulSemiringAction Γ F] where
  K0 : Subfield F
  K : Subfield F
  K0_le_K : K0 ≤ K
  fixK : ∀ γ : Γ, ∀ x ∈ K, γ • x = x
  fixed : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K
  A0 : Subfield F
  K0_le_A0 : K0 ≤ A0
  ld : (asIF K0 A0 K0_le_A0).LinearDisjoint (asIF K0 K K0_le_K)
  Pz : Subring F
  A0_le_Pz : ∀ x ∈ A0, x ∈ Pz
  alg_mem_Pz : ∀ x : F, IsAlgebraic K0 x → x ∈ Pz
  Pp : Subring F
  Pz_le_Pp : ∀ x ∈ Pz, x ∈ Pp
  Vpi : AddSubgroup F
  Vpi_le_Pp : ∀ x ∈ Vpi, x ∈ Pp
  Vpi_mul : ∀ a ∈ Pp, ∀ v ∈ Vpi, a * v ∈ Vpi
  VB : AddSubgroup F
  VB_mul : ∀ a ∈ Pz, ∀ v ∈ VB, a * v ∈ VB
  pi_B : ∀ x ∈ Vpi, x ∈ VB → x = 0
  pi_Pz : ∀ x ∈ Vpi, x ∈ Pz → x = 0

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]

def AlgCaseData₀.toData (D : AlgCaseData₀ F Γ) : AlgCaseData F Γ where
  K0 := D.K0
  K := D.K
  K0_le_K := D.K0_le_K
  fixK := D.fixK
  fixed := D.fixed
  A0 := D.A0
  K0_le_A0 := D.K0_le_A0
  constants := constants_of_ld D.K0_le_A0 D.K0_le_K D.ld
  constants_alg := fun w hw hind => constants_alg_of_ld D.K0_le_A0 D.K0_le_K D.ld w hw hind
  Pz := D.Pz
  A0_le_Pz := D.A0_le_Pz
  alg_mem_Pz := D.alg_mem_Pz
  Pp := D.Pp
  Pz_le_Pp := D.Pz_le_Pp
  Vpi := D.Vpi
  Vpi_le_Pp := D.Vpi_le_Pp
  Vpi_mul := D.Vpi_mul
  VB := D.VB
  VB_mul := D.VB_mul
  pi_B := D.pi_B
  pi_Pz := D.pi_Pz

namespace Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- `Model` with Lemma constants as linear disjointness. -/
structure Model₀ {Param : Type} (c : Param → ℂ) {ι' ι'' : Type} [Fintype ι'] [Fintype ι'']
    (s' : ι' → MSym Param) (s'' : ι'' → DSym Param) where
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  Γ : Type
  [group : Group Γ]
  [act : MulSemiringAction Γ F]
  D : AlgCaseData₀ F Γ
  y' : ι' → F
  y'' : ι'' → F
  adm : Admissible D.toData y' y''
  φ : domE emb c s' s'' →+* F
  K0_map : ∀ x : domE emb c s' s'', (x : Ω) ∈ K0Ω emb → φ x ∈ D.K0
  K0_onto : ∀ z ∈ D.K0, ∃ x : domE emb c s' s'', (x : Ω) ∈ K0Ω emb ∧ φ x = z
  map' : ∀ i (x : domE emb c s' s''), (x : Ω) = emb ((s' i).series c) → φ x = y' i
  map'' : ∀ i (x : domE emb c s' s''), (x : Ω) = emb ((s'' i).series c) → φ x = y'' i

attribute [instance] Model₀.field Model₀.charZero Model₀.group Model₀.act

def ModelHyp₀ : Prop :=
  ∀ (Param : Type) (c : Param → ℂ), (∀ p, IsAlgebraic ℚ (c p)) →
    ∀ (ι' ι'' : Type) [Fintype ι'] [Fintype ι''] (s' : ι' → MSym Param)
      (s'' : ι'' → DSym Param), Nonempty (Model₀ emb c s' s'')

theorem modelHyp_of_modelHyp₀ (h : ModelHyp₀ emb) : ModelHyp emb := by
  intro Param c hc ι' ι'' _ _ s' s''
  obtain ⟨M⟩ := h Param c hc ι' ι'' s' s''
  exact ⟨Model.mk M.F M.Γ M.D.toData M.y' M.y'' M.adm M.φ M.K0_map M.K0_onto M.map' M.map''⟩

/-- **Theorem E** from `CertStabilityHyp` and `ModelHyp₀`. -/
theorem theoremE₀ (hemb : Function.Injective emb) (hS : CertStabilityHyp emb)
    (hM : ModelHyp₀ emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE'' emb hemb hS (modelHyp_of_modelHyp₀ emb hM)

end Concrete

end SemialgMoments.ThmE
