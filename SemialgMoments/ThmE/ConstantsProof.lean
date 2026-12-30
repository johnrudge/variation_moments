module

public import SemialgMoments.ThmE.Constants
public import Mathlib.RingTheory.LaurentSeries

/-!
# A proof of Lemma constants

Laurent series with algebraic coefficients that satisfy a nontrivial linear relation with
coefficients in `ℂ[t]` also satisfy one with coefficients in `𝔸[t]` (`relation_alg`). Apply an
`𝔸`-linear functional `ℂ → 𝔸` to the coefficients of the relation.

`AlgCaseData₁` records how the model's fields come from Laurent series. An injective ring map
`χ` from a subring of `ℂ((t))` sends series with algebraic coefficients onto `A₀`, `𝔸[t]` into `K₀`,
and `ℂ[t]` onto a ring whose fractions give `K`. From this, the linear disjointness of `A₀` and `K`
over `K₀` (Lemma constants) is proved (`AlgCaseData₁.ld`). `theoremE₁` is Theorem E from
`CertStabilityHyp` and `ModelHyp₁`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open Polynomial
open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

/-- Polynomials as Laurent series. -/
def polyL : ℂ[X] →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (Polynomial.coeToPowerSeries.ringHom)

theorem polyL_monomial (m : ℕ) (c : ℂ) : polyL (monomial m c) = HahnSeries.single (m : ℤ) c := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp only [polyL, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, coe_C, coe_X]
  rw [HahnSeries.ofPowerSeries_C, ← map_pow, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.C_mul_eq_smul]
  ext n
  simp [HahnSeries.coeff_single, Pi.single_apply]

theorem polyL_injective : Function.Injective polyL :=
  (HahnSeries.ofPowerSeries_injective).comp (fun a b h => Polynomial.coe_injective ℂ h)

theorem coeff_polyL_mul (r : ℂ[X]) (α : LaurentSeries ℂ) (N : ℤ) (T : Finset ℕ)
    (hT : r.support ⊆ T) :
    (polyL r * α).coeff N = ∑ m ∈ T, r.coeff m * α.coeff (N - m) := by
  conv_lhs => rw [r.as_sum_support, map_sum, Finset.sum_mul]
  rw [HahnSeries.coeff_sum]
  rw [← Finset.sum_subset hT (fun m _ hm => by
    rw [Polynomial.notMem_support_iff.1 hm, zero_mul])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [polyL_monomial, HahnSeries.coeff_single_mul]

/-- The algebraic numbers. -/
abbrev 𝔸 : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- **Lemma constants**, core: a `ℂ[t]`-relation between series with algebraic coefficients gives
an `𝔸[t]`-relation. -/
theorem relation_alg {ι : Type*} [Fintype ι] (α : ι → LaurentSeries ℂ)
    (hα : ∀ i n, IsAlgebraic ℚ ((α i).coeff n)) (p : ι → ℂ[X])
    (hrel : ∑ i, polyL (p i) * α i = 0) (hp : ∃ i, p i ≠ 0) :
    ∃ s : ι → ℂ[X], (∀ i m, IsAlgebraic ℚ ((s i).coeff m)) ∧ (∃ i, s i ≠ 0) ∧
      ∑ i, polyL (s i) * α i = 0 := by
  obtain ⟨i0, hi0⟩ := hp
  obtain ⟨m0, hm0⟩ : ∃ m, (p i0).coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hi0 (Polynomial.ext h)
  let e := Module.Free.chooseBasis 𝔸 ℂ
  obtain ⟨k0, hk0⟩ : ∃ k, e.repr ((p i0).coeff m0) k ≠ 0 := by
    by_contra h; push Not at h
    exact hm0 (e.repr.injective (by rw [map_zero]; exact Finsupp.ext fun k => by simpa using h k))
  let ℓ : ℂ →ₗ[𝔸] 𝔸 := e.coord k0
  let s : ι → ℂ[X] := fun i => ∑ m ∈ (p i).support, monomial m ((ℓ ((p i).coeff m) : 𝔸) : ℂ)
  have hs : ∀ i m, (s i).coeff m = ((ℓ ((p i).coeff m) : 𝔸) : ℂ) := by
    intro i m
    simp only [s, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single m (fun b _ hb => ite_eq_right hb) (fun hm => by
      rw [ite_eq_left rfl, Polynomial.notMem_support_iff.1 hm, map_zero]; rfl)]
    rw [ite_eq_left rfl]
  have hsupp : ∀ i, (s i).support ⊆ (p i).support := by
    intro i m hm
    rw [Polynomial.mem_support_iff] at hm ⊢
    intro h; apply hm; rw [hs, h, map_zero]; rfl
  refine ⟨s, fun i m => by rw [hs]; exact mem_algebraicClosure_iff.1 (ℓ _).2, ⟨i0, fun h => ?_⟩, ?_⟩
  · have := congrArg (fun q => q.coeff m0) h
    simp only [hs, coeff_zero] at this
    exact hk0 (by simpa [ℓ] using this)
  · ext N
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero]
    have h0 := congrArg (fun x : LaurentSeries ℂ => x.coeff N) hrel
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    rw [Finset.sum_congr rfl (fun i _ => coeff_polyL_mul (p i) (α i) N _ subset_rfl)] at h0
    rw [Finset.sum_congr rfl (fun i _ => coeff_polyL_mul (s i) (α i) N _ (hsupp i))]
    -- apply `ℓ` to the relation
    set a : ι → ℕ → 𝔸 := fun i m => ⟨(α i).coeff (N - m), mem_algebraicClosure_iff.2 (hα i _)⟩
    have h1 : ∑ i, ∑ m ∈ (p i).support, (p i).coeff m * (α i).coeff (N - m) =
        ∑ i, ∑ m ∈ (p i).support, a i m • (p i).coeff m := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [h1] at h0
    have h3 : ∑ i, ∑ m ∈ (p i).support, (s i).coeff m * (α i).coeff (N - m) =
        ((ℓ (∑ i, ∑ m ∈ (p i).support, a i m • (p i).coeff m) : 𝔸) : ℂ) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hs, mul_comm]
    rw [h3, h0, map_zero]
    rfl

variable {F : Type*} [Field F] [CharZero F]

/-- `AlgCaseData` whose fields come from Laurent series; Lemma constants is then proved. -/
structure AlgCaseData₁ (F : Type*) [Field F] (Γ : Type*) [Group Γ] [MulSemiringAction Γ F] where
  K0 : Subfield F
  K : Subfield F
  K0_le_K : K0 ≤ K
  fixK : ∀ γ : Γ, ∀ x ∈ K, γ • x = x
  fixed : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K
  A0 : Subfield F
  K0_le_A0 : K0 ≤ A0
  S : Subring (LaurentSeries ℂ)
  χ : S →+* F
  χ_inj : Function.Injective χ
  poly_mem : ∀ r : ℂ[X], polyL r ∈ S
  K_frac : ∀ x ∈ K, ∃ p q : ℂ[X], χ ⟨polyL q, poly_mem q⟩ ≠ 0 ∧
    x = χ ⟨polyL p, poly_mem p⟩ / χ ⟨polyL q, poly_mem q⟩
  K0_poly : ∀ r : ℂ[X], (∀ m, IsAlgebraic ℚ (r.coeff m)) → χ ⟨polyL r, poly_mem r⟩ ∈ K0
  A0_alg : ∀ a ∈ A0, ∃ (α : LaurentSeries ℂ) (h : α ∈ S), (∀ n, IsAlgebraic ℚ (α.coeff n)) ∧
    χ ⟨α, h⟩ = a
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

/-- **Lemma constants.** -/
theorem AlgCaseData₁.ld (D : AlgCaseData₁ F Γ) :
    (asIF D.K0 D.A0 D.K0_le_A0).LinearDisjoint (asIF D.K0 D.K D.K0_le_K) := by
  apply linearDisjoint_of_fin
  intro r x hxA hxi
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set ψ : ℂ[X] →+* F := D.χ.comp ((polyL).codRestrict D.S D.poly_mem)
  have hψ : ∀ q, ψ q = D.χ ⟨polyL q, D.poly_mem q⟩ := fun q => rfl
  obtain ⟨B, hB, hB0, hBg⟩ := Concrete.clear_denoms ψ.range Finset.univ (fun i => (g i : F))
    (fun i => by
      obtain ⟨p, q, hq, h⟩ := D.K_frac _ (g i).2
      exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hq, h⟩)
  choose p hp using fun i => hBg i (Finset.mem_univ _)
  choose α hαS hαalg hα using fun i => D.A0_alg _ (hxA i)
  have hrel : ∑ i, polyL (p i) * α i = 0 := by
    have h1 : D.χ (∑ i, (⟨polyL (p i), D.poly_mem (p i)⟩ : D.S) * ⟨α i, hαS i⟩) = 0 := by
      rw [map_sum]
      simp only [map_mul, hα, ← hψ, hp]
      have : ∑ i, B * (g i : F) * x i = B * ∑ i, g i • x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_assoc]; rfl
      rw [this, hg, mul_zero]
    have h2 := D.χ_inj (h1.trans (map_zero D.χ).symm)
    have := congrArg Subtype.val h2
    simpa using this
  by_contra hgi
  have hpi : p i ≠ 0 := by
    intro h0
    apply hgi
    have : B * (g i : F) = 0 := by rw [← hp i, h0, map_zero]
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_left hB0)
  obtain ⟨s, hsalg, ⟨i1, hi1⟩, hsrel⟩ := relation_alg α hαalg p hrel ⟨i, hpi⟩
  rw [Fintype.linearIndependent_iff] at hxi
  have h3 := hxi (fun j => ⟨ψ (s j), D.K0_poly (s j) (hsalg j)⟩) (by
    have h4 : D.χ (∑ j, (⟨polyL (s j), D.poly_mem (s j)⟩ : D.S) * ⟨α j, hαS j⟩) = 0 := by
      have : (∑ j, (⟨polyL (s j), D.poly_mem (s j)⟩ : D.S) * ⟨α j, hαS j⟩) = 0 :=
        Subtype.ext (by simpa using hsrel)
      rw [this, map_zero]
    rw [map_sum] at h4
    simp only [map_mul, hα, ← hψ] at h4
    exact h4) i1
  have h5 : ψ (s i1) = 0 := congrArg Subtype.val h3
  have h6 : polyL (s i1) = 0 := by
    have := D.χ_inj (h5.trans (map_zero D.χ).symm)
    exact congrArg Subtype.val this
  exact hi1 (polyL_injective (h6.trans (map_zero polyL).symm))

def AlgCaseData₁.toData₀ (D : AlgCaseData₁ F Γ) : AlgCaseData₀ F Γ where
  K0 := D.K0
  K := D.K
  K0_le_K := D.K0_le_K
  fixK := D.fixK
  fixed := D.fixed
  A0 := D.A0
  K0_le_A0 := D.K0_le_A0
  ld := D.ld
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

/-- `Model` with the Laurent series description of the fields. -/
structure Model₁ {Param : Type} (c : Param → ℂ) {ι' ι'' : Type} [Fintype ι'] [Fintype ι'']
    (s' : ι' → MSym Param) (s'' : ι'' → DSym Param) where
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  Γ : Type
  [group : Group Γ]
  [act : MulSemiringAction Γ F]
  D : AlgCaseData₁ F Γ
  y' : ι' → F
  y'' : ι'' → F
  adm : Admissible D.toData₀.toData y' y''
  φ : domE emb c s' s'' →+* F
  K0_map : ∀ x : domE emb c s' s'', (x : Ω) ∈ K0Ω emb → φ x ∈ D.K0
  K0_onto : ∀ z ∈ D.K0, ∃ x : domE emb c s' s'', (x : Ω) ∈ K0Ω emb ∧ φ x = z
  map' : ∀ i (x : domE emb c s' s''), (x : Ω) = emb ((s' i).series c) → φ x = y' i
  map'' : ∀ i (x : domE emb c s' s''), (x : Ω) = emb ((s'' i).series c) → φ x = y'' i

attribute [instance] Model₁.field Model₁.charZero Model₁.group Model₁.act

def ModelHyp₁ : Prop :=
  ∀ (Param : Type) (c : Param → ℂ), (∀ p, IsAlgebraic ℚ (c p)) →
    ∀ (ι' ι'' : Type) [Fintype ι'] [Fintype ι''] (s' : ι' → MSym Param)
      (s'' : ι'' → DSym Param), Nonempty (Model₁ emb c s' s'')

theorem modelHyp₀_of_modelHyp₁ (h : ModelHyp₁ emb) : ModelHyp₀ emb := by
  intro Param c hc ι' ι'' _ _ s' s''
  obtain ⟨M⟩ := h Param c hc ι' ι'' s' s''
  exact ⟨Model₀.mk M.F M.Γ M.D.toData₀ M.y' M.y'' M.adm M.φ M.K0_map M.K0_onto M.map' M.map''⟩

/-- **Theorem E** from `CertStabilityHyp` and `ModelHyp₁` (Lemma constants proved). -/
theorem theoremE₁ (hemb : Function.Injective emb) (hS : CertStabilityHyp emb)
    (hM : ModelHyp₁ emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₀ emb hemb hS (modelHyp₀_of_modelHyp₁ emb hM)

end Concrete

end SemialgMoments.ThmE
