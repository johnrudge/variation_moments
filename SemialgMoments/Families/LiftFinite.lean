module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finiteness of a normalisation inside the fraction field

**`finite_of_frac`**: `R` noetherian, integrally closed, characteristic zero; `A₀` a domain finite
over `R`; `B ⊇ A₀` an integrally closed domain, integral over `R`, inside the fraction field of
`A₀` (every `b` has `g b ∈ A₀` for some `g ≠ 0`). Then `B` is a finite `R`-module.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Families.LiftFinite

open Algebra

attribute [local instance] FractionRing.liftAlgebra

theorem finite_of_frac {R A₀ B : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [CharZero R] [CommRing A₀] [IsDomain A₀] [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [Algebra R A₀] [Algebra A₀ B] [Algebra R B] [IsScalarTower R A₀ B]
    [Module.Finite R A₀] [Algebra.IsIntegral R B]
    (hRA : Function.Injective (algebraMap R A₀)) (hAB : Function.Injective (algebraMap A₀ B))
    (hfrac : ∀ b : B, ∃ g : A₀, g ≠ 0 ∧ ∃ a : A₀, algebraMap A₀ B g * b = algebraMap A₀ B a) :
    Module.Finite R B := by
  classical
  let K := FractionRing R
  let L := FractionRing B
  have hRB : Function.Injective (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A₀ B]; exact hAB.comp hRA
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R B L]; exact (IsFractionRing.injective B L).comp hRB
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 hRL
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  -- the map `A₀ → L`
  let ι : A₀ →+* L := (algebraMap B L).comp (algebraMap A₀ B)
  have hι : ∀ (r : R) (a : A₀), ι (algebraMap R A₀ r * a) = algebraMap R L r * ι a := by
    intro r a
    simp only [ι, RingHom.comp_apply, map_mul]
    rw [← IsScalarTower.algebraMap_apply R A₀ B, ← IsScalarTower.algebraMap_apply R B L]
  let ιₗ : A₀ →ₗ[R] L :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun r a => by
        simp only [Algebra.smul_def, RingHom.id_apply]; exact hι r a }
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A₀).FG)
  let T : Subalgebra K L := Algebra.adjoin K (Set.range ι)
  have hιS : ∀ a : A₀, ι a ∈ Submodule.span K (ι '' (S : Set A₀)) := by
    intro a
    have hle : Submodule.span R (S : Set A₀) ≤
        ((Submodule.span K (ι '' (S : Set A₀))).restrictScalars R).comap ιₗ := by
      rw [Submodule.span_le]
      intro s hs
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    exact hle (hS ▸ Submodule.mem_top : a ∈ Submodule.span R (S : Set A₀))
  have hcl : ∀ x ∈ Submonoid.closure (Set.range ι), ∃ a, ι a = x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, map_one ι⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul ι a b⟩
  have hTle : Subalgebra.toSubmodule T ≤ Submodule.span K (ι '' (S : Set A₀)) := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨a, rfl⟩ := hcl x hx
    exact hιS a
  have hfdT : FiniteDimensional K (Subalgebra.toSubmodule T) := by
    have : FiniteDimensional K (Submodule.span K (ι '' (S : Set A₀))) :=
      FiniteDimensional.span_of_finite K (S.finite_toSet.image ι)
    exact Submodule.finiteDimensional_of_le hTle
  have hB : ∀ b : B, algebraMap B L b ∈ T := by
    intro b
    obtain ⟨g, hg0, a, hga⟩ := hfrac b
    have hgint : IsIntegral R g := Algebra.IsIntegral.isIntegral g
    have hne := Ideal.under_ne_bot_of_integral_mem (I := Ideal.span {g}) hg0
      (Ideal.mem_span_singleton_self g) hgint
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hc)
    have key : algebraMap R L c * algebraMap B L b = ι (t * a) := by
      simp only [ι, RingHom.comp_apply, map_mul]
      rw [← hga, ← map_mul, ← mul_assoc, ← map_mul, ht, ← IsScalarTower.algebraMap_apply R A₀ B,
        map_mul, ← IsScalarTower.algebraMap_apply R B L]
    have hcK : algebraMap R L c ≠ 0 := (map_ne_zero_iff _ hRL).2 hc0
    have : algebraMap B L b = (algebraMap R K c)⁻¹ • ι (t * a) := by
      rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply R K L, ← key,
        inv_mul_cancel_left₀ hcK]
    rw [this]
    exact T.smul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) _
  have hinv : ∀ x ∈ T, x⁻¹ ∈ T := by
    intro x hx
    haveI : FiniteDimensional K T := hfdT
    have : IsAlgebraic K ((⟨x, hx⟩ : T) : L) :=
      ((IsIntegral.of_finite K (⟨x, hx⟩ : T)).map T.val).isAlgebraic
    exact Subalgebra.inv_mem_of_algebraic (A := T) this
  have htop : ∀ ℓ : L, ℓ ∈ T := by
    intro ℓ
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) ℓ
    show IsLocalization.mk' L x y ∈ T
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv]
    exact T.mul_mem (hB x) (hinv _ (hB y))
  haveI : FiniteDimensional K T := hfdT
  haveI : FiniteDimensional K L :=
    Module.Finite.of_surjective T.val.toLinearMap (fun ℓ => ⟨⟨ℓ, htop ℓ⟩, rfl⟩)
  haveI : IsIntegralClosure B R L :=
    { algebraMap_injective := IsFractionRing.injective B L
      isIntegral_iff := fun {x} => by
        constructor
        · intro hx
          exact (isIntegrallyClosed_iff L).1 inferInstance (hx.tower_top (A := B))
        · rintro ⟨y, rfl⟩
          exact (Algebra.IsIntegral.isIntegral (R := R) y).map (IsScalarTower.toAlgHom R B L) }
  exact IsIntegralClosure.finite R K L B

end SemialgMoments.Families.LiftFinite
