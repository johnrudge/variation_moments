module

public import SemialgMoments.Families.LiftMid
public import SemialgMoments.Families.CoreDer
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# The middle step at an arbitrary point

`A_q` is flat over `R` (faithfully flat descent from `T`) and unramified over `R` (derivations
vanish through the splitting idempotent `e`, then faithfully flat descent of `Ω`).  No condition
`𝔪_T = n T` is needed, so this applies at every evaluation point.
-/

@[expose] public section

open Algebra Module IsLocalRing TensorProduct

namespace LiftMid2

theorem flat_unr {R B A T : Type*} [CommRing R] [CommRing B] [CommRing A] [CommRing T]
    [Algebra R B] [Algebra B A] [Algebra R A] [IsScalarTower R B A]
    [Algebra R T] [Algebra A T] [IsScalarTower R A T] [IsLocalRing T] [Module.Flat R T]
    (ψ : B →ₐ[R] T) (hψ : ∀ b, ψ b = algebraMap A T (algebraMap B A b))
    (e : B ⊗[R] T) (h1 : CoreFlat.Ψ ψ e = 1)
    (h2 : ∀ b : B, (b ⊗ₜ[R] (1 : T)) * e = ((1 : B) ⊗ₜ[R] ψ b) * e)
    (q : Ideal A) [q.IsPrime] (hq : q = (maximalIdeal T).comap (algebraMap A T))
    (𝔭 : Ideal B) [𝔭.IsPrime] [IsLocalization 𝔭.primeCompl (Localization.AtPrime q)] :
    Module.Flat R (Localization.AtPrime q) ∧
      Algebra.FormallyUnramified R (Localization.AtPrime q) := by
  classical
  let Aq := Localization.AtPrime q
  have hqT : ∀ a : A, algebraMap A T a ∈ maximalIdeal T ↔ a ∈ q := fun a => by
    rw [hq, Ideal.mem_comap]
  have hu : ∀ s : q.primeCompl, IsUnit (algebraMap A T s) := fun s =>
    IsLocalRing.notMem_maximalIdeal.1 (fun h => s.2 ((hqT _).1 h))
  letI : Algebra Aq T := (IsLocalization.lift (M := q.primeCompl) (S := Aq) hu).toAlgebra
  haveI : IsScalarTower A Aq T := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap A T a = IsLocalization.lift hu (algebraMap A Aq a)
    rw [IsLocalization.lift_eq])
  haveI : IsScalarTower R Aq T := IsScalarTower.to₁₃₄ R A Aq T
  letI : Algebra B T := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B Aq T := IsScalarTower.of_algebraMap_eq (fun b => by
    change ψ b = algebraMap Aq T (algebraMap B Aq b)
    rw [hψ, IsScalarTower.algebraMap_apply B A Aq, ← IsScalarTower.algebraMap_apply A Aq T])
  haveI : Module.Flat B T := CoreFlat.flat ψ e h1 h2
  haveI : Module.Flat Aq T := (Module.flat_iff_of_isLocalization Aq 𝔭.primeCompl T).2 inferInstance
  have hmax : maximalIdeal Aq = q.map (algebraMap A Aq) :=
    (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hmapT : (maximalIdeal Aq).map (algebraMap Aq T) ≤ maximalIdeal T := by
    rw [hmax, Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
    exact fun x hx => (hqT x).2 hx
  haveI : IsLocalHom (algebraMap Aq T) := ⟨fun x hx => by
    by_contra hnu
    have : x ∈ maximalIdeal Aq := hnu
    exact (IsLocalRing.notMem_maximalIdeal.2 hx) (hmapT (Ideal.mem_map_of_mem _ this))⟩
  haveI : Module.FaithfullyFlat Aq T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨FlatDesc.flat (S := Aq) (T := T), ⟨?_⟩⟩
  -- unramified
  let M := T ⊗[Aq] Ω[Aq⁄R]
  let D' : Aq →ₗ[R] M := ((TensorProduct.mk Aq T Ω[Aq⁄R] 1).restrictScalars R) ∘ₗ
    (KaehlerDifferential.D R Aq).toLinearMap
  have hD' : ∀ x y : Aq, D' (x * y) = x • D' y + y • D' x := fun x y => by
    simp [D', Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  have hsmul : ∀ (a : Aq) (m : M), a • m = algebraMap Aq T a • m := fun a m =>
    (algebraMap_smul T a m).symm
  let D'' : B →ₗ[R] M := D' ∘ₗ (IsScalarTower.toAlgHom R B Aq).toLinearMap
  have hD'' : ∀ x y, D'' (x * y) = ψ x • D'' y + ψ y • D'' x := fun x y => by
    have hψ' : ∀ b, algebraMap Aq T (algebraMap B Aq b) = ψ b := fun b => by
      rw [hψ, IsScalarTower.algebraMap_apply B A Aq, ← IsScalarTower.algebraMap_apply A Aq T]
    simp only [D'', LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hD', hsmul,
      IsScalarTower.coe_toAlgHom', hψ']
  have h0 : ∀ b, D'' b = 0 := CoreDer.der_zero ψ e h1 h2 D'' hD''
  have hD0 : ∀ z : Aq, D' z = 0 := by
    intro z
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
    have hs := IsLocalization.mk'_spec Aq b s
    have key := hD' (IsLocalization.mk' Aq b s) (algebraMap B Aq s)
    rw [hs] at key
    have hb : D' (algebraMap B Aq b) = 0 := h0 b
    have hs0 : D' (algebraMap B Aq s) = 0 := h0 s
    rw [hb, hs0, smul_zero, zero_add] at key
    have hunit : IsUnit (algebraMap B Aq s) := IsLocalization.map_units Aq s
    obtain ⟨w, hw⟩ := hunit.exists_left_inv
    have := congrArg (fun m => w • m) key
    simp only [smul_zero, smul_smul, hw, one_smul] at this
    exact this.symm
  have hM : ∀ m : M, m = 0 := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => rfl
    | tmul t ω =>
      have hω : ω ∈ Submodule.span Aq (Set.range (KaehlerDifferential.D R Aq)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction generalizing t with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        have : t ⊗ₜ[Aq] KaehlerDifferential.D R Aq a = t • D' a := by
          change _ = t • ((1 : T) ⊗ₜ[Aq] KaehlerDifferential.D R Aq a)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, hD0, smul_zero]
      | zero => exact TensorProduct.tmul_zero _ _
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add, hx, hy, add_zero]
      | smul a x _ hx => rw [← TensorProduct.smul_tmul, hx]
    | add x y hx hy => rw [hx, hy, add_zero]
  haveI : Subsingleton M := ⟨fun a b => by rw [hM a, hM b]⟩
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right Aq T).1 this

variable {R K B L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B R L]
  [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra ℚ R]
  [IsNoetherianRing B] [IsIntegrallyClosed B] [FaithfulSMul R B] [Module.Finite R B]
  {A : Type*} [CommRing A] [IsDomain A] [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [IsScalarTower R A L] [Algebra B A] [IsScalarTower B A L] [IsScalarTower R B A]
  {T : Type*} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
  [IsLocalRing T] [Algebra R T] [Module.Flat R T] [FaithfulSMul R T]
  [Algebra A T] [IsScalarTower R A T]

include K B L in
/-- **The middle step for `A`, at any point.** -/
theorem isEtaleAt [Algebra.FinitePresentation R A]
    (hgd : ∀ Q : Ideal T, Q.IsPrime → (Q.comap (algebraMap R T)).height ≤ Q.height)
    (hunr : ∀ Q : Ideal T, Q.IsPrime → Q.height = 1 → Q.comap (algebraMap R T) ≠ ⊥ →
      ∃ g ∈ Q.comap (algebraMap R T), ∀ s : T, s ∉ Q → algebraMap R T g * s ∉ Q ^ 2)
    (q : Ideal A) [q.IsPrime] (hq : q = (maximalIdeal T).comap (algebraMap A T)) :
    Algebra.IsEtaleAt R q := by
  classical
  let ψ : B →ₐ[R] T := (IsScalarTower.toAlgHom R A T).comp (IsScalarTower.toAlgHom R B A)
  obtain ⟨e, h1, h2⟩ := CoreIdem.exists_idem (K := K) (L := L) ψ
    (CoreKey.key (K := K) (L := L) ψ hgd hunr)
  have hflat := CoreFlat.flat ψ e h1 h2
  letI : Algebra B T := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B A T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAL : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hinj : Function.Injective (algebraMap B A) := by
    intro x y h
    apply IsFractionRing.injective B L
    rw [IsScalarTower.algebraMap_apply B A L, h, ← IsScalarTower.algebraMap_apply]
  have hfrac : ∀ a : A, ∃ b s : B, s ≠ 0 ∧ algebraMap B A s * a = algebraMap B A b := by
    intro a
    obtain ⟨b, s, hs, hbs⟩ := IsFractionRing.div_surjective (A := B) (algebraMap A L a)
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hsL : algebraMap B L s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hs0
    refine ⟨b, s, hs0, hAL ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← hbs]
    field_simp
  let 𝔭 : Ideal B := q.comap (algebraMap B A)
  haveI := LiftMid.isLocalization hinj hfrac q hq 𝔭 rfl
  obtain ⟨h3, h4⟩ := flat_unr (A := A) ψ (fun _ => rfl) e h1 h2 q hq 𝔭
  haveI : Algebra.IsUnramifiedAt R q := h4
  exact LocEtale.isEtaleAt q

end LiftMid2

end
