module

public import SemialgMoments.Families.CoreKey
public import SemialgMoments.Families.CoreFlat
public import SemialgMoments.Families.CoreDesc
public import SemialgMoments.Families.FlatDesc
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import SemialgMoments.Families.LocEtale

/-!
# The middle step: `B_𝔭` is flat and unramified over `R`

`B` is the integral closure of `R` in `L`, and `ψ : B → T` maps into a local normal domain `T`
that is flat over `R` and has `𝔪_T = n T`.  With KEY's hypotheses on `T`, the localization
`B_𝔭` at `𝔭 = ψ⁻¹ 𝔪_T` is flat over `R` and unramified at `𝔭`.
-/

@[expose] public section

open Algebra Module IsLocalRing

namespace LiftMid

variable {R K B L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B R L]

section
variable [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra ℚ R]
  [IsNoetherianRing B] [IsIntegrallyClosed B] [FaithfulSMul R B] [Module.Finite R B]
  {T : Type*} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
  [IsLocalRing T] [Algebra R T] [Module.Flat R T] [FaithfulSMul R T]

include K L in
/-- `T` is flat over `B` (KEY + CoreIdem + CoreFlat). -/
theorem flat_B (ψ : B →ₐ[R] T)
    (hgd : ∀ Q : Ideal T, Q.IsPrime → (Q.comap (algebraMap R T)).height ≤ Q.height)
    (hunr : ∀ Q : Ideal T, Q.IsPrime → Q.height = 1 → Q.comap (algebraMap R T) ≠ ⊥ →
      ∃ g ∈ Q.comap (algebraMap R T), ∀ s : T, s ∉ Q → algebraMap R T g * s ∉ Q ^ 2) :
    letI := ψ.toRingHom.toAlgebra
    Module.Flat B T := by
  obtain ⟨e, h1, h2⟩ := CoreIdem.exists_idem (K := K) (L := L) ψ
    (CoreKey.key (K := K) (L := L) ψ hgd hunr)
  exact CoreFlat.flat ψ e h1 h2

end

/-- **Flat and unramified at `𝔭`.** If `T` is local, flat over `R` and over `B`, and
`𝔪_T = n T`, then `B_𝔭` (for `𝔭 = 𝔪_T ∩ B`) is flat over `R` and `B` is unramified at `𝔭`. -/
theorem flat_unr {R B T : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B]
    [Algebra B T] [Algebra R T] [IsScalarTower R B T] [IsLocalRing T] [Module.Flat R T]
    [Module.Flat B T] [Algebra.IsIntegral R B] [Module.Finite R B] [Algebra ℚ R]
    (n : Ideal R) (hn : maximalIdeal T = n.map (algebraMap R T))
    (𝔭 : Ideal B) [𝔭.IsPrime] (h𝔭 : 𝔭 = (maximalIdeal T).comap (algebraMap B T)) :
    Module.Flat R (Localization.AtPrime 𝔭) ∧ Algebra.IsUnramifiedAt R 𝔭 := by
  classical
  let Bp := Localization.AtPrime 𝔭
  have hmem : ∀ x : B, algebraMap B T x ∈ maximalIdeal T ↔ x ∈ 𝔭 := fun x => by
    rw [h𝔭, Ideal.mem_comap]
  have hu : ∀ s : 𝔭.primeCompl, IsUnit (algebraMap B T s) := fun s =>
    IsLocalRing.notMem_maximalIdeal.1 (fun h => s.2 ((hmem _).1 h))
  letI : Algebra Bp T := (IsLocalization.lift (M := 𝔭.primeCompl) (S := Bp) hu).toAlgebra
  haveI : IsScalarTower B Bp T := IsScalarTower.of_algebraMap_eq (fun b => by
    change algebraMap B T b = IsLocalization.lift hu (algebraMap B Bp b)
    rw [IsLocalization.lift_eq])
  haveI : IsScalarTower R Bp T := IsScalarTower.to₁₃₄ R B Bp T
  haveI : Module.Flat Bp T := (Module.flat_iff_of_isLocalization Bp 𝔭.primeCompl T).2 inferInstance
  have hmax : maximalIdeal Bp = 𝔭.map (algebraMap B Bp) :=
    (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hmapT : (maximalIdeal Bp).map (algebraMap Bp T) ≤ maximalIdeal T := by
    rw [hmax, Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
    exact fun x hx => (hmem x).2 hx
  haveI : IsLocalHom (algebraMap Bp T) := ⟨fun x hx => by
    by_contra hnu
    have : x ∈ maximalIdeal Bp := hnu
    exact (IsLocalRing.notMem_maximalIdeal.2 hx) (hmapT (Ideal.mem_map_of_mem _ this))⟩
  haveI : Module.FaithfullyFlat Bp T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨FlatDesc.flat (S := Bp) (T := T), ?_⟩
  -- unramified
  let p := 𝔭.under R
  let := Localization.AtPrime.algebraOfLiesOver p 𝔭
  haveI : CharZero p.ResidueField := charZero_of_injective_ringHom
    (f := (algebraMap R p.ResidueField).comp (algebraMap ℚ R)) (RingHom.injective _)
  rw [Algebra.isUnramifiedAt_iff_map_eq R p 𝔭]
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · rw [hmax, IsScalarTower.algebraMap_eq R B Bp, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  · have hnp : n ≤ p := by
      intro r hr
      change algebraMap R B r ∈ 𝔭
      rw [← hmem, ← IsScalarTower.algebraMap_apply, hn]
      exact Ideal.mem_map_of_mem _ hr
    rw [hmax, Ideal.map_le_iff_le_comap]
    intro c hc
    have hcT : algebraMap B T c ∈ (n.map (algebraMap R B)).map (algebraMap B T) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← hn]
      exact (hmem c).2 hc
    obtain ⟨u, hu1, hu2⟩ := CoreDesc.desc _ c hcT (maximalIdeal T) (Ideal.IsPrime.ne_top inferInstance)
    have huB : u ∈ 𝔭.primeCompl := fun h => hu1 ((hmem u).2 h)
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units Bp (⟨u, huB⟩ : 𝔭.primeCompl)), ← map_mul]
    have : algebraMap B Bp (u * c) ∈ (n.map (algebraMap R B)).map (algebraMap B Bp) :=
      Ideal.mem_map_of_mem _ hu2
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
    exact Ideal.map_mono hnp this

/-- **`A_q = B_𝔭`.** If `B ⊆ A` with `A` inside the fraction field of `B`, and `T` is a local
ring flat over `B` receiving `A`, then `A_q` (`q = 𝔪_T ∩ A`) is the localization of `B` at
`𝔭 = 𝔪_T ∩ B`. -/
theorem isLocalization {B A T : Type*} [CommRing B] [CommRing A] [IsDomain A] [CommRing T]
    [Algebra B A] [Algebra A T] [Algebra B T] [IsScalarTower B A T] [IsLocalRing T]
    [Module.Flat B T] (hinj : Function.Injective (algebraMap B A))
    (hfrac : ∀ a : A, ∃ b s : B, s ≠ 0 ∧ algebraMap B A s * a = algebraMap B A b)
    (q : Ideal A) [q.IsPrime] (hq : q = (maximalIdeal T).comap (algebraMap A T))
    (𝔭 : Ideal B) [𝔭.IsPrime] (h𝔭 : 𝔭 = q.comap (algebraMap B A)) :
    IsLocalization 𝔭.primeCompl (Localization.AtPrime q) := by
  classical
  have hmem : ∀ x : B, algebraMap B A x ∈ q ↔ x ∈ 𝔭 := fun x => by rw [h𝔭, Ideal.mem_comap]
  have hqT : ∀ a : A, algebraMap A T a ∈ maximalIdeal T ↔ a ∈ q := fun a => by
    rw [hq, Ideal.mem_comap]
  -- every element of `A` is a fraction with denominator outside `𝔭`
  have key : ∀ a : A, ∃ b s : B, s ∉ 𝔭 ∧ algebraMap B A s * a = algebraMap B A b := by
    intro a
    obtain ⟨b, s, hs0, hsa⟩ := hfrac a
    have hc : algebraMap B T b ∈ (Ideal.span {s}).map (algebraMap B T) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
      refine ⟨algebraMap A T a, ?_⟩
      rw [IsScalarTower.algebraMap_apply B A T b, IsScalarTower.algebraMap_apply B A T s,
        ← map_mul, mul_comm, hsa]
    obtain ⟨u, hu1, hu2⟩ := CoreDesc.desc _ b hc (maximalIdeal T)
      (Ideal.IsPrime.ne_top inferInstance)
    obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.1 hu2
    refine ⟨b', u, fun h => hu1 ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_apply B A T]; exact (hqT _).2 ((hmem u).2 h)
    · have hs : algebraMap B A s ≠ 0 := (map_ne_zero_iff _ hinj).2 hs0
      apply mul_left_cancel₀ hs
      rw [← mul_assoc, mul_comm (algebraMap B A s), mul_assoc, hsa, ← map_mul, ← map_mul,
        ← hb', mul_comm]
  rw [isLocalization_iff]
  refine ⟨fun s => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply B A]
    exact IsLocalization.map_units (M := q.primeCompl) _ ⟨_, fun h => s.2 ((hmem _).1 h)⟩
  · obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    obtain ⟨ba, sa, hsa, ha⟩ := key a
    obtain ⟨bt, st, hst, ht⟩ := key t
    have hbt : bt ∉ 𝔭 := fun h => by
      rw [← hmem, ← ht] at h
      exact ((Ideal.IsPrime.mem_or_mem inferInstance h).elim (fun h' => hst ((hmem _).1 h'))
        t.2)
    refine ⟨⟨ba * st, ⟨sa * bt, Ideal.IsPrime.mul_notMem inferInstance hsa hbt⟩⟩, ?_⟩
    simp only [IsScalarTower.algebraMap_apply B A (Localization.AtPrime q), map_mul]
    rw [← ha, ← ht, map_mul, map_mul]
    have := IsLocalization.mk'_spec (Localization.AtPrime q) a t
    linear_combination (algebraMap A (Localization.AtPrime q) (algebraMap B A sa) *
      algebraMap A (Localization.AtPrime q) (algebraMap B A st)) * this
  · have : algebraMap B A x = algebraMap B A y := by
      rw [IsScalarTower.algebraMap_apply B A (Localization.AtPrime q),
        IsScalarTower.algebraMap_apply B A (Localization.AtPrime q) y] at h
      exact IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors h
    simp [hinj this]

/-- Transport flatness and unramifiedness along `A_q ≅ B_𝔭`. -/
theorem transfer {R B A : Type*} [CommRing R] [CommRing B] [CommRing A] [Algebra R B]
    [Algebra B A] [Algebra R A] [IsScalarTower R B A]
    (q : Ideal A) [q.IsPrime] (𝔭 : Ideal B) [𝔭.IsPrime]
    [IsLocalization 𝔭.primeCompl (Localization.AtPrime q)]
    (h : Module.Flat R (Localization.AtPrime 𝔭) ∧ Algebra.IsUnramifiedAt R 𝔭) :
    Module.Flat R (Localization.AtPrime q) ∧ Algebra.IsUnramifiedAt R q := by
  obtain ⟨h1, h2⟩ := h
  let e : Localization.AtPrime 𝔭 ≃ₐ[B] Localization.AtPrime q :=
    IsLocalization.algEquiv 𝔭.primeCompl _ _
  let e' : Localization.AtPrime 𝔭 ≃ₐ[R] Localization.AtPrime q := e.restrictScalars R
  have : Algebra.FormallyUnramified R (Localization.AtPrime 𝔭) := h2
  exact ⟨Module.Flat.of_linearEquiv e'.symm.toLinearEquiv, Algebra.FormallyUnramified.of_equiv e'⟩

section
variable [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra ℚ R]
  [IsNoetherianRing B] [IsIntegrallyClosed B] [FaithfulSMul R B] [Module.Finite R B]
  {A : Type*} [CommRing A] [IsDomain A] [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [IsScalarTower R A L] [Algebra B A] [IsScalarTower B A L] [IsScalarTower R B A]
  {T : Type*} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
  [IsLocalRing T] [Algebra R T] [Module.Flat R T] [FaithfulSMul R T]
  [Algebra A T] [IsScalarTower R A T]

include K B L in
/-- **The middle step for `A`.** `A_q` is flat over `R` and `A` is unramified at `q`, hence
`A` is étale at `q` when finitely presented. -/
theorem isEtaleAt [Algebra.FinitePresentation R A]
    (hgd : ∀ Q : Ideal T, Q.IsPrime → (Q.comap (algebraMap R T)).height ≤ Q.height)
    (hunr : ∀ Q : Ideal T, Q.IsPrime → Q.height = 1 → Q.comap (algebraMap R T) ≠ ⊥ →
      ∃ g ∈ Q.comap (algebraMap R T), ∀ s : T, s ∉ Q → algebraMap R T g * s ∉ Q ^ 2)
    (n : Ideal R) (hn : maximalIdeal T = n.map (algebraMap R T))
    (q : Ideal A) [q.IsPrime] (hq : q = (maximalIdeal T).comap (algebraMap A T)) :
    Algebra.IsEtaleAt R q := by
  classical
  let ψ : B →ₐ[R] T := (IsScalarTower.toAlgHom R A T).comp (IsScalarTower.toAlgHom R B A)
  have hflat := flat_B (K := K) (L := L) ψ hgd hunr
  letI : Algebra B T := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B A T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R T r = algebraMap A T (algebraMap B A (algebraMap R B r))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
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
  have h𝔭 : 𝔭 = (maximalIdeal T).comap (algebraMap B T) := by
    ext x; simp only [𝔭, Ideal.mem_comap, hq]; rfl
  haveI := isLocalization hinj hfrac q hq 𝔭 rfl
  have h := transfer (R := R) q 𝔭 (flat_unr n hn 𝔭 h𝔭)
  haveI := h.1; haveI := h.2
  exact LocEtale.isEtaleAt q

end

end LiftMid

end
