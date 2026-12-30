module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Krull intersection for noetherian normal domains

**`KrullInter.mem_of_forall_height_one`**: in a noetherian integrally closed domain `A` with
fraction field `K`, an element of `K` lying in `A_𝔭` for every height-one prime `𝔭` lies in `A`.
The key lemma `KrullInter.exists_height_one` produces, for `x ∉ A`, a height-one `𝔭` with
`x ∉ A_𝔭` (the `(bA : c)` maximal-colon argument).
-/

@[expose] public section
noncomputable section

open IsLocalRing

namespace KrullInter

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- `x ∈ A_𝔭`, expressed inside `K`. -/
def MemLoc (𝔭 : Ideal A) (x : K) : Prop := ∃ a s : A, s ∉ 𝔭 ∧ x * algebraMap A K s = algebraMap A K a

/-- If `𝔪 y ⊆ A` for the maximal ideal of a noetherian normal local domain (not a field) and
`y ∉ A`, then the maximal ideal is principal. -/
theorem principal_of_mul_le {R L : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field L] [Algebra R L] [IsFractionRing R L]
    (hne : maximalIdeal R ≠ ⊥) (y : L) (hy : ∀ m ∈ maximalIdeal R, ∃ r : R, algebraMap R L m * y = algebraMap R L r)
    (hyA : ¬ ∃ r : R, algebraMap R L r = y) : (maximalIdeal R).IsPrincipal := by
  classical
  by_cases hcase : ∀ m ∈ maximalIdeal R, ∃ r ∈ maximalIdeal R, algebraMap R L m * y = algebraMap R L r
  · exfalso
    apply hyA
    -- `y` stabilises the f.g. submodule `𝔪 ⊆ L`, hence is integral
    let N : Submodule R L := Submodule.map (Algebra.linearMap R L) (maximalIdeal R)
    have hN : N ≠ ⊥ := by
      intro h
      apply hne
      rw [eq_bot_iff]
      intro m hm
      have : algebraMap R L m ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap R L) hm
      rw [h, Submodule.mem_bot] at this
      exact (Submodule.mem_bot R).2 ((IsFractionRing.injective R L) (by simpa using this))
    have hfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
    have hint : IsIntegral R y := by
      refine isIntegral_of_smul_mem_submodule N hN hfg y ?_
      intro n hn
      obtain ⟨m, hm, rfl⟩ := (Submodule.mem_map (f := Algebra.linearMap R L)).1 hn
      obtain ⟨r, hr, hr'⟩ := hcase m hm
      refine (Submodule.mem_map (f := Algebra.linearMap R L)).2 ⟨r, hr, ?_⟩
      simp only [Algebra.linearMap_apply, smul_eq_mul]; rw [← hr', mul_comm]
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  · push Not at hcase
    obtain ⟨m, hm, hm'⟩ := hcase
    obtain ⟨u, hu⟩ := hy m hm
    have hu' : u ∉ maximalIdeal R := fun h => hm' u h hu
    have hunit : IsUnit u := by simpa using hu'
    refine ⟨m, ?_⟩
    apply le_antisymm
    · intro m' hm'
      obtain ⟨r, hr⟩ := hy m' hm'
      rw [Submodule.mem_span_singleton]
      refine ⟨r * hunit.unit⁻¹, ?_⟩
      apply IsFractionRing.injective R L
      simp only [smul_eq_mul, map_mul]
      have : algebraMap R L (hunit.unit⁻¹ : Rˣ) * algebraMap R L u = 1 := by
        rw [← map_mul]; simp
      calc algebraMap R L r * algebraMap R L ↑hunit.unit⁻¹ * algebraMap R L m
          = algebraMap R L m' * y * algebraMap R L ↑hunit.unit⁻¹ * algebraMap R L m := by rw [hr]
        _ = algebraMap R L m' * (algebraMap R L m * y) * algebraMap R L ↑hunit.unit⁻¹ := by ring
        _ = algebraMap R L m' * (algebraMap R L ↑hunit.unit⁻¹ * algebraMap R L u) := by rw [hu]; ring
        _ = algebraMap R L m' := by rw [this, mul_one]
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hm

/-- The height-one prime from the maximal-colon argument. -/
theorem exists_height_one [IsNoetherianRing A] [IsIntegrallyClosed A] (x : K)
    (hx : ¬ ∃ a : A, algebraMap A K a = x) :
    ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ 𝔭.height = 1 ∧ ¬ MemLoc 𝔭 x := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  let col : A → Ideal A := fun c => (Ideal.span {b} : Ideal A).colon (Ideal.span {c})
  have mem_col : ∀ c t, t ∈ col c ↔ t * c ∈ Ideal.span {b} := fun c t => by
    simp [col, Submodule.mem_colon_span_singleton]
  have ha : a * 1 ∉ Ideal.span {b} := by
    rw [mul_one, Ideal.mem_span_singleton']
    rintro ⟨c, hc⟩
    exact hx ⟨c, by rw [← hc, map_mul, mul_div_assoc, div_self hbK, mul_one]⟩
  let 𝒮 : Set (Ideal A) := {I | ∃ r, a * r ∉ Ideal.span {b} ∧ I = col (a * r)}
  obtain ⟨𝔭, ⟨r₀, hr₀, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian A A) 𝒮 ⟨_, 1, ha, rfl⟩
  have hprime : (col (a * r₀)).IsPrime := by
    refine ⟨fun htop => hr₀ ?_, fun {u v} huv => ?_⟩
    · have : (1 : A) ∈ col (a * r₀) := htop ▸ Submodule.mem_top
      simpa [mem_col] using this
    · by_contra hcon
      push Not at hcon
      obtain ⟨hu, hv⟩ := hcon
      have hu' : a * (r₀ * u) ∉ Ideal.span {b} := by
        intro h; apply hu; rw [mem_col]; simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have hle : col (a * r₀) ≤ col (a * (r₀ * u)) := by
        intro t ht
        rw [mem_col] at ht ⊢
        have := Ideal.mul_mem_right u _ ht
        simpa [mul_assoc] using this
      have heq : col (a * r₀) = col (a * (r₀ * u)) :=
        eq_of_le_of_not_lt hle (hmax _ ⟨r₀ * u, hu', rfl⟩)
      apply hv
      rw [heq, mem_col]
      have := (mem_col _ _).1 huv
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
  refine ⟨col (a * r₀), hprime, ?_, ?_⟩
  swap
  · rintro ⟨a', s, hs, hsx⟩
    apply hs
    rw [mem_col, Ideal.mem_span_singleton']
    refine ⟨a' * r₀, ?_⟩
    apply IsFractionRing.injective A K
    have : algebraMap A K a * algebraMap A K s = algebraMap A K a' * algebraMap A K b := by
      rw [div_mul_eq_mul_div, div_eq_iff hbK] at hsx; exact hsx
    simp only [map_mul]
    linear_combination (-(algebraMap A K r₀)) * this
  -- height one
  set 𝔭 := col (a * r₀) with h𝔭
  let R := Localization.AtPrime 𝔭
  let L := FractionRing R
  haveI : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization (S := R) 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  have hinjR : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R 𝔭.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp hinjR
  have hbmem : b ∈ 𝔭 := by rw [mem_col]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)
  have hbL : algebraMap A L b ≠ 0 := fun h => hb0 (hinj (by rw [h, map_zero]))
  have hne : maximalIdeal R ≠ ⊥ := by
    intro h
    have : algebraMap A R b ∈ maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔭 b).2 hbmem
    rw [h, Ideal.mem_bot] at this
    exact hb0 (hinjR (by rw [this, map_zero]))
  set y : L := algebraMap A L (a * r₀) / algebraMap A L b
  have hy : ∀ m ∈ maximalIdeal R, ∃ r : R, algebraMap R L m * y = algebraMap R L r := by
    intro m hm
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl m
    have ht : t ∈ 𝔭 := by
      have := (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔭 t).1
      apply this
      have hm' := Ideal.mul_mem_right (algebraMap A R s) _ hm
      rwa [IsLocalization.mk'_spec] at hm'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((mem_col _ _).1 ht)
    refine ⟨IsLocalization.mk' R c s, ?_⟩
    have hsL : algebraMap R L (algebraMap A R s) ≠ 0 := by
      intro h0
      apply (IsLocalization.map_units R (⟨s, s.2⟩ : 𝔭.primeCompl)).ne_zero
      exact (IsFractionRing.injective R L) (by rw [h0, map_zero])
    have e1 : algebraMap R L (IsLocalization.mk' R t s) * algebraMap R L (algebraMap A R s) =
        algebraMap R L (algebraMap A R t) := by rw [← map_mul, IsLocalization.mk'_spec]
    have e2 : algebraMap R L (IsLocalization.mk' R c s) * algebraMap R L (algebraMap A R s) =
        algebraMap R L (algebraMap A R c) := by rw [← map_mul, IsLocalization.mk'_spec]
    simp only [← IsScalarTower.algebraMap_apply] at e1 e2 hsL
    apply mul_right_cancel₀ hsL
    apply mul_right_cancel₀ hbL
    simp only [y]
    rw [div_eq_mul_inv]
    calc algebraMap R L (IsLocalization.mk' R t s) * (algebraMap A L (a * r₀) * (algebraMap A L b)⁻¹) *
          algebraMap A L ↑s * algebraMap A L b
        = (algebraMap R L (IsLocalization.mk' R t s) * algebraMap A L ↑s) * algebraMap A L (a * r₀) *
          ((algebraMap A L b)⁻¹ * algebraMap A L b) := by ring
      _ = algebraMap A L (t * (a * r₀)) := by rw [e1, inv_mul_cancel₀ hbL]; simp only [map_mul]; ring
      _ = algebraMap A L (c * b) := by rw [hc]
      _ = algebraMap R L (IsLocalization.mk' R c s) * algebraMap A L ↑s * algebraMap A L b := by
          rw [e2, map_mul]
  have hyA : ¬ ∃ r : R, algebraMap R L r = y := by
    rintro ⟨r, hr⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
    apply s.2
    show (s : A) ∈ col (a * r₀)
    rw [mem_col, Ideal.mem_span_singleton']
    refine ⟨c, hinj ?_⟩
    have e2 : algebraMap R L (IsLocalization.mk' R c s) * algebraMap R L (algebraMap A R s) =
        algebraMap R L (algebraMap A R c) := by rw [← map_mul, IsLocalization.mk'_spec]
    simp only [← IsScalarTower.algebraMap_apply] at e2
    rw [hr] at e2
    simp only [y] at e2
    rw [div_mul_eq_mul_div, div_eq_iff hbL] at e2
    simp only [map_mul] at e2 ⊢
    linear_combination -e2
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔭.primeCompl R inferInstance
  have hprin := principal_of_mul_le hne y hy hyA
  have hnf : ¬ IsField R := fun h => hne ((isField_iff_maximalIdeal_eq.1 h))
  haveI : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hnf).out 1 5).2 hprin
  have h1 : (maximalIdeal R).height = 1 := by
    have : ((maximalIdeal R).height : WithBot ℕ∞) = 1 := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one]
    exact_mod_cast this
  rw [← IsLocalization.height_under 𝔭.primeCompl (maximalIdeal R),
    Localization.AtPrime.under_maximalIdeal] at h1
  exact h1

/-- At a height-one prime of a noetherian normal domain the localisation is a DVR. -/
theorem dvr_of_height_one [IsNoetherianRing A] [IsIntegrallyClosed A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (h : 𝔭.height = 1) : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := by
  let R := Localization.AtPrime 𝔭
  haveI : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization (S := R) 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔭.primeCompl R inferInstance
  have hdim : ringKrullDim R = 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalization.height_under 𝔭.primeCompl (IsLocalRing.maximalIdeal R),
      Localization.AtPrime.under_maximalIdeal, h]
    rfl
  have hnf : ¬ IsField R := fun hf => by
    rw [ringKrullDim_eq_zero_of_isField hf] at hdim; exact zero_ne_one hdim
  haveI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.2 (by rw [hdim]; simp)
  haveI : Ring.DimensionLEOne R :=
    ⟨fun {J} hJ0 hJ => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance J hJ0 hJ⟩
  have hDD : IsDedekindDomain R := (isDedekindDomain_iff R (FractionRing R)).2
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} hx => (IsIntegrallyClosed.isIntegral_iff (R := R) (K := FractionRing R)).1 hx⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 1 3).2 hDD

/-- **Krull intersection.** -/
theorem mem_of_forall_height_one [IsNoetherianRing A] [IsIntegrallyClosed A] (x : K)
    (h : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → 𝔭.height = 1 → MemLoc 𝔭 x) : ∃ a : A, algebraMap A K a = x := by
  by_contra hx
  obtain ⟨𝔭, hp, h1, hn⟩ := exists_height_one x hx
  exact hn (h 𝔭 hp h1)

end KrullInter
