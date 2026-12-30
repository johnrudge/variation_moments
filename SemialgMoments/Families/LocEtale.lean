module

public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Flat.Localization

/-!
# Étale at a prime from local flatness and unramifiedness

A finitely presented `R`-algebra `S` that is unramified at a prime `q`, and whose localization
`S_q` is flat over `R`, is étale at `q`.  (Mathlib's `IsEtaleAt.of_isUnramifiedAt_of_flat`
assumes global flatness.)
-/

@[expose] public section

open TensorProduct IsLocalRing

namespace LocEtale

local notation "𝓀[" R "]" => ResidueField R

attribute [local instance] Algebra.FormallyEtale.of_formallyUnramified_of_field

theorem isEtaleAt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q)] [Algebra.IsUnramifiedAt R q] :
    Algebra.IsEtaleAt R q := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom (M := Algebra.algebraMapSubmonoid S p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have : IsScalarTower R Rp Sq := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq R Sp Sq, IsScalarTower.algebraMap_eq R Rp Sp,
      IsScalarTower.algebraMap_eq Rp Sp Sq, RingHom.comp_assoc]
  have : Module.Flat Rp Sq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Sq).2 ‹_›
  have : Algebra.FormallyUnramified R Sq := ‹Algebra.IsUnramifiedAt R q›
  have : Algebra.FormallyUnramified Rp Sq := .of_restrictScalars R _ _
  have : Algebra.EssFiniteType R Sq := inferInstance
  have : Algebra.EssFiniteType Rp Sq := .of_comp R _ _
  have : IsLocalHom (algebraMap Rp Sq) := inferInstance
  have : Algebra.FormallySmooth 𝓀[Rp] (𝓀[Rp] ⊗[Rp] Sq) := inferInstance
  have : Algebra.FormallySmooth Rp Sq :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (R := Rp) (S := Sq) (P := Sp)
      (Algebra.algebraMapSubmonoid _ q.primeCompl)
  have : Algebra.FormallySmooth R Sq := .comp R Rp Sq
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end LocEtale

end
