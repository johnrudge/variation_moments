module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Theorem E: derivations with prescribed values on a transcendence basis

In characteristic zero, for a transcendence basis `v` of `L/F` and arbitrary values `c`, there is
an `F`-derivation `D` of `L` with `D (v i) = c i`. Proof: `L` is formally étale over the polynomial
subalgebra `F[v]` (a localization followed by a separable algebraic extension), so the map
`F[v] → L[ε]`, `v i ↦ v i + ε c i`, extends to `L`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A type synonym for the dual numbers, to carry a non-standard algebra structure. -/
def Tw (L : Type*) := TrivSqZeroExt L L

instance (L : Type*) [CommRing L] : CommRing (Tw L) :=
  inferInstanceAs (CommRing (TrivSqZeroExt L L))

/-- The identity map `Tw L → TrivSqZeroExt L L`. -/
def Tw.val {L : Type*} (x : Tw L) : TrivSqZeroExt L L := x

theorem Tw.val_mul {L : Type*} [CommRing L] (a b : Tw L) : Tw.val (a * b) = Tw.val a * Tw.val b :=
  rfl
theorem Tw.val_injective {L : Type*} : Function.Injective (Tw.val (L := L)) := fun _ _ h => h
theorem Tw.val_zero {L : Type*} [CommRing L] : Tw.val (0 : Tw L) = 0 := rfl

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F]

theorem exists_derivation_of_isTranscendenceBasis {ι : Type*} {v : ι → L}
    (hv : IsTranscendenceBasis F v) (c : ι → L) :
    ∃ D : Derivation F L L, ∀ i, D (v i) = c i := by
  classical
  set P := Algebra.adjoin F (Set.range v) with hP
  let ψ0 : MvPolynomial ι F →ₐ[F] TrivSqZeroExt L L :=
    MvPolynomial.aeval fun i => inl (v i) + inr (c i)
  let ψ : P →ₐ[F] TrivSqZeroExt L L := ψ0.comp hv.1.aevalEquiv.symm.toAlgHom
  have hψX : ∀ i, ψ (hv.1.aevalEquiv (MvPolynomial.X i)) = inl (v i) + inr (c i) := by
    intro i; simp [ψ, ψ0]
  have hcomp : (fstHom F L L).comp ψ0 = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext; intro i; simp [ψ0]
  have hfst : ∀ p : P, (ψ p).fst = (p : L) := by
    intro p
    obtain ⟨q, rfl⟩ := hv.1.aevalEquiv.surjective p
    have : ψ (hv.1.aevalEquiv q) = ψ0 q := by
      simp [ψ]
    rw [this, AlgebraicIndependent.aevalEquiv_apply_coe, ← hcomp]; rfl
  let _ : Algebra P (Tw L) := ψ.toRingHom.toAlgebra
  let g : Tw L →ₐ[P] L :=
    { toRingHom := (fstHom ℤ L L : TrivSqZeroExt L L →+* L)
      commutes' := fun p => hfst p }
  have hg : ∀ x : Tw L, g x = (Tw.val (x)).fst := fun _ => rfl
  have hsurj : Function.Surjective g := fun x => ⟨(inl x : TrivSqZeroExt L L), rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : Tw L →+* L)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    rw [RingHom.mem_ker] at ha hb
    rw [Ideal.mem_bot]
    apply Tw.val_injective
    rw [Tw.val_mul, Tw.val_zero]
    apply TrivSqZeroExt.ext
    · simp [show (Tw.val (a)).fst = 0 from ha]
    · simp [snd_mul, show (Tw.val (a)).fst = 0 from ha,
        show (Tw.val (b)).fst = 0 from hb]
  -- formal étaleness of `L` over `P`
  have : Algebra.FormallyEtale P (IntermediateField.adjoin F (Set.range v)) :=
    .of_isLocalization (nonZeroDivisors P)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range v)) L :=
    hv.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin F (Set.range v)) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (IntermediateField.adjoin F (Set.range v)) L :=
    .of_isSeparable _ _
  have : Algebra.FormallyEtale P L :=
    .comp P (IntermediateField.adjoin F (Set.range v)) L
  let s : L →ₐ[P] Tw L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P L) g hsurj hnil
  have hs : ∀ x, (Tw.val (s x)).fst = x := fun x => by
    rw [← hg]; exact Algebra.FormallySmooth.liftOfSurjective_apply _ g hsurj hnil x
  have hsP : ∀ p : P, Tw.val (s (p : L)) = ψ p := fun p => by
    have := s.commutes p
    exact this
  have hsF : ∀ f : F, Tw.val (s (algebraMap F L f)) = inl (algebraMap F L f) := by
    intro f
    have h1 := hsP (algebraMap F P f)
    rw [show ((algebraMap F P f : P) : L) = algebraMap F L f from rfl] at h1
    rw [h1, AlgHom.commutes, algebraMap_eq_inl']
  let Dl : L →ₗ[F] L :=
    { toFun := fun x => (Tw.val (s x)).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun f x => by
        change (Tw.val (s (f • x))).snd = f • (Tw.val (s x)).snd
        rw [Algebra.smul_def, map_mul]
        change (Tw.val (s (algebraMap F L f)) * Tw.val (s x)).snd = _
        rw [hsF]
        rw [snd_mul]; simp [Algebra.smul_def] }
  refine ⟨Derivation.mk' Dl fun x y => ?_, fun i => ?_⟩
  · show (Tw.val (s (x * y))).snd = _
    rw [map_mul, Tw.val_mul, snd_mul, hs, hs]
    simp [Dl, smul_eq_mul, mul_comm, add_comm]
  · change (Tw.val (s (v i))).snd = c i
    have hv' : v i = ((hv.1.aevalEquiv (MvPolynomial.X i) : P) : L) := by
      rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    rw [hv', hsP, hψX]
    simp

/-- A dual family of derivations for an algebraically independent tuple. -/
theorem exists_derivations_dual {κ : Type*} [DecidableEq κ] {t : κ → L}
    (ht : AlgebraicIndependent F t) :
    ∃ D : κ → Derivation F L L, ∀ i j, D j (t i) = if i = j then 1 else 0 := by
  classical
  have hs : AlgebraicIndepOn F id (Set.range t) := by
    simpa [AlgebraicIndepOn] using ht.to_subtype_range
  obtain ⟨T, hsT, hT⟩ := exists_isTranscendenceBasis_superset hs
  have hinj := ht.injective
  refine ⟨fun j => (exists_derivation_of_isTranscendenceBasis hT
    (fun x => if (x : L) = t j then 1 else 0)).choose, fun i j => ?_⟩
  have := (exists_derivation_of_isTranscendenceBasis hT
    (fun x => if (x : L) = t j then 1 else 0)).choose_spec ⟨t i, hsT ⟨i, rfl⟩⟩
  simp only at this
  rw [this]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right (fun h => hij (hinj h)), ite_eq_right hij]

end SemialgMoments.ThmE
