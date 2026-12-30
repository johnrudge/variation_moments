module

public import SemialgMoments.Families.LiftHyp
public import SemialgMoments.Families.LiftMid2
public import SemialgMoments.Families.ShiftPS
public import SemialgMoments.Families.TaylorAn
public import SemialgMoments.Families.PowerNormal
public import SemialgMoments.Families.LiftNorm2
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Lemma lift, step 5a: local Artin–Mazur, proved

**`hyp5aP_all`**: `Hyp5aP k p` holds for every field `k ⊆ ℂ` of characteristic zero. At each
point `x ∈ Ω`, the Taylor map `A → ℂ⟦Z⟧` and the shifted embedding `k[X] → ℂ⟦Z⟧`, `X ↦ x + Z`,
satisfy the hypotheses of `LiftMid2.isEtaleAt` (KEY: flatness via the trace dual, unramifiedness
via derivations), with `B` the integral closure of `k[X]` in `Frac A`.
-/

@[expose] public section

open MvPolynomial

namespace SemialgMoments.Families.LiftFun

variable {k : Type*} [Field k] [Algebra k ℂ] [CharZero k] {p : ℕ} {Ω : Set (Fin p → ℝ)}

/-- Polynomials vanishing on a nonempty open subset of `ℝ^p` vanish. -/
theorem coordA_injective (hΩ : GoodDom Ω) (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A) :
    Function.Injective (coordA A hc) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨y0, hy0⟩ := hΩ.ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen y0 hy0
  have hval : ∀ t : Fin p → ℝ, (ht : t ∈ Ω) →
      MvPolynomial.eval (fun i => ((t i : ℝ) : ℂ)) (MvPolynomial.map (algebraMap k ℂ) P) = 0 := by
    intro t ht
    have := congrArg (fun f : A => (f : Ω → ℂ) ⟨t, ht⟩) hP
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at this
    rw [← this, MvPolynomial.eval_map]
    have h2 := congrArg (fun φ => φ P) (coordHom_eval (k := k) Ω ⟨t, ht⟩)
    simp only [RingHom.comp_apply, coe_eval₂Hom] at h2
    exact h2.symm
  have hQ : MvPolynomial.map (algebraMap k ℂ) P = 0 := by
    refine MvPolynomial.funext_set (fun i => (fun r : ℝ => (r : ℂ)) '' Set.Ioo (y0 i - ε) (y0 i + ε))
      (fun i => (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn) ?_
    intro z hz
    choose t ht htz using fun i => hz i (Set.mem_univ i)
    have hzt : z = fun i => ((t i : ℝ) : ℂ) := funext fun i => (htz i).symm
    have htb : t ∈ Ω := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(ht i).1, (ht i).2])
    rw [hzt, hval t htb, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap k ℂ).injective (by rw [hQ, map_zero])

/-- The Taylor map restricted to `A`. -/
noncomputable def taylorA (hΩ : GoodDom Ω) (A : Subalgebra k (Ω → ℂ)) (han : ∀ h ∈ A, h ∈ anC Ω)
    (x : Ω) : A →+* MvPowerSeries (Fin p) ℂ :=
  (taylor hΩ.isOpen x).comp
    { toFun := fun a => ⟨a, han a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem taylorA_comp (hΩ : GoodDom Ω) (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A)
    (han : ∀ h ∈ A, h ∈ anC Ω) (x : Ω) :
    (taylorA hΩ A han x).comp (coordA A hc).toRingHom =
      ShiftPS.shift (k := k) (fun i => (((x : Fin p → ℝ) i : ℝ) : ℂ)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, ShiftPS.shift_C]
    have e : (⟨((coordA A hc (C c) : A) : Ω → ℂ), han _ (coordA A hc (C c)).2⟩ : anC Ω) =
        algebraMap ℂ (anC Ω) (algebraMap k ℂ c) := Subtype.ext (by
      funext y; simp [coordA, coordHom])
    change taylor hΩ.isOpen x ⟨((coordA A hc (C c) : A) : Ω → ℂ), _⟩ = _
    rw [e, taylor_const]
  · intro i
    rw [RingHom.comp_apply, ShiftPS.shift_X]
    have e : (⟨((coordA A hc (X i) : A) : Ω → ℂ), han _ (coordA A hc (X i)).2⟩ : anC Ω) =
        ⟨coordF Ω i, coordF_anC i⟩ := Subtype.ext (by
      funext y; simp [coordA, coordHom])
    change taylor hΩ.isOpen x ⟨((coordA A hc (X i) : A) : Ω → ℂ), _⟩ = _
    rw [e, taylor_coord]

set_option maxHeartbeats 4000000 in
/-- **Local Artin–Mazur at every point.** -/
theorem etaleAtEval_all (hΩ : GoodDom Ω) (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A)
    (han : ∀ h ∈ A, h ∈ anC Ω) (hft : Algebra.FiniteType k A) (hic : IsIntegrallyClosed A)
    (halg : AlgOverCoords A) (x : Ω) : EtaleAtEval A hc x := by
  classical
  haveI : IsDomain A := sub_isDomain hΩ A han
  haveI := hft
  haveI := hic
  let R := MvPolynomial (Fin p) k
  letI : Algebra R A := (coordA A hc).toRingHom.toAlgebra
  haveI : IsScalarTower k R A :=
    IsScalarTower.of_algebraMap_eq (fun r => ((coordA A hc).commutes r).symm)
  haveI : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  haveI : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hRA : Function.Injective (algebraMap R A) := coordA_injective hΩ A hc
  let L := FractionRing A
  let K := FractionRing R
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]; exact (IsFractionRing.injective A L).comp hRA
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 hRL
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hRA
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  letI : Algebra K L := FractionRing.liftAlgebra R L
  haveI : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  -- algebraicity
  have halgA : ∀ a : A, IsAlgebraic R a := by
    intro a
    letI : Algebra R (Ω → ℂ) := (coordHom k Ω).toAlgebra
    let f : A →ₐ[R] (Ω → ℂ) :=
      { toRingHom := A.val.toRingHom
        commutes' := fun r => rfl }
    exact (isAlgebraic_algHom_iff f Subtype.val_injective).1 (halg a a.2)
  haveI : FiniteDimensional K L := by
    obtain ⟨s, hs⟩ := hft.out
    let S : Set L := algebraMap A L '' (s : Set A)
    let E := IntermediateField.adjoin K S
    haveI : Finite S := (s.finite_toSet.image _).to_subtype
    have hint : ∀ z ∈ S, IsIntegral K z := by
      rintro _ ⟨a, -, rfl⟩
      exact (((halgA a).algHom (IsScalarTower.toAlgHom R A L)).extendScalars
        (IsFractionRing.injective R K)).isIntegral
    haveI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hint
    have hA : ∀ a : A, algebraMap A L a ∈ E := by
      intro a
      have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem a ha => exact IntermediateField.subset_adjoin K S ⟨a, ha, rfl⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply k R A, ← IsScalarTower.algebraMap_apply R A L,
          IsScalarTower.algebraMap_apply R K L]
        exact E.algebraMap_mem _
      | add a b _ _ ha hb => rw [RingHom.map_add]; exact E.add_mem ha hb
      | mul a b _ _ ha hb => rw [RingHom.map_mul]; exact E.mul_mem ha hb
    have hE : E = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
      exact E.div_mem (hA a) (hA b)
    have : FiniteDimensional K (⊤ : IntermediateField K L) := hE ▸ inferInstance
    exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  -- the integral closure
  let B := integralClosure R L
  haveI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  haveI : IsNoetherianRing B := IsIntegralClosure.isNoetherianRing R K L B
  haveI : Module.Finite R B := IsIntegralClosure.finite R K L B
  haveI : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 (by
    intro a b h
    apply hRL
    rw [IsScalarTower.algebraMap_apply R B L, h, ← IsScalarTower.algebraMap_apply])
  -- `B ⊆ A`
  let ιA : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have hιA : Function.Injective ιA := IsFractionRing.injective A L
  have hBA : B ≤ ιA.range := by
    intro b hb
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((show IsIntegral R b from hb).tower_top (A := A))
    exact ⟨y, hy⟩
  let gBA : B →ₐ[R] A := (AlgEquiv.ofInjective ιA hιA).symm.toAlgHom.comp (Subalgebra.inclusion hBA)
  letI : Algebra B A := gBA.toRingHom.toAlgebra
  haveI : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq (fun r => (gBA.commutes r).symm)
  haveI : IsScalarTower B A L := IsScalarTower.of_algebraMap_eq (fun b => by
    change (b : L) = ιA ((AlgEquiv.ofInjective ιA hιA).symm (Subalgebra.inclusion hBA b))
    rw [← AlgEquiv.ofInjective_apply ιA hιA, AlgEquiv.apply_symm_apply]
    rfl)
  -- the power series ring
  let a : Fin p → ℂ := fun i => (((x : Fin p → ℝ) i : ℝ) : ℂ)
  let T := MvPowerSeries (Fin p) ℂ
  letI : Algebra R T := (ShiftPS.shift (k := k) a).toAlgebra
  haveI : Module.Flat R T := ShiftPS.shift_flat a
  haveI : FaithfulSMul R T :=
    (faithfulSMul_iff_algebraMap_injective R T).2 (ShiftPS.shift_injective a)
  haveI : IsIntegrallyClosed T := PowerNormal.isIntegrallyClosed
  letI : Algebra A T := (taylorA hΩ A han x).toAlgebra
  haveI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq (fun r => by
    change ShiftPS.shift a r = taylorA hΩ A han x (coordA A hc r)
    rw [← taylorA_comp hΩ A hc han x]; rfl)
  let q : Ideal A := RingHom.ker (evalA A x).toRingHom
  haveI hqp : q.IsPrime := RingHom.ker_isPrime _
  have hq : q = (IsLocalRing.maximalIdeal T).comap (algebraMap A T) := by
    ext f
    simp only [q, RingHom.mem_ker, Ideal.mem_comap]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
    change _ ↔ MvPowerSeries.constantCoeff (taylor hΩ.isOpen x ⟨f, han f f.2⟩) = 0
    rw [constantCoeff_taylor]; rfl
  haveI : IsDomain T := NoZeroDivisors.to_isDomain T
  haveI : IsNoetherianRing T := inferInstance
  haveI : IsLocalRing T := inferInstance
  haveI : Algebra.IsSeparable K L := inferInstance
  haveI : IsIntegralClosure B R L := inferInstance
  have hgd : ∀ Q : Ideal T, Q.IsPrime → (Q.comap (algebraMap R T)).height ≤ Q.height :=
    fun Q hQ => by haveI := hQ; exact ShiftPS.height_comap_le_of_flat _ (ShiftPS.shift_flat a) Q
  have hun : ∀ Q : Ideal T, Q.IsPrime → Q.height = 1 → Q.comap (algebraMap R T) ≠ ⊥ →
      ∃ g ∈ Q.comap (algebraMap R T), ∀ s : T, s ∉ Q → algebraMap R T g * s ∉ Q ^ 2 :=
    fun Q hQ h1 hne => ShiftPS.hunr a Q hQ h1 hne
  have het : Algebra.IsEtaleAt R q :=
    LiftMid2.isEtaleAt (K := K) (B := B) (L := L) (A := A) (T := T) hgd hun q hq
  exact het

theorem hyp5aP_all (p : ℕ) : Hyp5aP k p :=
  fun _ hΩ A hc han hft hic halg x => etaleAtEval_all hΩ A hc han hft hic halg x

end SemialgMoments.Families.LiftFun

end
