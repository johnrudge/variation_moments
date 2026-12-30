module

public import SemialgMoments.Families.LiftNorm
public import SemialgMoments.Families.LiftFinite
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lemma lift: `A₁` is of finite type

**`normClo_finiteType`**: if `A₀` is of finite type over `k` (characteristic zero), then so is its
analytic normalisation `normClo A₀`. Proof: Noether normalisation `k[y] ⊆ A₀` and `finite_of_frac`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Families.LiftFun

variable {k : Type*} [Field k] [Algebra k ℂ] {p : ℕ} {Ω : Set (Fin p → ℝ)}

theorem sub_isDomain (hΩ : GoodDom Ω) (S : Subalgebra k (Ω → ℂ)) (hS : ∀ h ∈ S, h ∈ anC Ω) :
    IsDomain S := by
  have : Nontrivial S := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    exact hΩ.one_ne_zero (congrArg Subtype.val h).symm
  have : NoZeroDivisors S := by
    refine ⟨fun {a b} hab => ?_⟩
    by_cases ha : (a : Ω → ℂ) = 0
    · left; exact Subtype.ext ha
    · right; apply Subtype.ext
      exact hΩ.eq_zero_of_mul (hS _ a.2) (hS _ b.2) ha (congrArg Subtype.val hab)
  exact NoZeroDivisors.to_isDomain _

theorem normClo_finiteType (hΩ : GoodDom Ω) {A₀ : Subalgebra k (Ω → ℂ)}
    (hA : ∀ h ∈ A₀, h ∈ anC Ω) [Algebra.FiniteType k A₀] :
    Algebra.FiniteType k (normClo A₀ hΩ hA) := by
  classical
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI := sub_isDomain hΩ A₀ hA
  set B := normClo A₀ hΩ hA
  haveI : IsIntegrallyClosed B := normClo_isIntegrallyClosed hΩ hA
  obtain ⟨s, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg k A₀
  let R := MvPolynomial (Fin s) k
  letI : Algebra R A₀ := g.toRingHom.toAlgebra
  haveI : Module.Finite R A₀ := gfin
  let incl : A₀ →ₐ[k] B := Subalgebra.inclusion (le_normClo hΩ hA)
  letI : Algebra A₀ B := incl.toRingHom.toAlgebra
  letI : Algebra R B := (incl.toRingHom.comp g.toRingHom).toAlgebra
  haveI : IsScalarTower R A₀ B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq (fun r => by
    show algebraMap k B r = incl (g (algebraMap k R r))
    rw [g.commutes, incl.commutes])
  let ev : B →ₐ[A₀] (Ω → ℂ) :=
    { B.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral R B := by
    refine ⟨fun b => ?_⟩
    have h1 : IsIntegral A₀ (ev b) := b.2.2.1
    have h2 : IsIntegral A₀ b := (isIntegral_algHom_iff ev Subtype.val_injective).1 h1
    exact isIntegral_trans b h2
  have hfin : Module.Finite R B := LiftFinite.finite_of_frac (R := R) (A₀ := A₀) (B := B) ginj
    (Subalgebra.inclusion_injective _) (fun b => by
      obtain ⟨g', hg', hg'0, hg'b⟩ := b.2.2.2
      refine ⟨⟨g', hg'⟩, fun h => hg'0 (congrArg Subtype.val h), ⟨g' * b, hg'b⟩, ?_⟩
      exact Subtype.ext rfl)
  exact Algebra.FiniteType.trans (S := R) inferInstance (Module.Finite.finiteType (R := R) B)

end SemialgMoments.Families.LiftFun
