module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Int.Basic

/-!
# Finitely generated torsion free abelian groups are lattices

`exists_lattice`: a finitely generated torsion free subgroup `B` of a commutative group is the
image of an injective homomorphism `ℤⁿ → G`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Shifts

variable {G : Type*} [CommGroup G]

theorem exists_lattice (B : Subgroup G) [Group.FG B]
    (htf : ∀ x ∈ B, ∀ n : ℕ, n ≠ 0 → x ^ n = 1 → x = 1) :
    ∃ (n : ℕ) (φ : (Fin n → ℤ) → G), (∀ v w, φ (v + w) = φ v * φ w) ∧ Function.Injective φ ∧
      ∀ x ∈ B, ∃ v, φ v = x := by
  haveI : IsAddTorsionFree (Additive B) := ⟨fun n hn a b hab => by
    have h1 : (Additive.toMul a / Additive.toMul b) ^ n = 1 := by
      rw [div_pow, div_eq_one]
      exact congrArg Additive.toMul hab
    have h2 := htf _ (Additive.toMul a / Additive.toMul b).2 n hn
      (by rw [← Subgroup.coe_pow, h1]; rfl)
    have h3 : Additive.toMul a / Additive.toMul b = 1 := Subtype.ext h2
    rw [div_eq_one] at h3
    exact h3⟩
  haveI : Module.Finite ℤ (Additive B) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 inferInstance)
  have : Module.IsTorsionFree ℤ (Additive B) := inferInstance
  have : Module.Free ℤ (Additive B) := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis ℤ (Additive B)
  set e := b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ
    (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (Additive B))).symm)
  refine ⟨_, fun v => ((Additive.toMul (e.symm v) : B) : G), fun v w => ?_, ?_, fun x hx => ?_⟩
  · show ((Additive.toMul (e.symm (v + w)) : B) : G) = _
    rw [map_add, toMul_add, Subgroup.coe_mul]
  · intro v w h
    exact e.symm.injective (Additive.toMul.injective (Subtype.ext h))
  · refine ⟨e (Additive.ofMul ⟨x, hx⟩), ?_⟩
    simp

end SemialgMoments.Shifts

end
