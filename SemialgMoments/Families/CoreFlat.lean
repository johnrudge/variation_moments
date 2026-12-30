module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Flatness from a splitting idempotent

**`CoreFlat.flat`**: let `ψ : B → T` be an `R`-algebra map with `T` flat over `R`. Suppose
`e ∈ B ⊗[R] T` satisfies `Ψ e = 1` and `(b ⊗ 1) e = (1 ⊗ ψ b) e` for all `b`, where `Ψ` is the
multiplication map. Then `T` is flat over `B` via `ψ` (it is a `B ⊗ T`-retract of `B ⊗ T`).
-/

@[expose] public section
noncomputable section

open TensorProduct

namespace CoreFlat

variable {R B T : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]

/-- The multiplication map `B ⊗ T → T`. -/
def Ψ (ψ : B →ₐ[R] T) : B ⊗[R] T →ₐ[R] T :=
  Algebra.TensorProduct.lift ψ (AlgHom.id R T) (fun _ _ => Commute.all _ _)

theorem Ψ_tmul (ψ : B →ₐ[R] T) (b : B) (t : T) : Ψ ψ (b ⊗ₜ t) = ψ b * t := by
  simp [Ψ]

theorem mul_e (ψ : B →ₐ[R] T) (e : B ⊗[R] T)
    (hP2 : ∀ b : B, (b ⊗ₜ[R] (1 : T)) * e = ((1 : B) ⊗ₜ[R] ψ b) * e) (ξ : B ⊗[R] T) :
    ξ * e = ((1 : B) ⊗ₜ[R] Ψ ψ ξ) * e := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul b t =>
    rw [Ψ_tmul, show b ⊗ₜ[R] t = ((1 : B) ⊗ₜ[R] t) * (b ⊗ₜ[R] (1 : T)) by simp, mul_assoc, hP2,
      ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm t]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.tmul_add, add_mul]

theorem flat [Module.Flat R T] (ψ : B →ₐ[R] T) (e : B ⊗[R] T) (hP1 : Ψ ψ e = 1)
    (hP2 : ∀ b : B, (b ⊗ₜ[R] (1 : T)) * e = ((1 : B) ⊗ₜ[R] ψ b) * e) :
    letI := ψ.toRingHom.toAlgebra
    Module.Flat B T := by
  let _ : Algebra B T := ψ.toRingHom.toAlgebra
  let _ : Algebra (B ⊗[R] T) T := (Ψ ψ).toRingHom.toAlgebra
  haveI : IsScalarTower B (B ⊗[R] T) T := IsScalarTower.of_algebraMap_eq (fun b => by
    change ψ b = Ψ ψ (b ⊗ₜ 1); rw [Ψ_tmul, mul_one])
  let i : T →ₗ[B ⊗[R] T] B ⊗[R] T :=
    { toFun := fun t => ((1 : B) ⊗ₜ[R] t) * e
      map_add' := fun x y => by rw [TensorProduct.tmul_add, add_mul]
      map_smul' := fun ξ t => by
        change ((1 : B) ⊗ₜ[R] (Ψ ψ ξ * t)) * e = ξ * (((1 : B) ⊗ₜ[R] t) * e)
        rw [mul_left_comm, mul_e ψ e hP2 ξ, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_comm t] }
  let s : B ⊗[R] T →ₗ[B ⊗[R] T] T := Algebra.linearMap (B ⊗[R] T) T
  have hsi : s.comp i = LinearMap.id := by
    ext t
    change Ψ ψ (((1 : B) ⊗ₜ[R] t) * e) = t
    rw [map_mul, Ψ_tmul, hP1, map_one, one_mul, mul_one]
  haveI : Module.Projective (B ⊗[R] T) T := Module.Projective.of_split i s hsi
  exact Module.Flat.trans B (B ⊗[R] T) T

end CoreFlat
