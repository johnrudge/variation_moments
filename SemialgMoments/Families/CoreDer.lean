module

public import SemialgMoments.Families.CoreFlat

/-!
# Derivations vanish through a splitting idempotent

**`CoreDer.der_zero`**: in the situation of `CoreFlat` (`Ψ e = 1`, `(b ⊗ 1) e = (1 ⊗ ψ b) e`),
every `R`-derivation `D : B → M` into a `T`-module (with `B` acting through `ψ`) vanishes.
Hence `B → T` is unramified.
-/

@[expose] public section

open TensorProduct

namespace CoreDer

variable {R B T : Type*} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]

theorem der_zero (ψ : B →ₐ[R] T) (e : B ⊗[R] T) (h1 : CoreFlat.Ψ ψ e = 1)
    (h2 : ∀ b : B, (b ⊗ₜ[R] (1 : T)) * e = ((1 : B) ⊗ₜ[R] ψ b) * e)
    {M : Type*} [AddCommGroup M] [Module T M] [Module R M] [IsScalarTower R T M]
    (D : B →ₗ[R] M) (hD : ∀ x y, D (x * y) = ψ x • D y + ψ y • D x) (b : B) : D b = 0 := by
  let Φ : B ⊗[R] T →ₗ[R] M := TensorProduct.lift
    (LinearMap.mk₂ R (fun (x : B) (t : T) => t • D x)
      (fun x y t => by rw [map_add, smul_add])
      (fun r x t => by rw [map_smul, smul_comm])
      (fun x s t => by rw [add_smul])
      (fun r x t => by rw [smul_assoc]))
  have hΦ : ∀ x t, Φ (x ⊗ₜ t) = t • D x := fun x t => by simp [Φ]
  have hA : ∀ ξ : B ⊗[R] T, Φ ((b ⊗ₜ[R] (1 : T)) * ξ) = ψ b • Φ ξ + CoreFlat.Ψ ψ ξ • D b := by
    intro ξ
    induction ξ using TensorProduct.induction_on with
    | zero => simp
    | tmul x t =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hΦ, hΦ, CoreFlat.Ψ_tmul, hD, smul_add,
        smul_smul, smul_smul, smul_smul, mul_comm t, mul_comm t]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add, smul_add, add_smul]; abel
  have hB : ∀ ξ : B ⊗[R] T, Φ (((1 : B) ⊗ₜ[R] ψ b) * ξ) = ψ b • Φ ξ := by
    intro ξ
    induction ξ using TensorProduct.induction_on with
    | zero => simp
    | tmul x t => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hΦ, hΦ, smul_smul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  have := hA e
  rw [h2, hB, h1, one_smul] at this
  simpa using this.symm

end CoreDer

end
