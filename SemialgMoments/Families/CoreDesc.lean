module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Descent of ideal membership along a flat map

**`CoreDesc.desc`**: if `T` is flat over `B`, `𝔪 ≠ ⊤` is an ideal of `T` and `c ∈ B` maps into
`J T`, then `u c ∈ J` for some `u` whose image lies outside `𝔪`.
-/

@[expose] public section
noncomputable section

open TensorProduct

namespace CoreDesc

theorem desc {B T : Type*} [CommRing B] [CommRing T] [Algebra B T] [Module.Flat B T]
    (J : Ideal B) (c : B) (hc : algebraMap B T c ∈ J.map (algebraMap B T)) (𝔪 : Ideal T)
    (h𝔪 : 𝔪 ≠ ⊤) : ∃ u : B, algebraMap B T u ∉ 𝔪 ∧ u * c ∈ J := by
  let I : Ideal B := Submodule.comap (LinearMap.mulRight B c) J
  let f : (B ⧸ I) →ₗ[B] (B ⧸ J) := Submodule.mapQ I J (LinearMap.mulRight B c) le_rfl
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective I x
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have : Submodule.Quotient.mk (p := J) (u * c) = 0 := hx
    rwa [Submodule.Quotient.mk_eq_zero] at this
  have hg := Module.Flat.rTensor_preserves_injective_linearMap (M := T) f hf
  have h1 : ((1 : B ⧸ I) ⊗ₜ[B] (1 : T)) = 0 := by
    apply hg
    rw [map_zero, LinearMap.rTensor_tmul]
    apply (quotTensorEquivQuotSMul T J).injective
    rw [map_zero]
    have : f 1 = Ideal.Quotient.mk J c := by
      change Submodule.Quotient.mk ((LinearMap.mulRight B c) 1) = Submodule.Quotient.mk c
      simp
    rw [this, quotTensorEquivQuotSMul_mk_tmul, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map,
      Algebra.smul_def, mul_one]
    exact hc
  have h2 := congrArg (quotTensorEquivQuotSMul T I) h1
  rw [quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero,
    Ideal.smul_top_eq_map] at h2
  by_contra hne
  push Not at hne
  apply h𝔪
  rw [eq_top_iff, ← (Ideal.eq_top_iff_one _).2 h2]
  exact Ideal.map_le_iff_le_comap.2 (fun u hu => by
    by_contra hu'; exact hu' (Ideal.mem_comap.2 (by
      by_contra h; exact absurd (hne u h) (by simpa [I] using hu))))

end CoreDesc
