module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Flatness descends along a faithfully flat extension

If `T` is flat over `R` and faithfully flat over an `R`-algebra `S`, then `S` is flat over `R`.
-/

@[expose] public section

open TensorProduct

namespace FlatDesc

theorem flat {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Module.Flat R T] [Module.FaithfullyFlat S T] :
    Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  let g : S ⊗[R] N →ₗ[S] S ⊗[R] P := f.baseChange S
  change Function.Injective g
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective S T g]
  have : g.lTensor T = (AlgebraTensorModule.cancelBaseChange R S S T P).symm.toLinearMap ∘ₗ
      (f.baseChange T).restrictScalars S ∘ₗ
        (AlgebraTensorModule.cancelBaseChange R S S T N).toLinearMap := by
    ext t n
    simp [g, AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul]
  rw [this]
  simpa [LinearMap.baseChange_eq_ltensor] using
    Module.Flat.lTensor_preserves_injective_linearMap (M := T) f hf

end FlatDesc

end
