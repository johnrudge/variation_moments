module

public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.Tri
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Cartesian
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAIVendor.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Numerical bounds, cancellation and continuity for Tate motives
-/

@[expose] public section
noncomputable section

open CategoryTheory Pretriangulated Triangulated Limits MonoidalCategory AlgebraicGeometry NumberField

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open DAgm

variable (k : Type) [Field k]


namespace KStage

def standard (a : ℕ) :
    (Q k).obj (Tpow k a) ≅ (Qpos k a)⟦2*(a : ℤ)⟧ :=
  (Q k).mapIso (TpowIso k a)


def tStandard : (Q k).obj (T k) ≅ (Qpos k 1)⟦(2:ℤ)⟧ :=
  (Q k).mapIso (TpowOneIso k).symm ≪≫ standard k 1

open BraidedCategory

def twistIso :
    tensorLeft ((Q k).obj (T k)) ≅ twistFunctor k ⋙ shiftFunctor _ (2:ℤ) :=
  tensorLeftIsoTensorRight _ ≪≫
    (curriedTensor _).flip.mapIso (tStandard k) ≪≫
    NatIso.ofComponents (fun X => DAgm.tensorShiftRight X (Qpos k 1) 2)
      (fun f => by simpa using! DAgm.tensorShiftRight_naturality 2 f (𝟙 _))


section

variable [CharZero k]



end

section




variable [NumberField k] [IsTotallyComplex k]



end

/-! ## Base change -/

variable {k} {l : Type} [Field l]




/-! ## Spreading from finite stages -/

open InfinitePlace

lemma complex_of_sq (a : k) (h : a^2 = -1) : IsTotallyComplex k where
  isComplex v := not_isReal_iff_isComplex.mp fun hv => by
    have t := congrArg (v.embedding_of_isReal hv) h
    rw [map_pow, map_neg, map_one] at t
    exact (not_le_of_gt (by norm_num : (-1:ℝ)<0)) (t ▸ sq_nonneg _)

variable [CharZero k]

structure Little (k : Type) [Field k] [CharZero k] where
  K : IntermediateField ℚ k
  [num : NumberField K]
  [imag : IsTotallyComplex K]

attribute [instance] Little.num Little.imag

abbrev emb (j : Little k) : j.K →+* k := j.K.val.toRingHom



lemma cover [Algebra.IsAlgebraic ℚ k] (r : ∃ a : k, a^2 = -1) (x : k) :
    ∃ j : Little k, x ∈ Set.range (emb j) := by
  obtain ⟨a, h⟩ := r
  let K := IntermediateField.adjoin ℚ ({x, a} : Set k)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField K := {}
  have : IsTotallyComplex K := complex_of_sq
    (⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ : K) (Subtype.ext h)
  exact ⟨⟨K⟩, ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩

lemma directed (i j : Little k) : ∃ t : Little k, i.K ≤ t.K ∧ j.K ≤ t.K := by
  let K := i.K ⊔ j.K
  have : NumberField K := {}
  let : Algebra i.K K := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have := isTotallyComplex_of_algebra i.K K
  exact ⟨⟨K⟩, le_sup_left, le_sup_right⟩

lemma directed_emb : Directed (· ⊆ ·) (fun i : Little k => Set.range (emb i)) := by
  have m {i j : Little k} (h : i.K ≤ j.K) : Set.range (emb i) ⊆ Set.range (emb j) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨IntermediateField.inclusion h x, rfl⟩
  intro i j
  obtain ⟨t, a, b⟩ := directed i j
  exact ⟨t, m a, m b⟩


end KStage
end OAI.NumberTheory.Transcendence.MixedTate.MT
