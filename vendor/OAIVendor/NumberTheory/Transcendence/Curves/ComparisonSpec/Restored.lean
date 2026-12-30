module

public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic
public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.Basic.Restored
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec

/-!
# Words of regular forms; first comparison

Defines `regularWord` for an ordered list of regular forms and a homotopy
class of paths between two complex points, first listed form integrated last.
Provides length-one, multilinearity, and functoriality APIs.

`Perfect` specifies first comparison (de Rham's theorem for affine curves):
over any subfield of the complex numbers, integration identifies complexified
differentials modulo exact with all additive characters on the fundamental group,
assuming analytically connected.
-/

@[expose] public section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

/-- Iterated integral of regular forms. -/
def regularWord (γ : πpath x y) (w : List Ω[A⁄k]) : ℂ :=
  iteratedIntegral γ (w.map (oneForm ι))


namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]

@[simp]
lemma nil (γ : πpath x y) : regularWord γ [] = 1 :=
  iteratedIntegral_nil γ







section

variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}

end

section

variable {B : Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z : Sol ι B}


end


end regularWord

section LoopChar

variable {X : Type*} [TopologicalSpace X]



namespace LoopChar
variable {x : X}










variable {Y : Type*} [TopologicalSpace Y]



end LoopChar
end LoopChar

namespace HdR
variable [IsAnalyticCurve (Sol ι A)]





end HdR








end OAI.NumberTheory.Transcendence.Curves
