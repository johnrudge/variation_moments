module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAIVendor.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.PathMatrix

/-!
# Path-spanning theorem (interface)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open NumberField Curves

/-- A punctured affine line with two ordinary endpoints. -/
structure Config (F : Type) where
  α : Type
  [finite : Finite α]
  [dec : DecidableEq α]
  p : α ↪ F
  tgt : F
  src : F
  tgt_ne (i) : tgt ≠ p i
  src_ne (i) : src ≠ p i
  ne : src ≠ tgt

attribute [instance] Config.finite Config.dec

variable {F J : Type} [Field F]

namespace Config

variable (c : Config F) (σ : F →+* ℂ)

def poles : c.α ↪ ℂ := c.p.trans ⟨_, σ.injective⟩

def source : poleDomain (c.poles σ) :=
  ⟨σ c.src, (mem_poleDomain ..).mpr fun i => σ.injective.ne (c.src_ne i)⟩

def target : poleDomain (c.poles σ) :=
  ⟨σ c.tgt, (mem_poleDomain ..).mpr fun i => σ.injective.ne (c.tgt_ne i)⟩

end Config

/-- Matrices for ordinary paths. -/
structure PathFrames (F : Type) [Field F] where
  mats (c : Config F) (L : ℕ) (σ : F →+* ℂ) : TMatrix (Word c.α L)
  isPathMatrix (c L σ) :
    IsPathMatrix (c.poles σ) (c.source σ) (c.target σ) L (mats c L σ)

namespace PathFrames
variable [NumberField F] (P : PathFrames F)



end PathFrames


end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
