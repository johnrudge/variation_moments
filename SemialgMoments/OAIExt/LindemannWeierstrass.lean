module

public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Exponential.ME.Estimates

/-!
# Lindemann–Weierstrass

Mathlib has only the analytic half of the Lindemann–Weierstrass argument.  The upstream
OAI library proves the theorem itself, but the files carrying the assembly were pruned
from the copy vendored in `cube_moments`; `OAIExt` restores them.

This file performs the four assembly steps, transcribed verbatim from the unpruned
upstream `Proofs/PolynomialApproximation.lean`, ending with

  `Exponential.ME.LindemannWeierstrass.assembled`

whose statement is `LinearIndependent qbar (fun x : qbar => Complex.exp x)` — the
exponentials of the algebraic numbers are linearly independent over `ℚ̄`, which is
Lindemann–Weierstrass in its standard linear form.
-/

public section

theorem OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled)

namespace SemialgMoments.OAIExt

open OAI.NumberTheory.Transcendence

/-- **Lindemann–Weierstrass.**  The exponentials `exp α`, for `α` algebraic, are linearly
independent over `ℚ̄`. -/
theorem lindemannWeierstrass :
    LinearIndependent qbar (fun x : qbar => Complex.exp (x : ℂ)) :=
  Exponential.ME.LindemannWeierstrass.assembled

end SemialgMoments.OAIExt
