module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# GL equations

Set-theoretic and ideal-theoretic criteria, and base change,
for the ideal `GLRelations`. We allow arbitrary subsets of GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial Set

variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]

/-! ## Rational regular functions -/




/-! ## Zariski closure -/










/-! ## Polynomial scalar extension -/

section

variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]



end

section

variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]



variable (L)



end


section

variable (K)



end






end OAI.NumberTheory.Transcendence.Groups
