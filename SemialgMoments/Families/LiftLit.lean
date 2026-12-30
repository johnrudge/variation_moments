module

public import SemialgMoments.Families.FormSusp2
public import Mathlib.RingTheory.Etale.Locus

/-!
# Lemma lift: the literal statement (target)

variation.tex, Lemma `lift`: for `u, b` complex functions, analytic on a neighbourhood of `Q_p`
and semialgebraic on `Q_p`, there are a smooth connected affine variety `Y` of dimension `p` over
`ℚ̄`, an étale morphism `z : Y → 𝔸^p`, regular functions `U, B` on `Y`, all over `ℚ̄`, and a real
analytic map `σ : Q_p → Y(ℂ)` with `z ∘ σ = x`, `U ∘ σ = u`, `B ∘ σ = b`.

Encoding (`LiftData`): `Y = Spec A` with `A` a finitely generated `ℚ̄`-algebra which is a domain
(so `Y` is irreducible, hence connected), `z` given by an étale structure
`ℚ̄[x₁, …, x_p] → A` (so `Y` is smooth of dimension `p`), `σ x : A →ₐ[ℚ̄] ℂ` the complex point,
real analytic in `x` (every regular function composed with `σ` is analytic near `Q_p`).

This file only states the target `LiftLit`; see notes/lift_plan.md for the route.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN

namespace LiftLit

open OAI.NumberTheory.Transcendence.Geo

/-- The field `ℚ̄ ⊂ ℂ`. -/
abbrev Qb : Type := ↥Problem26.KZ.Qbar

/-- **The data of Lemma lift** for `u, b` on `Q_p`. -/
structure LiftData (p : ℕ) (u b : (Fin p → ℝ) → ℂ) where
  /-- The coordinate ring of `Y`. -/
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [algQ : Algebra Qb A]
  [algP : Algebra (MvPolynomial (Fin p) Qb) A]
  [tower : IsScalarTower Qb (MvPolynomial (Fin p) Qb) A]
  /-- `Y` is an affine variety over `ℚ̄`. -/
  finiteType : Algebra.FiniteType Qb A
  /-- `z : Y → 𝔸^p` is étale. -/
  etale : Algebra.Etale (MvPolynomial (Fin p) Qb) A
  /-- The regular functions `U`, `B`. -/
  U : A
  B : A
  /-- The map `σ : Q_p → Y(ℂ)`. -/
  σ : (Fin p → ℝ) → (A →ₐ[Qb] ℂ)
  z_σ : ∀ x ∈ cube p, ∀ i, σ x (algebraMap (MvPolynomial (Fin p) Qb) A (MvPolynomial.X i)) = x i
  U_σ : ∀ x ∈ cube p, σ x U = u x
  B_σ : ∀ x ∈ cube p, σ x B = b x
  /-- `σ` is real analytic (on a neighbourhood of `Q_p`). -/
  analytic : ∃ Ω : Set (Fin p → ℝ), IsOpen Ω ∧ cube p ⊆ Ω ∧
    ∀ a : A, AnalyticOnNhd ℝ (fun x => σ x a) Ω

open Classical in
/-- **Lemma lift, literal statement.** -/
def Statement : Prop :=
  ∀ (p : ℕ) (u b : (Fin p → ℝ) → ℂ),
    (∃ Ω : Set (Fin p → ℝ), IsOpen Ω ∧ cube p ⊆ Ω ∧ AnalyticOnNhd ℝ u Ω ∧ AnalyticOnNhd ℝ b Ω) →
    SA ∅ (fun x => if x ∈ cube p then u x else 0) →
    SA ∅ (fun x => if x ∈ cube p then b x else 0) →
    Nonempty (LiftData p u b)

end LiftLit

end SemialgMoments.ArithVar.VarN
