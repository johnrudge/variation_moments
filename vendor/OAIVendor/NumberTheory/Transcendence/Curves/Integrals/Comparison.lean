module

public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.Holonomy
public import OAIVendor.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAIVendor.NumberTheory.Transcendence.Curves.PeriodSpec

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

/-- Forms giving a de Rham basis. -/
structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)

@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]

theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩

theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩

theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)

theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)


end IsFormBasis

namespace PathBasis

theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩

theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance


end PathBasis
end

section

variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}

/-- The holonomy path series (needs analytic curve). -/
def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _

@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C)
    (γ : πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ := rfl

namespace PathBasis

variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)

/-- Comparison from Betti to de Rham in coordinates.
An abbreviation of `lift`; use its API. -/
abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y

variable (ω : α → OneForm C)

@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _


end PathBasis
end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

/-- Regular holonomy. -/
abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ

theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]

theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]

namespace PathBasis

/-- The first period matrix. -/
def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])

section

variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]

theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn

theorem firstPeriod_change_point (ω : α → Ω[A⁄k]) (x y : Sol ι A) :
    b.firstPeriod ω x = b.firstPeriod ω y := by
  simp_rw [← firstMatrix_eq _ _ 1 le_rfl]
  exact b.firstMatrix_change_point ..

end

section

variable [SmoothCurve k A] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}



end

variable [Finite α] [DecidableEq α]

open Classical in
/-- Path comparison in word coordinates: the GL taking every Betti path to its
regular holonomy. Use for de Rham bases on smooth curves; guarded to return 1
if no such GL exists. -/
def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1

theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim

variable [SmoothCurve k A] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}


attribute [local instance] analyticCurve

variable [CurveTopo]







end PathBasis

namespace PathBasis

attribute [local instance] analyticCurve

section

variable [SmoothCurve k A] {B : Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo]
  (b : PathBasis (Sol ι A) α) (c : PathBasis (Sol ι B) β)


end

section

open Path.Homotopic.Quotient

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)

def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))

/-- Use a path basis through a homeomorphism. -/
def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp

variable {x y : C}

theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl

theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm

variable (R : Type*) [CommRing R]

theorem comapHomeo_betti (n : ℕ) (γ : πpath x y) :
    (b.comapHomeo e).betti R n γ = b.betti R n (γ.map e) := rfl


end


end PathBasis

end OAI.NumberTheory.Transcendence.Curves
