module

public import SemialgMoments.Families.LiftAlgebraic
public import SemialgMoments.Families.LiftEtale
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Lemma lift: the local Artin–Mazur hypothesis and conjugation

* `EtaleAtEval k A hc x`: the `k[x]`-algebra `A ⊆ anC Ω` (`k[x] → A` via the coordinates) is
  étale at the evaluation point `x ∈ Ω`.
* `Hyp5a k`: **local Artin–Mazur.** A normal finitely generated `k`-algebra of analytic functions
  on a connected open `Ω ⊆ ℝ^p`, containing the coordinates and algebraic over `k[x]`, is étale over
  `k[x]` at every evaluation point. (The manuscript deduces it from Zariski's theorem that
  completion preserves normality. It is proved in Lean, by a different route, as
  `hyp5aP_all` in Families/LiftFinal.)
* `conj_mem_normClo`: `A₁` is stable under complex conjugation when `A₀` is.
-/

@[expose] public section
noncomputable section

open Set MvPolynomial

namespace SemialgMoments.Families.LiftFun

variable {k : Type*} [Field k] [Algebra k ℂ] {p : ℕ} {Ω : Set (Fin p → ℝ)}

theorem coordHom_mem {A : Subalgebra k (Ω → ℂ)} (hc : ∀ i, coordF Ω i ∈ A)
    (P : MvPolynomial (Fin p) k) : coordHom k Ω P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [show (C r : MvPolynomial (Fin p) k) = algebraMap k _ r from rfl, AlgHom.commutes]
           exact A.algebraMap_mem r
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul]; exact mul_mem hP (by simpa [coordHom] using hc i)

/-- `k[x] → A`. -/
def coordA (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A) :
    MvPolynomial (Fin p) k →ₐ[k] A :=
  (coordHom k Ω).codRestrict A (coordHom_mem hc)

/-- Evaluation at a point of `Ω`. -/
def evalA (A : Subalgebra k (Ω → ℂ)) (x : Ω) : A →ₐ[k] ℂ :=
  (Pi.evalAlgHom k (fun _ : Ω => ℂ) x).comp A.val

@[simp] theorem evalA_apply (A : Subalgebra k (Ω → ℂ)) (x : Ω) (a : A) :
    evalA A x a = (a : Ω → ℂ) x := rfl

/-- `A` is étale over `k[x]` at the evaluation point `x`. -/
def EtaleAtEval (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A) (x : Ω) : Prop :=
  letI := (coordA A hc).toRingHom.toAlgebra
  LiftEtale.ptC (evalA A x).toRingHom ∈ Algebra.etaleLocus (MvPolynomial (Fin p) k) A

/-- Algebraicity over `k[x]` inside `Ω → ℂ`. -/
def AlgOverCoords (A : Subalgebra k (Ω → ℂ)) : Prop :=
  letI := (coordHom k Ω).toAlgebra
  ∀ h ∈ A, IsAlgebraic (MvPolynomial (Fin p) k) h

variable (k) in
/-- **Local Artin–Mazur hypothesis** (step 5a of Lemma lift) in dimension `p`. -/
def Hyp5aP (p : ℕ) : Prop :=
  ∀ (Ω : Set (Fin p → ℝ)), GoodDom Ω → ∀ (A : Subalgebra k (Ω → ℂ))
    (hc : ∀ i, coordF Ω i ∈ A), (∀ h ∈ A, h ∈ anC Ω) → Algebra.FiniteType k A →
    IsIntegrallyClosed A → AlgOverCoords A → ∀ x : Ω, EtaleAtEval A hc x

variable (k) in
/-- **Local Artin–Mazur hypothesis**, all dimensions. -/
def Hyp5a : Prop := ∀ p, Hyp5aP k p

/-! ### Conjugation -/

/-- Pointwise complex conjugation. -/
def conjF : (Ω → ℂ) →+* (Ω → ℂ) :=
  RingHom.pi fun x => (starRingEnd ℂ).comp (Pi.evalRingHom (fun _ : Ω => ℂ) x)

@[simp] theorem conjF_apply (h : Ω → ℂ) (x : Ω) : conjF h x = (starRingEnd ℂ) (h x) := rfl

theorem conjF_anC {h : Ω → ℂ} (hh : h ∈ anC Ω) : conjF h ∈ anC Ω := by
  obtain ⟨F, hF, e⟩ := hh
  refine ⟨fun x => (starRingEnd ℂ) (F x), fun x hx => ?_, fun x => by simp [e]⟩
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hF x hx)

/-- Conjugation-stability of `A₁`. -/
theorem conjF_mem_normClo (hΩ : GoodDom Ω) {A₀ : Subalgebra k (Ω → ℂ)}
    (hA : ∀ h ∈ A₀, h ∈ anC Ω) (hconj : ∀ h ∈ A₀, conjF h ∈ A₀) {h : Ω → ℂ}
    (hh : h ∈ normClo A₀ hΩ hA) : conjF h ∈ normClo A₀ hΩ hA := by
  obtain ⟨han, hint, g, hg, hg0, hgh⟩ := hh
  refine ⟨conjF_anC han, ?_, conjF g, hconj g hg, ?_, ?_⟩
  · obtain ⟨P, hPm, hP⟩ := hint
    let ψ : A₀ →+* A₀ :=
      { toFun := fun a => ⟨conjF a, hconj _ a.2⟩
        map_one' := Subtype.ext (map_one conjF)
        map_mul' := fun a b => Subtype.ext (map_mul conjF _ _)
        map_zero' := Subtype.ext (map_zero conjF)
        map_add' := fun a b => Subtype.ext (map_add conjF _ _) }
    refine ⟨P.map ψ, hPm.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap A₀ (Ω → ℂ)).comp ψ = conjF.comp (algebraMap A₀ (Ω → ℂ)) := rfl
    rw [this, ← Polynomial.hom_eval₂, hP, map_zero]
  · intro h0
    apply hg0
    funext x
    have := congrFun h0 x
    simpa using this
  · rw [← map_mul]; exact hconj _ hgh

end SemialgMoments.Families.LiftFun
