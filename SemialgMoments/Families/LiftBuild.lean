module

public import SemialgMoments.Families.LiftHyp

/-!
# Lemma lift: building `A₀` and `A₁` from `u, b`

**`exists_A1`**: from complex functions `u, b` analytic on `Ω` whose real and imaginary parts have
polynomial graphs, build `A₁ = normClo A₀`, `A₀ = k[x, Re u, Im u, Re b, Im b]`, with every
property required by `Hyp5a`, stable under conjugation and containing `u, b`.
-/

@[expose] public section
noncomputable section

open Set MvPolynomial

namespace SemialgMoments.Families.LiftFun

variable {k : Type*} [Field k] [Algebra k ℂ] {p : ℕ} {Ω : Set (Fin p → ℝ)}

/-- `φ` has a polynomial graph on `Ω` (nonzero integer polynomial). -/
def PolyGraph (Ω : Set (Fin p → ℝ)) (φ : (Fin p → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (p + 1)) ℝ, (∀ d, P.coeff d ∈ range (Int.cast : ℤ → ℝ)) ∧ P ≠ 0 ∧
    ∀ x ∈ Ω, eval (Fin.snoc x (φ x) : Fin (p + 1) → ℝ) P = 0

/-- The restriction of a real function to `Ω`, as a complex function. -/
def resR (Ω : Set (Fin p → ℝ)) (φ : (Fin p → ℝ) → ℝ) : Ω → ℂ := fun x => ((φ x : ℝ) : ℂ)

theorem resR_anC {φ : (Fin p → ℝ) → ℝ} (hφ : AnalyticOnNhd ℝ φ Ω) : resR Ω φ ∈ anC Ω :=
  ⟨fun x => ((φ x : ℝ) : ℂ), fun x hx => (Complex.ofRealCLM.analyticAt _).comp (hφ x hx),
    fun _ => rfl⟩

theorem coordF_anC (i : Fin p) : coordF Ω i ∈ anC Ω :=
  ⟨fun x => ((x i : ℝ) : ℂ), fun x _ =>
    (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).analyticAt _),
    fun _ => rfl⟩

theorem conjF_resR (φ : (Fin p → ℝ) → ℝ) : conjF (resR Ω φ) = resR Ω φ := by
  funext x; simp [resR]

theorem conjF_coordF (i : Fin p) : conjF (coordF Ω i) = coordF Ω i := by
  funext x; simp [coordF]

/-- **Construction of `A₁`.** -/
theorem exists_A1 (hΩ : GoodDom Ω) (hkI : Complex.I ∈ range (algebraMap k ℂ))
    (hkc : ∀ q : k, (starRingEnd ℂ) (algebraMap k ℂ q) ∈ range (algebraMap k ℂ))
    (φ : Fin 4 → (Fin p → ℝ) → ℝ) (hφ : ∀ j, AnalyticOnNhd ℝ (φ j) Ω)
    (hpg : ∀ j, PolyGraph Ω (φ j)) :
    ∃ (A : Subalgebra k (Ω → ℂ)) (hc : ∀ i, coordF Ω i ∈ A),
      (∀ h ∈ A, h ∈ anC Ω) ∧ Algebra.FiniteType k A ∧ IsIntegrallyClosed A ∧
      AlgOverCoords A ∧ (∀ h ∈ A, conjF h ∈ A) ∧
      ∀ j, resR Ω (φ j) ∈ A := by
  classical
  set gens : Set (Ω → ℂ) := range (coordF Ω) ∪ range (fun j => resR Ω (φ j)) with hgens
  set A₀ := Algebra.adjoin k gens
  have hgan : gens ⊆ (anC Ω).restrictScalars k := by
    rintro g (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact coordF_anC i
    · exact resR_anC (hφ j)
  have hA₀an : ∀ h ∈ A₀, h ∈ anC Ω := fun h hh => Algebra.adjoin_le hgan hh
  have hfin : gens.Finite := (finite_range _).union (finite_range _)
  haveI hA₀ft : Algebra.FiniteType k A₀ := by
    rw [← Subalgebra.fg_iff_finiteType]
    rw [show A₀ = Algebra.adjoin k (hfin.toFinset : Set (Ω → ℂ)) by simp [A₀]]
    exact Subalgebra.fg_adjoin_finset _
  have hconj₀ : ∀ h ∈ A₀, conjF h ∈ A₀ := by
    intro h hh
    induction hh using Algebra.adjoin_induction with
    | mem g hg =>
      apply Algebra.subset_adjoin
      rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [conjF_coordF]; exact Or.inl ⟨i, rfl⟩
      · rw [conjF_resR]; exact Or.inr ⟨j, rfl⟩
    | algebraMap q =>
      obtain ⟨q', hq'⟩ := hkc q
      have : conjF (algebraMap k (Ω → ℂ) q) = algebraMap k (Ω → ℂ) q' := by
        funext x; simp [hq']
      rw [this]; exact A₀.algebraMap_mem q'
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  set A := normClo A₀ hΩ hA₀an
  have hc₀ : ∀ i, coordF Ω i ∈ A₀ := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hc : ∀ i, coordF Ω i ∈ A := fun i => le_normClo hΩ hA₀an (hc₀ i)
  refine ⟨A, hc, fun h hh => hh.1, normClo_finiteType hΩ hA₀an,
    normClo_isIntegrallyClosed hΩ hA₀an, ?_, fun h hh => conjF_mem_normClo hΩ hA₀an hconj₀ hh,
    fun j => le_normClo hΩ hA₀an (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))⟩
  -- algebraicity
  unfold AlgOverCoords
  letI : Algebra (MvPolynomial (Fin p) k) (Ω → ℂ) := (coordHom k Ω).toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin p) k) (Ω → ℂ) :=
    IsScalarTower.of_algebraMap_eq (fun r => ((coordHom k Ω).commutes r).symm)
  have hgalg : gens ⊆ (Subalgebra.algebraicClosure (MvPolynomial (Fin p) k)
      (Ω → ℂ)).restrictScalars k := by
    rintro g (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · show IsAlgebraic _ (coordF Ω i)
      have : coordF Ω i = algebraMap (MvPolynomial (Fin p) k) (Ω → ℂ) (X i) := by
        show coordF Ω i = coordHom k Ω (X i); simp [coordHom]
      rw [this]; exact isAlgebraic_algebraMap _
    · obtain ⟨P, hPZ, hP0, hPφ⟩ := hpg j
      exact isAlgebraic_of_poly hPZ hP0 hPφ
  have hA₀alg : ∀ h ∈ A₀, IsAlgebraic (MvPolynomial (Fin p) k) h :=
    fun h hh => Algebra.adjoin_le hgalg hh
  letI : Algebra (MvPolynomial (Fin p) k) A₀ := (coordA A₀ hc₀).toRingHom.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin p) k) A₀ (Ω → ℂ) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := sub_isDomain hΩ A₀ hA₀an
  let valR : A₀ →ₐ[MvPolynomial (Fin p) k] (Ω → ℂ) :=
    { A₀.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin p) k) A₀ :=
    ⟨fun a => (isAlgebraic_algHom_iff valR Subtype.val_injective).1 (hA₀alg a a.2)⟩
  intro h hh
  exact IsIntegral.trans_isAlgebraic (R := MvPolynomial (Fin p) k) (S := A₀) hh.2.1

end SemialgMoments.Families.LiftFun
