module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The zero set of a non-zero polynomial is Lebesgue-null

Mathlib has the one-variable fact — a non-zero polynomial has finitely many roots — but not its
multivariate consequence, that `{x | p(x) = 0}` is null in `ℝⁿ` for `p ≠ 0`.  This file proves it.

The argument is the classical induction on the number of variables.  Writing `p` as a polynomial
in the last variable with coefficients in `ℝ[X₀, …, X_{n-1}]` (`MvPolynomial.finSuccEquiv`), the
slice of the zero set above a point `s` is the root set of a one-variable polynomial.  That
polynomial is non-zero as soon as `s` misses the zero set of the leading coefficient, which is
null by induction; so almost every slice is finite, and Tonelli finishes.

This is the missing ingredient for Proposition 4 on polytope pairs: see `posDef_polytope`.
-/

open MeasureTheory MvPolynomial Set

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The real zero set of a multivariate polynomial. -/
def zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | MvPolynomial.eval x p = 0}

theorem isClosed_zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : IsClosed (zeroSet p) :=
  isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

theorem measurableSet_zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MeasurableSet (zeroSet p) := (isClosed_zeroSet p).measurableSet

/-- Splitting off the first coordinate. -/
theorem piFinSuccAbove_symm_apply {n : ℕ} (z : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 :=
  (MeasurableEquiv.symm_apply_eq _).mpr rfl

/-- **The zero set of a non-zero polynomial is Lebesgue-null.** -/
theorem volume_zeroSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    volume (zeroSet p) = 0 := by
  induction n with
  | zero =>
      have hc : p.coeff 0 ≠ 0 := fun h =>
        hp (by rw [MvPolynomial.eq_C_of_isEmpty p, h, map_zero])
      have hempty : zeroSet p = ∅ := by
        ext x
        simp only [zeroSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at h
        exact hc h
      rw [hempty, measure_empty]
  | succ n ih =>
      set q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p with hqdef
      have hq : q ≠ 0 := by
        intro h
        refine hp ?_
        have := congrArg (MvPolynomial.finSuccEquiv ℝ n).symm h
        simpa [hqdef] using this
      set c : MvPolynomial (Fin n) ℝ := q.leadingCoeff with hcdef
      have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hedef
      set S : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' zeroSet p with hSdef
      have hSm : MeasurableSet S := e.symm.measurable (measurableSet_zeroSet p)
      have hpre : e ⁻¹' S = zeroSet p := by
        ext x
        simp [hSdef, MeasurableEquiv.symm_apply_apply]
      -- transport the measure through the splitting
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
      have hvol : volume (zeroSet p) = (Measure.prod volume volume) S := by
        rw [← hpre, volume_pi, hmp.measure_preimage hSm.nullMeasurableSet, volume_pi]
      -- almost every slice is the root set of a non-zero one-variable polynomial
      have hslice : ∀ᵐ s : (Fin n → ℝ),
          volume ((fun y : ℝ => (y, s)) ⁻¹' S) = 0 := by
        have hnull : ∀ᵐ s : (Fin n → ℝ), s ∉ zeroSet c := by
          rw [ae_iff]
          simpa using ih hc
        filter_upwards [hnull] with s hs
        have hmap : Polynomial.map (MvPolynomial.eval s) q ≠ 0 := by
          intro h
          refine hs ?_
          have h2 : (Polynomial.map (MvPolynomial.eval s) q).coeff q.natDegree = 0 := by
            rw [h, Polynomial.coeff_zero]
          rw [Polynomial.coeff_map] at h2
          show MvPolynomial.eval s c = 0
          rw [hcdef, Polynomial.leadingCoeff]
          exact h2
        have hset : ((fun y : ℝ => (y, s)) ⁻¹' S)
            = {y : ℝ | (Polynomial.map (MvPolynomial.eval s) q).IsRoot y} := by
          ext y
          show ((e.symm) (y, s)) ∈ zeroSet p ↔ _
          rw [hedef, piFinSuccAbove_symm_apply]
          show MvPolynomial.eval (Fin.cons y s) p = 0 ↔ _
          rw [MvPolynomial.eval_eq_eval_mv_eval' s y p]
          rfl
        rw [hset]
        exact (Polynomial.finite_setOfPred_isRoot hmap).measure_zero _
      rw [hvol, Measure.prod_apply_symm hSm,
        lintegral_congr_ae (show (fun s : (Fin n → ℝ) => volume ((fun y : ℝ => (y, s)) ⁻¹' S))
          =ᵐ[volume] fun _ => 0 from hslice)]
      simp

/-- **Sanity check**: the diagonal of `ℝ²` is null.  Unlike the base case this zero set is
infinite, so it exercises the inductive step: almost every vertical slice of the diagonal is a
single point. -/
theorem volume_diagonal : volume {x : Fin 2 → ℝ | x 0 = x 1} = 0 := by
  have hp : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    refine sub_ne_zero.mpr fun hq => ?_
    exact absurd (MvPolynomial.X_injective hq) (by decide)
  have hset : {x : Fin 2 → ℝ | x 0 = x 1}
      = zeroSet (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
    ext x
    simp [zeroSet, sub_eq_zero]
  rw [hset]
  exact volume_zeroSet hp

/-! ## Composing with a non-constant polynomial

For the application we need the zero set of `p ∘ f`, where `p` is one variable and `f` is a
non-constant polynomial in `n`.  The composite is non-zero because a non-constant `f` takes
infinitely many values — its range is an interval, by connectedness — while `p` has finitely
many roots. -/

/-- `eval x (aeval f p) = p (f x)`. -/
theorem eval_aeval {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (p : Polynomial ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (Polynomial.aeval f p)
      = Polynomial.eval (MvPolynomial.eval x f) p := by
  have h := Polynomial.aeval_algHom_apply
    (MvPolynomial.aeval x : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ) f p
  simpa [MvPolynomial.aeval_eq_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    using h.symm

/-- **A non-constant real polynomial takes infinitely many values.** -/
theorem infinite_range_eval {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ c, f ≠ MvPolynomial.C c) :
    (Set.range fun x : Fin n → ℝ => MvPolynomial.eval x f).Infinite := by
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y : Fin n → ℝ,
      MvPolynomial.eval x f ≠ MvPolynomial.eval y f := by
    by_contra hcon
    push Not at hcon
    refine hf (MvPolynomial.eval (0 : Fin n → ℝ) f) (MvPolynomial.funext fun x => ?_)
    rw [hcon x 0, MvPolynomial.eval_C]
  have hcont : Continuous fun x : Fin n → ℝ => MvPolynomial.eval x f :=
    MvPolynomial.continuous_eval f
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact Set.Infinite.mono (intermediate_value_univ x₀ y₀ hcont) (Set.Icc_infinite hlt)
  · exact Set.Infinite.mono (intermediate_value_univ y₀ x₀ hcont) (Set.Icc_infinite hlt)

/-- **`p ∘ f` is a non-zero polynomial** when `p ≠ 0` and `f` is not constant. -/
theorem aeval_ne_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : ∀ c, f ≠ MvPolynomial.C c)
    {p : Polynomial ℝ} (hp : p ≠ 0) : Polynomial.aeval f p ≠ 0 := by
  intro h
  refine (infinite_range_eval hf) ?_
  refine Set.Finite.subset (Polynomial.finite_setOfPred_isRoot hp) ?_
  rintro y ⟨x, rfl⟩
  have := congrArg (MvPolynomial.eval x) h
  rw [map_zero, eval_aeval] at this
  exact this

/-- **`p ∘ f` vanishes only on a null set.** -/
theorem volume_zeroSet_comp {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : ∀ c, f ≠ MvPolynomial.C c) {p : Polynomial ℝ} (hp : p ≠ 0) :
    volume {x : Fin n → ℝ | Polynomial.eval (MvPolynomial.eval x f) p = 0} = 0 := by
  have hset : {x : Fin n → ℝ | Polynomial.eval (MvPolynomial.eval x f) p = 0}
      = zeroSet (Polynomial.aeval f p) := by
    ext x
    rw [Set.mem_ofPred_eq]
    show _ ↔ MvPolynomial.eval x (Polynomial.aeval f p) = 0
    rw [eval_aeval]
  rw [hset]
  exact volume_zeroSet (aeval_ne_zero hf hp)

end SemialgMoments
