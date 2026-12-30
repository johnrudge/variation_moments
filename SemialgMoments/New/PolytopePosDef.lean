module

public import SemialgMoments.New.ZeroSetNull
public import SemialgMoments.New.JacobiExist
public import SemialgMoments.Polytope

/-!
# Proposition 4 for a polytope pair

`prop4_1_posDef` discharges the orthogonality hypotheses of Proposition 4(1) from positive
definiteness of the moment functional.  This file supplies that positive definiteness for the
case the notes care about: the moments of a *polytope pair*,

  `M_m = ∫_A f(x)^m h(x) dx`,

with `A` a finite union of polytopes, `f` non-constant and `h` a non-negative weight.

The one missing ingredient was that `q(f(x))` vanishes only on a null set, which needs
`volume_zeroSet` from `New/ZeroSetNull.lean`.  Given that, the integrand of `L(p·p)` is
`p(f(x))² h(x)`: non-negative on `A`, and strictly positive off a null set, so the integral over
a set of positive measure is strictly positive.
-/

open MeasureTheory MvPolynomial Set SemialgMoments.Jacobi
open scoped ENNReal

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ} {A : Set (Fin n → ℝ)} {f h : MvPolynomial (Fin n) ℝ}

/-- A polytope union has positive volume: it is non-empty, so one of its pieces has non-empty
interior. -/
theorem IsPolytopeUnion.volume_pos (hA : IsPolytopeUnion A) : 0 < volume A := by
  obtain ⟨⟨a, ha⟩, k, V, hV, hAeq⟩ := hA
  rw [hAeq] at ha ⊢
  obtain ⟨i, -⟩ := mem_iUnion.1 ha
  exact lt_of_lt_of_le
    (Measure.measure_pos_of_nonempty_interior _ (hV i))
    (measure_mono (subset_iUnion (fun j => convexHull ℝ (V j : Set (Fin n → ℝ))) i))

/-- The integrand of the moment functional: `q(f(x)) · h(x)`. -/
def wgt (f h : MvPolynomial (Fin n) ℝ) (q : Polynomial ℝ) (x : Fin n → ℝ) : ℝ :=
  Polynomial.eval (MvPolynomial.eval x f) q * MvPolynomial.eval x h

theorem continuous_wgt (f h : MvPolynomial (Fin n) ℝ) (q : Polynomial ℝ) :
    Continuous (wgt f h q) :=
  ((q.continuous_aeval).comp (MvPolynomial.continuous_eval f)).mul
    (MvPolynomial.continuous_eval h)

theorem integrableOn_wgt (hA : IsCompact A) (f h : MvPolynomial (Fin n) ℝ) (q : Polynomial ℝ) :
    IntegrableOn (wgt f h q) A volume :=
  (continuous_wgt f h q).continuousOn.integrableOn_compact hA

/-- The moment functional of a polytope pair is integration against `h` over `A`. -/
theorem momLR_eq_integral (hA : IsCompact A) {M : ℕ → ℝ}
    (hM : ∀ m, M m = ∫ x in A, MvPolynomial.eval x f ^ m * MvPolynomial.eval x h)
    (q : Polynomial ℝ) : momLR M q = ∫ x in A, wgt f h q x := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [map_add, hp, hr,
        ← integral_add (integrableOn_wgt hA f h p) (integrableOn_wgt hA f h r)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [wgt, add_mul]
  | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, momLR_C_mul_X_pow, hM m,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [wgt, mul_assoc]

/-- **Proposition 4's hypothesis, for a polytope pair.**  The moment functional of
`M_m = ∫_A f^m h` is positive definite when `A` is a finite union of polytopes, `f` is not
constant and `h` is non-negative on `A` and not identically zero. -/
theorem posDef_polytope (hA : IsPolytopeUnion A)
    (hf : ∀ c, f ≠ MvPolynomial.C c) (hh : h ≠ 0)
    (hh0 : ∀ x ∈ A, 0 ≤ MvPolynomial.eval x h) {M : ℕ → ℝ}
    (hM : ∀ m, M m = ∫ x in A, MvPolynomial.eval x f ^ m * MvPolynomial.eval x h) :
    PosDef (momLR M) := by
  intro p hp
  have hAc : IsCompact A := hA.isCompact
  have hAm : MeasurableSet A := hAc.measurableSet
  rw [momLR_eq_integral hAc hM]
  -- the integrand factors as a square times the weight
  have hfac : ∀ x, wgt f h (p * p) x
      = (Polynomial.eval (MvPolynomial.eval x f) p) ^ 2 * MvPolynomial.eval x h := by
    intro x
    rw [wgt, Polynomial.eval_mul, sq]
  -- non-negative on `A`
  have hnn : 0 ≤ᵐ[volume.restrict A] wgt f h (p * p) := by
    filter_upwards [ae_restrict_mem hAm] with x hx
    rw [Pi.zero_apply, hfac x]
    exact mul_nonneg (sq_nonneg _) (hh0 x hx)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (integrableOn_wgt hAc f h (p * p))]
  -- it vanishes only on a null set
  set Z : Set (Fin n → ℝ) :=
    {x | Polynomial.eval (MvPolynomial.eval x f) p = 0} ∪ zeroSet h with hZdef
  have hZ : volume Z = 0 :=
    measure_union_null (volume_zeroSet_comp hf hp) (volume_zeroSet hh)
  have hZm : MeasurableSet Z :=
    ((isClosed_eq ((p.continuous_aeval).comp (MvPolynomial.continuous_eval f))
      continuous_const).union (isClosed_zeroSet h)).measurableSet
  have hsub : A \ Z ⊆ Function.support (wgt f h (p * p)) := by
    rintro x ⟨-, hxZ⟩
    rw [hZdef, mem_union, not_or] at hxZ
    obtain ⟨h1, h2⟩ := hxZ
    show wgt f h (p * p) x ≠ 0
    rw [hfac x]
    exact mul_ne_zero (pow_ne_zero 2 h1) h2
  calc (0 : ℝ≥0∞) < volume A := hA.volume_pos
    _ = volume (A \ Z) := (measure_sdiff_null hZ).symm
    _ = (volume.restrict A) (A \ Z) := by
        rw [Measure.restrict_apply (hAm.diff hZm), Set.inter_eq_left.2 Set.sdiff_subset]
    _ ≤ (volume.restrict A) (Function.support (wgt f h (p * p))) := measure_mono hsub

/-! ## Proposition 4(1) for a polytope pair, with no extra hypothesis

`prop4_1_posDef` is stated over `ℂ`.  A real polytope pair complexifies, so the positive
definiteness just proved discharges its last hypothesis outright. -/

/-- `evR` of a complexified real polynomial. -/
theorem evR_map (fr : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    evR (fr.map (algebraMap ℝ ℂ)) x = ((MvPolynomial.eval x fr : ℝ) : ℂ) := by
  rw [evR, MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) x fr).symm

/-- A non-constant real polynomial stays non-constant over `ℂ`. -/
theorem map_ne_C (hf : ∀ c, f ≠ MvPolynomial.C c) :
    ∀ c : ℂ, f.map (algebraMap ℝ ℂ) ≠ MvPolynomial.C c := by
  intro c hc
  refine hf (MvPolynomial.eval (0 : Fin n → ℝ) f) (MvPolynomial.funext fun x => ?_)
  have hx : ((MvPolynomial.eval x f : ℝ) : ℂ) = c := by
    rw [← evR_map, hc, evR, MvPolynomial.eval_C]
  have h0 : ((MvPolynomial.eval (0 : Fin n → ℝ) f : ℝ) : ℂ) = c := by
    rw [← evR_map, hc, evR, MvPolynomial.eval_C]
  rw [MvPolynomial.eval_C]
  exact Complex.ofReal_injective (hx.trans h0.symm)

/-- **Proposition 4(1) for a polytope pair.**  The Jacobi coefficients of
`M_m = ∫_A f^m h` are not eventually periodic — with no hypothesis beyond the pair itself:
`A` a finite union of polytopes, `f` non-constant, `h` a non-negative weight which is not
identically zero. -/
theorem prop4_1_polytope (hA : IsPolytopeUnion A)
    (hf : ∀ c, f ≠ MvPolynomial.C c) (hh : h ≠ 0)
    (hh0 : ∀ x ∈ A, 0 ≤ MvPolynomial.eval x h) {M : ℕ → ℝ}
    (hM : ∀ m, M m = ∫ x in A, MvPolynomial.eval x f ^ m * MvPolynomial.eval x h) :
    ¬ ∃ p k₀, 0 < p ∧ ∀ k ≥ k₀,
      opA (momLR M) (k + p) = opA (momLR M) k ∧ opB (momLR M) (k + p) = opB (momLR M) k := by
  have hpd := posDef_polytope hA hf hh hh0 hM
  have hpos : 0 < ∫ x in A, MvPolynomial.eval x h := by
    have h1 := hpd 1 one_ne_zero
    rw [momLR_eq_integral hA.isCompact hM] at h1
    refine lt_of_lt_of_le h1 (le_of_eq ?_)
    exact integral_congr_ae (.of_forall fun x => by simp [wgt])
  refine prop4_1_posDef hA (f.map (algebraMap ℝ ℂ)) (h.map (algebraMap ℝ ℂ))
    (map_ne_C hf) ?_ ?_ hpd
  · have hint : (∫ x in A, evR (h.map (algebraMap ℝ ℂ)) x)
        = ((∫ x in A, MvPolynomial.eval x h : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x => evR_map h x)
    rw [hint]
    exact_mod_cast hpos.ne'
  · intro m
    rw [hM m, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show ((MvPolynomial.eval x f ^ m * MvPolynomial.eval x h : ℝ) : ℂ)
        = evR (f.map (algebraMap ℝ ℂ)) x ^ m * evR (h.map (algebraMap ℝ ℂ)) x
    rw [evR_map, evR_map]
    push_cast
    ring

end SemialgMoments
