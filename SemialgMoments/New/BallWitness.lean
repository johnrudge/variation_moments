module

public import SemialgMoments.New.Witness
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Balls and a conjecture of Zhao (quadrature manuscript, Theorem `thm:mz`)

Let `k ≥ 2`, `B ⊂ ℝ^k` the open unit ball, `u = x₁ + i x₂`, `v = x₁ - i x₂`,
`ρ = x₃² + ⋯ + x_k²` and `f = (u - 1)((u - 1)v + ρ - 1)`.  Then `∫_B f^m dV = 0` and
`∫_B u f^m dV ≠ 0` for every `m ≥ 1` (`balls`, `balls_euclidean`).  For `k = 2` this is the disc
witness `f = (z - 1)(|z|² - z̄ - 1)` (`disc_moment_eq_zero`, `disc_moment_u`,
`zhao_counterexample_disc`).

## Proof

Rather than the divergence theorem on the sphere used in the manuscript, we slice: by Fubini
(`integral_unitBall_eq`) the ball is fibred over `w = (x₃, …, x_k)` with `‖w‖ < 1` by discs of
radius `r = √(1 - ρ)`, on which `f = (z - 1)((z - 1) z̄ - r²)`.  On a disc, the manuscript's
identity `f^m = ∂_v ((u - 1)^(m-1) η^(m+1) / (m+1))`, `η = (u - 1)v - r²`, is used in the
following coefficient form of Green's formula (`integral_ball_pderiv`): for every polynomial
`G(z, w)`,
`∫_{|z|<r} (∂_w G)(z, z̄) dA = π · [T⁻¹] G(T, r² T⁻¹)`,
which follows from the orthogonality of `z^a z̄^b` on the disc.  On the circle `η = -r²/z`, so
the residues are `0` and `(-r²)^(m+1)/(m+1)` (`slice_moment`, `slice_moment_u`).  Integrating over
`w`, `∫_B u f^m = (-1)^(m+1) π/(m+1) · ∫_{‖w‖<1} (1 - ‖w‖²)^(m+1) dw ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace BallWitness

open MeasureTheory Metric Complex LaurentPolynomial

def evzw (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval ![z, (starRingEnd ℂ) z] P

theorem continuous_evzw (P : MvPolynomial (Fin 2) ℂ) : Continuous (evzw P) := by
  have h : Continuous fun z : ℂ => (![z, (starRingEnd ℂ) z] : Fin 2 → ℂ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (MvPolynomial.continuous_eval P).comp h

theorem integral_ball_pow_conj {r : ℝ} (hr : 0 < r) (a b : ℕ) :
    ∫ z in ball (0:ℂ) r, z ^ a * (starRingEnd ℂ z) ^ b
      = if a = b then ((Real.pi * r ^ (2 * a + 2) / (a + 1) : ℝ) : ℂ) else 0 := by
  rw [← integral_indicator measurableSet_ball]
  have key := Measure.integral_comp_smul (volume : Measure ℂ)
    ((ball (0:ℂ) r).indicator fun z => z ^ a * (starRingEnd ℂ z) ^ b) r
  have hpt : ∀ ζ : ℂ,
      (ball (0:ℂ) r).indicator (fun z => z ^ a * (starRingEnd ℂ z) ^ b) (r • ζ)
      = ((r:ℂ) ^ (a + b)) * (ζ ^ a * (starRingEnd ℂ ζ) ^ b * disc ζ) := by
    intro ζ
    simp only [disc, Set.indicator, mem_ball_zero_iff, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    by_cases h : ‖ζ‖ < 1
    · have : r * ‖ζ‖ < r := mul_lt_of_lt_one_right hr h
      simp only [this, h, ite_true, map_mul, Complex.conj_ofReal, mul_pow, pow_add]
      ring
    · have : ¬ r * ‖ζ‖ < r := fun h' => h (by
        by_contra h''; push Not at h''; nlinarith)
      simp [h, this]
  simp_rw [hpt] at key
  rw [integral_const_mul, integral_disc_pow_conj_eq, Complex.finrank_real_complex] at key
  have hr2 : |((r ^ 2)⁻¹ : ℝ)| = (r ^ 2)⁻¹ := abs_of_pos (by positivity)
  rw [hr2, Complex.real_smul] at key
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : (∫ x, (ball (0:ℂ) r).indicator (fun z => z ^ a * (starRingEnd ℂ z) ^ b) x)
      = (r:ℂ) ^ 2 * ((r:ℂ) ^ (a + b) * if a = b then ((Real.pi / (a + 1) : ℝ) : ℂ) else 0) := by
    rw [key]; push_cast; field_simp
  rw [this]
  split_ifs with hab
  · subst hab; push_cast; ring
  · simp


theorem evzw_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) (z : ℂ) :
    evzw (MvPolynomial.monomial d c) z = c * (z ^ d 0 * (starRingEnd ℂ z) ^ d 1) := by
  simp [evzw, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem evzw_add (P Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    evzw (P + Q) z = evzw P z + evzw Q z := by simp [evzw]

theorem integrableOn_ball_evzw (P : MvPolynomial (Fin 2) ℂ) (r : ℝ) :
    IntegrableOn (evzw P) (ball (0:ℂ) r) :=
  ((continuous_evzw P).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
    ball_subset_closedBall

/-- Restriction to the circle `w = s / z`, as a Laurent polynomial in `z`. -/
def phi (s : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] LaurentPolynomial ℂ :=
  MvPolynomial.aeval ![T 1, C s * T (-1)]

theorem phi_monomial (s : ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    phi s (MvPolynomial.monomial d c) = C (c * s ^ d 1) * T ((d 0 : ℤ) - d 1) := by
  simp only [phi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, T_pow, map_mul,
    map_pow, ← C_eq_algebraMap]
  rw [T_sub]
  simp only [mul_neg, mul_one]
  ring

theorem phi_monomial_coeff (s : ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    (phi s (MvPolynomial.monomial d c)).coeff (-1)
      = if (d 0 : ℤ) - d 1 = -1 then c * s ^ d 1 else 0 := by
  rw [phi_monomial, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **Green's formula on a disc, in coefficients.** -/
theorem integral_ball_pderiv {r : ℝ} (hr : 0 < r) (G : MvPolynomial (Fin 2) ℂ) :
    ∫ z in ball (0:ℂ) r, evzw (MvPolynomial.pderiv 1 G) z
      = (Real.pi : ℂ) * (phi ((r : ℂ) ^ 2) G).coeff (-1) := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.pderiv_monomial, phi_monomial_coeff]
    simp_rw [evzw_monomial]
    rw [integral_const_mul, integral_ball_pow_conj hr]
    have h0 : (d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = d 0 := by simp
    have h1 : (d - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = d 1 - 1 := by simp
    rw [h0, h1]
    rcases Nat.eq_zero_or_pos (d 1) with hd | hd
    · simp [hd]
    · obtain ⟨e, he⟩ : ∃ e, d 1 = e + 1 := ⟨d 1 - 1, by omega⟩
      rw [he, Nat.add_sub_cancel]
      by_cases hde : d 0 = e
      · rw [ite_eq_left hde, ite_eq_left (by rw [hde]; push_cast; ring), hde]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right hde, ite_eq_right (by omega)]
        simp
  | add p q hp hq =>
    rw [map_add, map_add]
    simp only [evzw_add]
    rw [integral_add (integrableOn_ball_evzw _ r) (integrableOn_ball_evzw _ r), hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]


open MvPolynomial in
/-- `η = (u - 1) v - s`, with `v` standing for `w`. -/
def etaP (s : ℂ) : MvPolynomial (Fin 2) ℂ := (X 0 - 1) * X 1 - MvPolynomial.C s

open MvPolynomial in
/-- The slice polynomial `f_s = (u - 1) ((u - 1) v - s)`. -/
def fP (s : ℂ) : MvPolynomial (Fin 2) ℂ := (X 0 - 1) * etaP s

open MvPolynomial in
/-- The primitive `(u-1)^n η^(n+2) / (n+2)` of `f_s^(n+1)` in `v`. -/
def GP (s : ℂ) (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((n + 2 : ℂ)⁻¹) * (X 0 - 1) ^ n * etaP s ^ (n + 2)

open MvPolynomial in
theorem pderiv_GP (s : ℂ) (n : ℕ) : pderiv 1 (GP s n) = fP s ^ (n + 1) := by
  have hA : pderiv 1 (X 0 - 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp [pderiv_X]
  have hη : pderiv 1 (etaP s) = X 0 - 1 := by
    simp [etaP, pderiv_X, Derivation.leibniz, hA]
  have hc : pderiv 1 (MvPolynomial.C ((n + 2 : ℂ)⁻¹) : MvPolynomial (Fin 2) ℂ) = 0 :=
    pderiv_C
  have hn : (MvPolynomial.C ((n + 2 : ℂ)⁻¹) : MvPolynomial (Fin 2) ℂ) * ((n + 2 : ℕ) : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℂ)), ← map_mul]
    rw [show ((n + 2 : ℂ)⁻¹ * ((n + 2 : ℕ) : ℂ)) = 1 by
      have : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      push_cast; exact inv_mul_cancel₀ this]
    simp
  simp only [GP, fP, Derivation.leibniz, Derivation.leibniz_pow, hA, hη, hc,
    smul_eq_mul, nsmul_eq_mul]
  rw [mul_pow, show n + 2 - 1 = n + 1 by omega]
  linear_combination ((X 0 - 1) ^ n * etaP s ^ (n + 1) * (X 0 - 1)) * hn

open MvPolynomial in
theorem pderiv_X0_GP (s : ℂ) (n : ℕ) :
    pderiv 1 (X 0 * GP s n) = X 0 * fP s ^ (n + 1) := by
  rw [Derivation.leibniz, pderiv_GP]
  simp [pderiv_X]

theorem toLaurent_coeff_nat (q : Polynomial ℂ) (k : ℕ) :
    (Polynomial.toLaurent q).coeff (k : ℤ) = q.coeff k := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ k

theorem phi_T_mul : (T 1 : LaurentPolynomial ℂ) * T (-1) = 1 := by
  rw [← T_add]; simp

theorem phi_C (s c : ℂ) : phi s (MvPolynomial.C c) = C c := by
  rw [phi, MvPolynomial.aeval_C]; exact (LaurentPolynomial.C_eq_algebraMap c).symm

theorem phi_GP (s : ℂ) (n : ℕ) (q : Polynomial ℂ) :
    phi s (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) q * GP s n)
      = Polynomial.toLaurent (q * (Polynomial.X - 1) ^ n) *
          AddMonoidAlgebra.single (-((n : ℤ) + 2)) ((n + 2 : ℂ)⁻¹ * (-s) ^ (n + 2)) := by
  have h0 : phi s (MvPolynomial.X 0) = T 1 := by simp [phi]
  have h1 : phi s (MvPolynomial.X 1) = C s * T (-1) := by simp [phi]
  have hq : phi s (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) q) = Polynomial.toLaurent q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, h0,
        MvPolynomial.algebraMap_eq, phi_C, T_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  have hη : phi s (etaP s) = -(C s * T (-1)) := by
    simp only [etaP, map_sub, map_mul, h0, h1, map_one]
    rw [phi_C]
    linear_combination (C s) * phi_T_mul
  rw [single_eq_C_mul_T]
  simp only [GP, map_mul, map_pow, map_sub, h0, map_one, hη, hq, Polynomial.toLaurent_X]
  rw [phi_C]
  rw [neg_pow, mul_pow, T_pow]
  simp only [map_neg]
  push_cast
  ring_nf


theorem phi_GP_coeff (s : ℂ) (n : ℕ) (q : Polynomial ℂ) :
    (phi s (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) q * GP s n)).coeff (-1)
      = (q * (Polynomial.X - 1) ^ n).coeff (n + 1) * ((n + 2 : ℂ)⁻¹ * (-s) ^ (n + 2)) := by
  rw [phi_GP, AddMonoidAlgebra.coeff_mul_single_apply,
    show (-1 : ℤ) + - -((n : ℤ) + 2) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, toLaurent_coeff_nat]

theorem natDegree_X_sub_one_pow (n : ℕ) : ((Polynomial.X - 1 : Polynomial ℂ) ^ n).natDegree = n := by
  have h : (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X - Polynomial.C 1 := by simp
  rw [h, (Polynomial.monic_X_sub_C (1:ℂ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

theorem monic_X_sub_one_pow (n : ℕ) : ((Polynomial.X - 1 : Polynomial ℂ) ^ n).Monic := by
  simpa using (Polynomial.monic_X_sub_C (1 : ℂ)).pow n

theorem evzw_fP (s z : ℂ) :
    evzw (fP s) z = (z - 1) * ((z - 1) * (starRingEnd ℂ) z - s) := by
  simp [evzw, fP, etaP]

/-- **Disc slice, vanishing moments.** On the disc of radius `r`, all positive moments of
`f_s = (z - 1)((z - 1) z̄ - r²)` vanish. -/
theorem slice_moment {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ z in ball (0:ℂ) r, evzw (fP ((r : ℂ) ^ 2)) z ^ (n + 1) = 0 := by
  have h : ∀ z, evzw (fP ((r : ℂ) ^ 2)) z ^ (n + 1)
      = evzw (MvPolynomial.pderiv 1
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (1 : Polynomial ℂ) * GP ((r : ℂ) ^ 2) n)) z := by
    intro z; rw [map_one, one_mul, pderiv_GP]; simp [evzw]
  simp_rw [h]
  rw [integral_ball_pderiv hr, phi_GP_coeff, one_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_one_pow]; omega)]
  simp

/-- **Disc slice, the `u`-moment.** -/
theorem slice_moment_u {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ z in ball (0:ℂ) r, z * evzw (fP ((r : ℂ) ^ 2)) z ^ (n + 1)
      = (Real.pi : ℂ) * ((n + 2 : ℂ)⁻¹ * (-((r : ℂ) ^ 2)) ^ (n + 2)) := by
  have h : ∀ z, z * evzw (fP ((r : ℂ) ^ 2)) z ^ (n + 1)
      = evzw (MvPolynomial.pderiv 1 (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
          (Polynomial.X : Polynomial ℂ) * GP ((r : ℂ) ^ 2) n)) z := by
    intro z; rw [Polynomial.aeval_X, pderiv_X0_GP]; simp [evzw]
  simp_rw [h]
  rw [integral_ball_pderiv hr, phi_GP_coeff, Polynomial.coeff_X_mul]
  have h1 := (monic_X_sub_one_pow n).coeff_natDegree
  rw [natDegree_X_sub_one_pow] at h1
  rw [h1, one_mul]


/-! ### Splitting `ℝ^(n+2) = ℂ × ℝ^n` -/

/-- `ℝ^(n+2) ≃ ℂ × ℝ^n`, `x ↦ (x₀ + i x₁, (x₂, …))`. -/
def splitEquiv (n : ℕ) : (Fin (n + 2) → ℝ) ≃ᵐ ℂ × (Fin n → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0))).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr Complex.measurableEquivRealProd.symm (MeasurableEquiv.refl _)))

theorem splitEquiv_symm_apply (n : ℕ) (z : ℂ) (w : Fin n → ℝ) :
    (splitEquiv n).symm (z, w) = Fin.cons z.re (Fin.cons z.im w) := by
  rw [MeasurableEquiv.symm_apply_eq]
  simp [splitEquiv, MeasurableEquiv.piFinSuccAbove_apply, Complex.measurableEquivRealProd,
    MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc]
  rw [Complex.equivRealProdCLM_symm_apply]; apply Complex.ext <;> simp

theorem measurePreserving_splitEquiv (n : ℕ) :
    MeasurePreserving (splitEquiv n) volume volume := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => (volume : Measure ℝ)) 0
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod h2
  have h4 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure (Fin n → ℝ))).symm
  have h5 := Complex.volume_preserving_equiv_real_prod.symm.prod
    (MeasurePreserving.id (volume : Measure (Fin n → ℝ)))
  exact (h5.comp (h4.comp (h3.comp h1)))


/-! ### The ball in `ℝ^k` -/

/-- The open unit ball of `ℝ^k`: `x₁² + ⋯ + x_k² < 1`. -/
def unitBall (k : ℕ) : Set (Fin k → ℝ) := {x | ∑ i, x i ^ 2 < 1}

/-- `u = x₁ + i x₂`. -/
def uB {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) : ℂ :=
  (x ⟨0, by omega⟩ : ℂ) + (x ⟨1, by omega⟩ : ℂ) * Complex.I

/-- `v = x₁ - i x₂`. -/
def vB {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) : ℂ :=
  (x ⟨0, by omega⟩ : ℂ) - (x ⟨1, by omega⟩ : ℂ) * Complex.I

/-- `ρ = x₃² + ⋯ + x_k²`. -/
def rhoB {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => 2 ≤ (i : ℕ)), x i ^ 2

/-- The manuscript's polynomial `f = (u - 1)((u - 1)v + ρ - 1)`. -/
def fB {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) : ℂ :=
  (uB hk x - 1) * ((uB hk x - 1) * vB hk x + (rhoB x : ℂ) - 1)

theorem isOpen_unitBall (k : ℕ) : IsOpen (unitBall k) :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

theorem unitBall_subset (k : ℕ) : unitBall k ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : x i ^ 2 < 1 := lt_of_le_of_lt h1 hx
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x i), sq_abs (x i)]

theorem integrable_unitBall_indicator {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : (Fin k → ℝ) → E} (hF : Continuous F) :
    Integrable ((unitBall k).indicator F) := by
  rw [integrable_indicator_iff (isOpen_unitBall k).measurableSet]
  exact (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    (unitBall_subset k)

/-- Sum of squares of the last `n` coordinates. -/
def tailSq (n : ℕ) (w : Fin n → ℝ) : ℝ := ∑ j, w j ^ 2

theorem tailSq_nonneg (n : ℕ) (w : Fin n → ℝ) : 0 ≤ tailSq n w :=
  Finset.sum_nonneg fun j _ => sq_nonneg (w j)

section cons
variable {n : ℕ} (z : ℂ) (w : Fin n → ℝ)

theorem uB_cons : uB (Nat.le_add_left 2 n) (Fin.cons z.re (Fin.cons z.im w)) = z := by
  have h0 : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = Fin.succ 0 := rfl
  simp only [uB, h0, h1, Fin.cons_zero, Fin.cons_succ]
  exact Complex.re_add_im z

theorem vB_cons :
    vB (Nat.le_add_left 2 n) (Fin.cons z.re (Fin.cons z.im w)) = (starRingEnd ℂ) z := by
  have h0 : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = Fin.succ 0 := rfl
  simp only [vB, h0, h1, Fin.cons_zero, Fin.cons_succ]
  apply Complex.ext <;> simp

theorem rhoB_cons : rhoB (Fin.cons z.re (Fin.cons z.im w) : Fin (n + 2) → ℝ) = tailSq n w := by
  rw [rhoB, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tailSq, Fin.val_succ]

theorem sumsq_cons :
    ∑ i, (Fin.cons z.re (Fin.cons z.im w) : Fin (n + 2) → ℝ) i ^ 2 = ‖z‖ ^ 2 + tailSq n w := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [tailSq]
  ring

theorem mem_unitBall_cons :
    (Fin.cons z.re (Fin.cons z.im w) : Fin (n + 2) → ℝ) ∈ unitBall (n + 2)
      ↔ z ∈ ball (0 : ℂ) (Real.sqrt (1 - tailSq n w)) := by
  rw [unitBall, Set.mem_ofPred_eq, sumsq_cons, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg z)]
  constructor <;> intro h <;> linarith

end cons

/-- **Fubini over the disc slices.** -/
theorem integral_unitBall_eq {n : ℕ} {F : (Fin (n + 2) → ℝ) → ℂ} (hF : Continuous F) :
    ∫ x in unitBall (n + 2), F x
      = ∫ w : Fin n → ℝ, ∫ z in ball (0 : ℂ) (Real.sqrt (1 - tailSq n w)),
          F (Fin.cons z.re (Fin.cons z.im w)) := by
  have hmp := (measurePreserving_splitEquiv n).symm (splitEquiv n)
  rw [← integral_indicator (isOpen_unitBall _).measurableSet, ← hmp.integral_comp']
  have hint : Integrable (fun p : ℂ × (Fin n → ℝ) =>
      (unitBall (n + 2)).indicator F ((splitEquiv n).symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (integrable_unitBall_indicator hF)
  rw [show (volume : Measure (ℂ × (Fin n → ℝ))) = volume.prod volume from rfl,
    integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Set.indicator]
  rw [splitEquiv_symm_apply]
  by_cases h : z ∈ ball (0 : ℂ) (Real.sqrt (1 - tailSq n w))
  · rw [ite_eq_left ((mem_unitBall_cons z w).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((mem_unitBall_cons z w).1 h')), ite_eq_right h]

theorem fB_cons {n : ℕ} (z : ℂ) (w : Fin n → ℝ) (hw : tailSq n w < 1) :
    fB (Nat.le_add_left 2 n) (Fin.cons z.re (Fin.cons z.im w))
      = evzw (fP (((Real.sqrt (1 - tailSq n w) : ℝ) : ℂ) ^ 2)) z := by
  have hs : (((Real.sqrt (1 - tailSq n w) : ℝ) : ℂ) ^ 2) = ((1 - tailSq n w : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  rw [fB, uB_cons, vB_cons, rhoB_cons, evzw_fP, hs]
  push_cast; ring

theorem continuous_uB {k : ℕ} (hk : 2 ≤ k) : Continuous (uB hk) := by
  unfold uB; fun_prop

theorem continuous_fB {k : ℕ} (hk : 2 ≤ k) : Continuous (fB hk) := by
  unfold fB uB vB rhoB; fun_prop

theorem ball_moment_aux {n : ℕ} (N : ℕ) :
    ∫ x in unitBall (n + 2), fB (Nat.le_add_left 2 n) x ^ (N + 1) = 0 := by
  rw [integral_unitBall_eq (F := fun x => fB (Nat.le_add_left 2 n) x ^ (N + 1))
    ((continuous_fB _).pow _)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : tailSq n w < 1
  · have hr : 0 < Real.sqrt (1 - tailSq n w) := Real.sqrt_pos.2 (by linarith)
    simp only [fB_cons _ _ hw]
    exact slice_moment hr N
  · have : ball (0 : ℂ) (Real.sqrt (1 - tailSq n w)) = ∅ := by
      rw [Real.sqrt_eq_zero'.2 (by linarith), ball_zero]
    simp [this]


theorem ball_moment_u_aux {n : ℕ} (N : ℕ) :
    ∫ x in unitBall (n + 2), uB (Nat.le_add_left 2 n) x * fB (Nat.le_add_left 2 n) x ^ (N + 1)
      = (Real.pi : ℂ) * ((N + 2 : ℂ)⁻¹ * (-1) ^ (N + 2)) *
          ((∫ w, (unitBall n).indicator (fun w => (1 - tailSq n w) ^ (N + 2)) w : ℝ) : ℂ) := by
  rw [integral_unitBall_eq
    (F := fun x => uB (Nat.le_add_left 2 n) x * fB (Nat.le_add_left 2 n) x ^ (N + 1))
    ((continuous_uB _).mul ((continuous_fB _).pow _)), ← integral_complex_ofReal,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  by_cases hw : tailSq n w < 1
  · have hr : 0 < Real.sqrt (1 - tailSq n w) := Real.sqrt_pos.2 (by linarith)
    simp only [fB_cons _ _ hw, uB_cons]
    rw [slice_moment_u hr N, Set.indicator_of_mem (show w ∈ unitBall n from hw),
      ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), neg_pow]
    push_cast; ring
  · have : ball (0 : ℂ) (Real.sqrt (1 - tailSq n w)) = ∅ := by
      rw [Real.sqrt_eq_zero'.2 (by linarith), ball_zero]
    rw [this, Set.indicator_of_notMem (show w ∉ unitBall n from hw)]
    simp

theorem integral_unitBall_pos (n N : ℕ) :
    0 < ∫ w, (unitBall n).indicator (fun w => (1 - tailSq n w) ^ (N + 2)) w := by
  have hcont : Continuous fun w : Fin n → ℝ => (1 - tailSq n w) ^ (N + 2) := by
    unfold tailSq; fun_prop
  have hnn : 0 ≤ (unitBall n).indicator (fun w => (1 - tailSq n w) ^ (N + 2)) := by
    intro w
    by_cases hw : w ∈ unitBall n
    · rw [Set.indicator_of_mem hw]
      have : tailSq n w < 1 := hw
      exact pow_nonneg (by linarith) _
    · simp [Set.indicator_of_notMem hw]
  rw [integral_pos_iff_support_of_nonneg hnn (integrable_unitBall_indicator hcont)]
  have hsub : unitBall n ⊆ Function.support
      ((unitBall n).indicator fun w => (1 - tailSq n w) ^ (N + 2)) := by
    intro w hw
    rw [Function.mem_support, Set.indicator_of_mem hw]
    have : tailSq n w < 1 := hw
    exact (pow_pos (by linarith) _).ne'
  have h0 : (0 : Fin n → ℝ) ∈ unitBall n := by simp [unitBall]
  exact lt_of_lt_of_le ((isOpen_unitBall n).measure_pos volume ⟨0, h0⟩) (measure_mono hsub)

/-! ### Main theorems -/

/-- **Theorem (Balls), vanishing moments.** For `k ≥ 2` and the unit ball `B ⊂ ℝ^k`,
`∫_B f^m dV = 0` for every `m ≥ 1`, where `f = (u - 1)((u - 1)v + ρ - 1)`. -/
theorem ball_moment_eq_zero (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in unitBall k, fB hk x ^ m = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  exact ball_moment_aux N

/-- **Theorem (Balls), the `u`-moments.** `∫_B u f^m dV ≠ 0` for every `m ≥ 1`. -/
theorem ball_moment_u_ne_zero (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in unitBall k, uB hk x * fB hk x ^ m ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  rw [ball_moment_u_aux N]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN : (N + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
  have hI : ((∫ w, (unitBall n).indicator (fun w => (1 - tailSq n w) ^ (N + 2)) w : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (integral_unitBall_pos n N).ne'
  exact mul_ne_zero (mul_ne_zero hpi (mul_ne_zero (inv_ne_zero hN)
    (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))) hI

/-- **Theorem (Balls)**, as stated in the manuscript: both assertions together. -/
theorem balls (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in unitBall k, fB hk x ^ m = 0 ∧ ∫ x in unitBall k, uB hk x * fB hk x ^ m ≠ 0 :=
  ⟨ball_moment_eq_zero k hk m hm, ball_moment_u_ne_zero k hk m hm⟩

/-! ### The same statement on `EuclideanSpace ℝ (Fin k)` -/

theorem integral_euclidean_ball {k : ℕ} (G : (Fin k → ℝ) → ℂ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin k)) 1, G x.ofLp = ∫ y in unitBall k, G y := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  rw [← integral_indicator measurableSet_ball, ← integral_indicator (isOpen_unitBall k).measurableSet,
    ← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change _ = (unitBall k).indicator G x.ofLp
  have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 ↔ x.ofLp ∈ unitBall k := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
    simp [unitBall, Real.norm_eq_abs, sq_abs]
  by_cases h : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.1 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.2 h'))]

/-- **Theorem (Balls)** on `EuclideanSpace ℝ (Fin k)` with its metric unit ball. -/
theorem balls_euclidean (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin k)) 1, fB hk x.ofLp ^ m = 0 ∧
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin k)) 1, uB hk x.ofLp * fB hk x.ofLp ^ m ≠ 0 := by
  rw [integral_euclidean_ball (fun y => fB hk y ^ m),
    integral_euclidean_ball (fun y => uB hk y * fB hk y ^ m)]
  exact balls k hk m hm

/-! ### The disc, `k = 2` -/

/-- **The disc witness** `f = (z - 1)(|z|² - z̄ - 1)`: `∫_𝔻 f^m dA = 0` for `m ≥ 1`. -/
theorem disc_moment_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ∫ z in ball (0 : ℂ) 1,
      ((z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1)) ^ m = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  have h := slice_moment one_pos N
  simp only [evzw_fP, Complex.ofReal_one, one_pow] at h
  have e : ∀ z : ℂ, ((z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1)) ^ (N + 1)
      = ((z - 1) * ((z - 1) * (starRingEnd ℂ) z - 1)) ^ (N + 1) := fun z => by ring
  simp_rw [e]
  exact h

/-- `∫_𝔻 z f^m dA = (-1)^(m+1) π / (m+1)` for `m ≥ 1`; in particular it is nonzero. -/
theorem disc_moment_u (m : ℕ) (hm : 1 ≤ m) :
    ∫ z in ball (0 : ℂ) 1,
      z * ((z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1)) ^ m
      = (-1) ^ (m + 1) * (Real.pi : ℂ) / (m + 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  have h := slice_moment_u one_pos N
  simp only [evzw_fP, Complex.ofReal_one, one_pow] at h
  have e : ∀ z : ℂ, z * ((z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1)) ^ (N + 1)
      = z * ((z - 1) * ((z - 1) * (starRingEnd ℂ) z - 1)) ^ (N + 1) := fun z => by ring
  simp_rw [e]
  rw [h]
  push_cast
  field_simp
  ring

theorem disc_moment_u_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    ∫ z in ball (0 : ℂ) 1,
      z * ((z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1)) ^ m ≠ 0 := by
  rw [disc_moment_u m hm]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm' : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hpi) hm'


/-! ### The disc witness as a plane polynomial (`IsWitness`, Zhao's conjecture) -/

/-- `z̄ = x - i y` as a plane polynomial. -/
def ZbarPoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1

theorem evC_ZbarPoly (z : ℂ) : evC ZbarPoly z = (starRingEnd ℂ) z := by
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [evC, ZbarPoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    h1, ite_false]
  apply Complex.ext <;> simp

/-- The disc witness `f = (z - 1)(z z̄ - z̄ - 1)` as a polynomial in `x, y`. -/
def discWitnessPoly : MvPolynomial (Fin 2) ℂ :=
  (Zpoly - 1) * (Zpoly * ZbarPoly - ZbarPoly - 1)

theorem evC_discWitnessPoly (z : ℂ) :
    evC discWitnessPoly z = (z - 1) * (z * (starRingEnd ℂ) z - (starRingEnd ℂ) z - 1) := by
  have h : ∀ P Q : MvPolynomial (Fin 2) ℂ, evC (P * Q) z = evC P z * evC Q z := by
    intro P Q; simp [evC]
  have h' : ∀ P Q : MvPolynomial (Fin 2) ℂ, evC (P - Q) z = evC P z - evC Q z := by
    intro P Q; simp [evC]
  have h1 : evC (1 : MvPolynomial (Fin 2) ℂ) z = 1 := by simp [evC]
  rw [discWitnessPoly, h, h', h', h', h, evC_Zpoly, evC_ZbarPoly, h1]

/-- `f = (z - 1)(|z|² - z̄ - 1)` is a witness on the unit disc. -/
theorem disc_isWitness : IsWitness (ball (0 : ℂ) 1) discWitnessPoly := by
  refine ⟨totalDegree_pos_of_evC_ne (z := 0) (w := 1) ?_, fun m hm => ?_⟩
  · rw [evC_discWitnessPoly, evC_discWitnessPoly]; norm_num
  · simp_rw [evC_discWitnessPoly]; exact disc_moment_eq_zero m hm

/-- **Zhao's conjecture fails on the disc**: `f` is a witness, yet `∫_𝔻 z f^m dA ≠ 0` for
every `m ≥ 1`. -/
theorem zhao_counterexample_disc :
    IsWitness (ball (0 : ℂ) 1) discWitnessPoly ∧
      ∀ m : ℕ, 1 ≤ m → ∫ z in ball (0 : ℂ) 1, evC Zpoly z * evC discWitnessPoly z ^ m ≠ 0 := by
  refine ⟨disc_isWitness, fun m hm => ?_⟩
  simp_rw [evC_Zpoly, evC_discWitnessPoly]
  exact disc_moment_u_ne_zero m hm

end BallWitness
end SemialgMoments

end
end
