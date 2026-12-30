module

public import SemialgMoments.New.StadiumTable
public import SemialgMoments.New.StadiumBox
public import SemialgMoments.New.StadiumBridge
public import SemialgMoments.New.StadiumCap
public import SemialgMoments.New.StadiumSpec
public import SemialgMoments.Disc

/-!
# A stadium of area `π` without witnesses (quadrature paper, Theorem `thm:stadium`)

For rational `0 < r < 1` and `c = (1 - r²)/(4r)`, the stadium `S_r` (`stadium r`, the points at
distance `< r` from `[-cπ, cπ] × {0}`) has

* `volume_stadium`: area `π`;
* `stadium_moment_mem`: all moments `∫ x^i y^j dA` in `π ℚ[π²]`;
* `stadium_transcendental` / `stadium_not_algebraicAtInfty`: for nonconstant `f ∈ ℂ[x,y]` the
  moment series `Σ t^m ∫ f^m` is transcendental over `ℂ(t)` (equivalently the transform
  `H_{S_r,f}` is not algebraic at infinity);
* `delta_stadium`, `deltaAlg_stadium`, `deltaRat_stadium`: `δ = δ_alg = δ_rat = ∞`;
* `stadium_theorem`: the four statements of the paper together; `stadiumStatement`: the library's
  earlier encoding `StadiumStatement` (New/Transform.lean) holds.

Proof as in the manuscript.  With `X = x/π`, `∫_{S_r} x^i y^j = π^{i+1} P_{ij}(π⁻²)` with
`P_{ij} ∈ ℚ[u]` (`domTable_stadium`).  At `u = 0` the functional is the rectangle
`[-c,c] × [-r,r]` plus two segments `X = ±c` with weight `π⁻¹√(r² - y²)` (`tablePoly_eval_zero_eq`,
`momFun_mu0`); its series is transcendental because the rectangle part is (`alg_ii_polytope`, the
mass paper's Corollary 1.10) and the segment parts are algebraic (`capInt_isAlgebraic`)
(`mu0_transcendental`).  The specialisation lemma (`spec_transcendental`, the manuscript's
Lemma `lem:spec`) transports this to `u = π⁻²`, which is transcendental.
-/

open MeasureTheory Set MvPolynomial Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium
open SemialgMoments.Path

/-! ### The limiting functional `L₀`: the rectangle plus two segments with semicircle weight -/

/-- The half-widths `(c, r)` of the rectangle `[-c, c] × [-r, r]`, `c = (1 - r²)/(4r)`. -/
def boxW (r : ℚ) : Fin 2 → ℝ := ![(((1 - r ^ 2) / (4 * r) : ℚ) : ℝ), (r : ℝ)]

theorem boxW_pos {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (i : Fin 2) : 0 < boxW r i := by
  have h1 : (0 : ℚ) < (1 - r ^ 2) / (4 * r) := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  fin_cases i
  · show (0 : ℝ) < (((1 - r ^ 2) / (4 * r) : ℚ) : ℝ); exact_mod_cast h1
  · show (0 : ℝ) < (r : ℝ); exact_mod_cast hr

/-- Restriction of a plane polynomial to the vertical line `X = a`. -/
def capRest (a : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.C a, Polynomial.X]

/-- The moment table of `L₀`: `L₀(X^i y^j) = ∫_{[-c,c]×[-r,r]} X^i y^j + π⁻¹ Σ_± (±c)^i ∫ y^j √(r²-y²)`. -/
def mu0 (r : ℚ) (s : Fin 2 →₀ ℕ) : ℂ :=
  (∫ x in Icc (-boxW r) (boxW r), ∏ i, ((x i : ℂ)) ^ s i) +
    (Real.pi : ℂ)⁻¹ * ((((1 - r ^ 2) / (4 * r) : ℚ) : ℂ) ^ s 0 +
      (-(((1 - r ^ 2) / (4 * r) : ℚ) : ℂ)) ^ s 0) * capInt r (Polynomial.X ^ s 1)

theorem capInt_X_pow_eq (r : ℚ) (hr : 0 < r) (j : ℕ) :
    capInt r (Polynomial.X ^ j) = ((qI r j 1 : ℚ) : ℂ) * Real.pi := by
  have h := qI_spec hr j 1
  simp only [pow_one, Nat.one_mod] at h
  rw [capInt]
  have : ∀ y : ℝ, (Polynomial.X ^ j : Polynomial ℂ).eval (y : ℂ) * (Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) : ℂ)
      = ((y ^ j * Real.sqrt ((r : ℝ) ^ 2 - y ^ 2) : ℝ) : ℂ) := fun y => by push_cast; simp
  simp only [this, intervalIntegral.integral_ofReal, h]
  push_cast; ring

theorem tablePoly_eval_zero_eq {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (s : Fin 2 →₀ ℕ) :
    Polynomial.aeval (0 : ℂ) (tablePoly r s) = mu0 r s := by
  rw [tablePoly_eval_zero, mu0, integral_box_monomial _ (fun i => (boxW_pos hr hr1 i).le),
    Fin.prod_univ_two, capInt_X_pow_eq r hr]
  have e0 : boxW r 0 = (((1 - r ^ 2) / (4 * r) : ℚ) : ℝ) := rfl
  have e1 : boxW r 1 = (r : ℝ) := rfl
  rw [e0, e1, integral_pow_symm]
  have h0 := qI_spec hr (s 1) 0
  simp only [pow_zero, mul_one, Nat.zero_mod] at h0
  rw [h0, coefT, coefT, kappa]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hi : ((s 0 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s 0)
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  rw [neg_pow (((1 - (r : ℂ) ^ 2) / (4 * r))), pow_succ (-1 : ℂ)]
  field_simp
  ring


theorem capInt_zero (ρ : ℝ) : capInt ρ 0 = 0 := by simp [capInt]

theorem capInt_sum (ρ : ℝ) {ι : Type*} (t : Finset ι) (F : ι → Polynomial ℂ) :
    capInt ρ (∑ i ∈ t, F i) = ∑ i ∈ t, capInt ρ (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [capInt_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, capInt_add, ih]

theorem capRest_eq (a : ℂ) (h : MvPolynomial (Fin 2) ℂ) :
    capRest a h = ∑ s ∈ h.support,
      Polynomial.C (MvPolynomial.coeff s h * a ^ s 0) * Polynomial.X ^ s 1 := by
  rw [capRest, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]
  ring

theorem capInt_capRest (ρ : ℝ) (a : ℂ) (h : MvPolynomial (Fin 2) ℂ) :
    capInt ρ (capRest a h) = ∑ s ∈ h.support,
      MvPolynomial.coeff s h * a ^ s 0 * capInt ρ (Polynomial.X ^ s 1) := by
  rw [capRest_eq, capInt_sum]
  exact Finset.sum_congr rfl fun s _ => capInt_C_mul _ _ _

theorem integral_box_evR (r : ℚ) (h : MvPolynomial (Fin 2) ℂ) :
    ∫ x in Icc (-boxW r) (boxW r), evR h x
      = ∑ s ∈ h.support, MvPolynomial.coeff s h *
          ∫ x in Icc (-boxW r) (boxW r), ∏ i, ((x i : ℂ)) ^ s i := by
  simp only [evR, eval_eq']
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  · intro s _
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc

/-- The rectangle-plus-segments description of `L₀` on any polynomial. -/
theorem momFun_mu0 (r : ℚ) (h : MvPolynomial (Fin 2) ℂ) :
    momFun (mu0 r) h = (∫ x in Icc (-boxW r) (boxW r), evR h x) +
      (Real.pi : ℂ)⁻¹ * (capInt r (capRest (((1 - r ^ 2) / (4 * r) : ℚ) : ℂ) h) +
        capInt r (capRest (-(((1 - r ^ 2) / (4 * r) : ℚ) : ℂ)) h)) := by
  rw [integral_box_evR r, capInt_capRest, capInt_capRest, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib, momFun]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mu0]; ring

theorem momSeries_mu0 (r : ℚ) (g : MvPolynomial (Fin 2) ℂ) :
    momSeries (mu0 r) g = (PowerSeries.mk fun m => ∫ x in Icc (-boxW r) (boxW r), evR g x ^ m * evR 1 x)
      + PowerSeries.C (Real.pi : ℂ)⁻¹ *
        ((PowerSeries.mk fun m => capInt r (capRest (((1 - r ^ 2) / (4 * r) : ℚ) : ℂ) g ^ m)) +
         (PowerSeries.mk fun m => capInt r (capRest (-(((1 - r ^ 2) / (4 * r) : ℚ) : ℂ)) g ^ m))) := by
  ext m
  rw [momSeries, PowerSeries.coeff_mk, momFun_mu0 r, map_add, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_pow, map_pow]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [evR]

/-- **At `u = 0` every nonconstant polynomial has a transcendental series**: the rectangle part is
transcendental (paper, Theorem 1.10(ii) for polytopes) and the two segment parts are algebraic. -/
theorem mu0_transcendental {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (g : MvPolynomial (Fin 2) ℂ)
    (hg : 0 < g.totalDegree) : ¬ IsAlgebraic (Polynomial ℂ) (momSeries (mu0 r) g) := by
  intro halg
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hK : ∀ a : ℂ, IsAlgebraic (Polynomial ℂ)
      (PowerSeries.mk fun m => capInt r (capRest a g ^ m)) := fun a => capInt_isAlgebraic hr' _
  have hC : IsAlgebraic (Polynomial ℂ) (PowerSeries.C (Real.pi : ℂ)⁻¹) := by
    simpa using PS.alg_C ℂ ((Real.pi : ℂ)⁻¹)
  rw [momSeries_mu0 r] at halg
  have hrect := halg.sub (hC.mul ((hK (((1 - r ^ 2) / (4 * r) : ℚ) : ℂ)).add
    (hK (-(((1 - r ^ 2) / (4 * r) : ℚ) : ℂ)))))
  rw [add_sub_cancel_right] at hrect
  refine alg_ii_polytope (isPolytopeUnion_box _ (boxW_pos hr hr1)) g 1 (fun c hc => ?_) ⟨0, ?_⟩ hrect
  · rw [hc, totalDegree_C] at hg; exact lt_irrefl _ hg
  · have h1 := integral_box_monomial (boxW r) (fun i => (boxW_pos hr hr1 i).le) (fun _ => 0)
    simp only [pow_zero, Finset.prod_const_one] at h1
    simp only [pow_zero, one_mul, evR, map_one, h1]
    rw [Fin.prod_univ_two]
    have hb : ∀ i, (((∫ y in (-boxW r i)..(boxW r i), (1 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      intro i
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have := boxW_pos hr hr1 i
      exact_mod_cast (by linarith : boxW r i - -boxW r i ≠ 0)
    exact mul_ne_zero (hb 0) (hb 1)

/-! ### The rescaling `X = x/π` -/

/-- `f(x, y) ↦ f(λx, y)`. -/
def scaleX (lam : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval ![C lam * X 0, X 1]

theorem coeff_scaleX (lam : ℂ) (p : MvPolynomial (Fin 2) ℂ) (s : Fin 2 →₀ ℕ) :
    AddMonoidAlgebra.coeff (scaleX lam p) s = lam ^ s 0 * AddMonoidAlgebra.coeff p s := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : scaleX lam (monomial u a) = monomial u (lam ^ u 0 * a) := by
      rw [scaleX, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq, mul_pow, ← C_pow]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        C_mul]
      ring
    rw [h1, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
    ring

/-- A table of the form `T(s) = λ^{s 0 + 1} μ(s)` is turned into `μ` by rescaling. -/
theorem momFun_scale (lam : ℂ) (μ T : (Fin 2 →₀ ℕ) → ℂ) (hT : ∀ s, T s = lam ^ (s 0 + 1) * μ s)
    (h : MvPolynomial (Fin 2) ℂ) : momFun T h = lam * momFun μ (scaleX lam h) := by
  classical
  have hsupp : (scaleX lam h).support ⊆ h.support := by
    intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    intro h0
    apply hs
    rw [coeff_scaleX, h0, mul_zero]
  rw [momFun, momFun, Finset.sum_subset hsupp (fun s _ hs => by
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hT, coeff_scaleX, pow_succ]; ring

/-! ### The main theorem -/

theorem transcendental_inv_pi_sq : Transcendental ℚ (((Real.pi : ℂ)) ^ 2)⁻¹ := fun h =>
  pi_not_mem_Qbar (mem_algebraicClosure_iff.2
    ((IsAlgebraic.inv_iff.1 h).of_pow two_pos))

/-- **Transcendence of the transform.**  For rational `0 < r < 1` and every nonconstant
`f ∈ ℂ[x, y]`, `H_{S_r, f}(s) = ∫_{S_r} dA/(s - f)` is not algebraic over `ℂ(s)` near infinity. -/
theorem stadium_not_algebraicAtInfty {r : ℚ} (hr : 0 < r) (hr1 : r < 1)
    (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree) :
    ¬ AlgebraicAtInfty (cauchy (stadium (r : ℝ)) f) := by
  intro halg
  obtain ⟨f₀, hf₀, hc₀, halg₀⟩ :=
    exists_noConst_of_algebraicAtInfty (isBounded_stadium _) hf halg
  set τ : ℂ := ((Real.pi : ℂ) ^ 2)⁻¹
  set μ : (Fin 2 →₀ ℕ) → ℂ := fun s => Polynomial.aeval τ (tablePoly r s)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hser : momSeries (domTable (stadium (r : ℝ))) f₀
      = PowerSeries.C (Real.pi : ℂ) * momSeries μ (scaleX Real.pi f₀) := by
    ext m
    rw [PowerSeries.coeff_C_mul, momSeries, momSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      momFun_scale (Real.pi : ℂ) μ _ (fun s => domTable_stadium hr hr1 s), map_pow]
  have hC : IsAlgebraic (Polynomial ℂ) (PowerSeries.C (Real.pi : ℂ)⁻¹) := by
    simpa using PS.alg_C ℂ ((Real.pi : ℂ)⁻¹)
  have h2 : IsAlgebraic (Polynomial ℂ) (momSeries μ (scaleX Real.pi f₀)) := by
    have := hC.mul (hser ▸ halg₀)
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hpi, map_one, one_mul] at this
  refine spec_transcendental (tablePoly r) (fun g hg => ?_) transcendental_inv_pi_sq
    (scaleX Real.pi f₀) ?_ ?_ h2
  · have : (fun s => Polynomial.aeval (0 : ℂ) (tablePoly r s)) = mu0 r :=
      funext fun s => tablePoly_eval_zero_eq hr hr1 s
    rw [this]
    exact mu0_transcendental hr hr1 g hg
  · intro h0
    obtain ⟨s, hs⟩ : ∃ s, AddMonoidAlgebra.coeff f₀ s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf₀ (MvPolynomial.ext _ _ fun s => hcon s)
    have := coeff_scaleX (Real.pi : ℂ) f₀ s
    rw [h0] at this
    exact hs ((mul_eq_zero.1 (this.symm.trans (by rfl))).resolve_left (pow_ne_zero _ hpi))
  · change AddMonoidAlgebra.coeff (scaleX Real.pi f₀) 0 = 0
    rw [coeff_scaleX, hc₀, mul_zero]

/-- **Transcendence of the moment series** (the manuscript's formulation): for rational
`0 < r < 1` and every nonconstant `f ∈ ℂ[x, y]`, `Σ_m t^m ∫_{S_r} f^m dA` is transcendental
over `ℂ(t)`. -/
theorem stadium_transcendental {r : ℚ} (hr : 0 < r) (hr1 : r < 1)
    (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ z in stadium (r : ℝ), evC f z ^ m) :=
  fun h => stadium_not_algebraicAtInfty hr hr1 f hf
    (algebraicAtInfty_of_isAlgebraic (isBounded_stadium _) f h)

/-- **`δ(S_r) = ∞`**: the stadium has no witness. -/
theorem delta_stadium {r : ℚ} (hr : 0 < r) (hr1 : r < 1) : delta (stadium (r : ℝ)) = ⊤ := by
  have hempty : {f : MvPolynomial (Fin 2) ℂ | IsWitness (stadium (r : ℝ)) f} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hf, hvan⟩
    apply stadium_transcendental hr hr1 f hf
    have : (PowerSeries.mk fun m => ∫ z in stadium (r : ℝ), evC f z ^ m)
        = PowerSeries.C (∫ z in stadium (r : ℝ), evC f z ^ 0) := by
      ext n
      rcases n with _ | n
      · simp
      · rw [PowerSeries.coeff_mk, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
        exact hvan _ (Nat.succ_pos n)
    rw [this]
    have := PS.alg_C ℂ (∫ z in stadium (r : ℝ), evC f z ^ 0)
    rwa [Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [delta, hempty, Set.image_empty, sInf_empty]

/-- `δ_alg(S_r) = ∞`: no nonconstant polynomial has an algebraic transform. -/
theorem deltaAlg_stadium {r : ℚ} (hr : 0 < r) (hr1 : r < 1) : deltaAlg (stadium (r : ℝ)) = ⊤ := by
  have hempty : {f : MvPolynomial (Fin 2) ℂ |
      0 < f.totalDegree ∧ AlgebraicAtInfty (cauchy (stadium (r : ℝ)) f)} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact stadium_not_algebraicAtInfty hr hr1 f
  rw [deltaAlg, hempty, Set.image_empty, sInf_empty]

/-- `δ_rat(S_r) = ∞`. -/
theorem deltaRat_stadium {r : ℚ} (hr : 0 < r) (hr1 : r < 1) : deltaRat (stadium (r : ℝ)) = ⊤ :=
  top_le_iff.1 ((deltaAlg_stadium hr hr1).symm.le.trans (deltaAlg_le_deltaRat _))

/-- **`StadiumStatement` holds** (survey Proposition 8.1 in the library's encoding). -/
theorem stadiumStatement : StadiumStatement := fun _ hr hr1 =>
  ⟨fun f hf => stadium_not_algebraicAtInfty hr hr1 f hf, fun i j => stadium_moment_mem hr hr1 i j⟩

/-- **Quadrature paper, Theorem `thm:stadium`.**  Let `0 < r < 1` be rational and `S_r` the set
of points at distance `< r` from `[-cπ, cπ] × {0}`, `c = (1 - r²)/(4r)`.  Then `|S_r| = π`, every
moment `∫_{S_r} x^i y^j dA` lies in `π ℚ[π²]`, for every nonconstant `f ∈ ℂ[x, y]` the series
`Σ_m t^m ∫_{S_r} f^m dA` is transcendental over `ℂ(t)`, and `δ(S_r) = ∞`. -/
theorem stadium_theorem {r : ℚ} (hr : 0 < r) (hr1 : r < 1) :
    volume (stadium (r : ℝ)) = ENNReal.ofReal Real.pi ∧
    (∀ i j : ℕ, ∃ p : Polynomial ℚ, ∫ z in stadium (r : ℝ), z.re ^ i * z.im ^ j
      = Real.pi * (p.map (algebraMap ℚ ℝ)).eval (Real.pi ^ 2)) ∧
    (∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ z in stadium (r : ℝ), evC f z ^ m)) ∧
    delta (stadium (r : ℝ)) = ⊤ :=
  ⟨volume_stadium hr hr1, stadium_moment_mem hr hr1, stadium_transcendental hr hr1,
    delta_stadium hr hr1⟩

end SemialgMoments.Stadium
end
