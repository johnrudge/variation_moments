module

public import SemialgMoments.New.PathFamily

/-!
# From an algebraic moment series to an algebraic transform

The converse of `Path.isAlgebraic_mk_of_algebraicAtInfty`: on a bounded planar domain, if the formal
moment series `Σ_m (∫_Ω f^m) t^m` is algebraic over `ℂ[t]`, then the transform
`H_{Ω,f}(s) = ∫_Ω dA/(s - f)` is algebraic over `ℂ(s)` near infinity.  Together the two say that
the two formal shapes of "transcendental over `ℂ(t)`" used in the library agree.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium

open MeasureTheory SemialgMoments.PSEval SemialgMoments.Path

/-- Evaluation of `Q(t, G)` for a convergent `G`. -/
theorem eval_aeval (Q : Polynomial (Polynomial ℂ)) {G : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hG : AbsConv G ρ) {t : ℂ} (ht : ‖t‖ ≤ ρ) :
    eval (Polynomial.aeval G Q) t = ∑ j ∈ Q.support, (Q.coeff j).eval t * eval G t ^ j := by
  have hterm : ∀ j ∈ Q.support,
      AbsConv (((Q.coeff j : Polynomial ℂ) : PowerSeries ℂ) * G ^ j) ρ := fun j _ =>
    AbsConv.mul hρ (AbsConv.polynomial hρ _) (AbsConv.pow hρ hG j)
  have haev : Polynomial.aeval G Q
      = ∑ j ∈ Q.support, ((Q.coeff j : Polynomial ℂ) : PowerSeries ℂ) * G ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Finset.sum_subset (s₁ := Q.support) (fun j hj => Finset.mem_range.2
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj)))
      (fun j _ hj => by simp [Polynomial.notMem_support_iff.1 hj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, PS.algebraMap_poly, Algebra.algebraMap_self, Polynomial.map_id]
  rw [haev, eval_sum hρ ht _ _ hterm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul hρ (AbsConv.polynomial hρ _) (AbsConv.pow hρ hG j) ht, eval_polynomial hρ _ ht,
    eval_pow hρ hG ht]

/-- **Bridge (converse).**  On a bounded domain, an algebraic moment series gives an algebraic
transform at infinity. -/
theorem algebraicAtInfty_of_isAlgebraic {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    (f : MvPolynomial (Fin 2) ℂ)
    (h : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ z in Ω, evC f z ^ m)) :
    AlgebraicAtInfty (cauchy Ω f) := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  obtain ⟨R, hR, hb⟩ := exists_bound_evC hΩ f
  obtain ⟨Q, hQ, hQG⟩ := h
  set G : PowerSeries ℂ := PowerSeries.mk fun m => ∫ z in Ω, evC f z ^ m with hGdef
  set N := Q.support.sup fun j => (Q.coeff j).natDegree with hN
  set ρ : ℝ := 1 / (R + 1) with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hRρ : R * ρ < 1 := by
    rw [hρdef, mul_one_div, div_lt_one (by linarith)]; linarith
  have hG : AbsConv G ρ := absConv_mk_moments hR hb hρ.le hRρ
  refine ⟨∑ j ∈ Q.support, Polynomial.C ((Q.coeff j).reflect N * Polynomial.X ^ j) *
    Polynomial.X ^ j, ?_, R + 1, fun s hs => ?_⟩
  · obtain ⟨j, hj⟩ := Polynomial.support_nonempty.2 hQ
    intro hzero
    have h1 := congrArg (fun T : Polynomial (Polynomial ℂ) => T.coeff j) hzero
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_ite_eq, ite_eq_left hj] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (Polynomial.mem_support_iff.1 hj) ((Polynomial.reflect_eq_zero_iff).1 h2)
    · exact pow_ne_zero _ Polynomial.X_ne_zero h2
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    set t := s⁻¹ with ht
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    have htρ : ‖t‖ ≤ ρ := by
      rw [ht, norm_inv, hρdef, one_div]
      exact (inv_le_inv₀ hpos (by linarith)).2 hs.le
    have hRs : R < ‖s‖ := by linarith
    have hH : t * eval G t = cauchy Ω f s := by
      have h1 := hasSum_resolvent hR (continuous_evC f).aestronglyMeasurable hb hRs
      have h2 := (hasSum_eval hG htρ).mul_left t
      refine h2.unique (h1.congr_fun fun n => ?_)
      rw [hGdef, PowerSeries.coeff_mk, ht]; ring
    have hEG : eval G t = s * cauchy Ω f s := by
      rw [← hH, ht, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    have h0 := congrArg (fun F => eval F t) hQG
    simp only [eval_zero] at h0
    rw [eval_aeval Q hρ.le hG htρ, hEG] at h0
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hrefl : ∀ j ∈ Q.support, ((Q.coeff j).reflect N).eval s = (Q.coeff j).eval t * s ^ N := by
      intro j hj
      have hdeg : (Q.coeff j).natDegree ≤ N :=
        Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj
      let _ : Invertible t := invertibleOfNonzero (inv_ne_zero hs0)
      have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) t N (Q.coeff j) hdeg
      simp only [Polynomial.eval₂_id, invOf_eq_inv, ht, inv_inv] at this
      rw [← this, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, mul_one]
    calc ∑ j ∈ Q.support, ((Q.coeff j).reflect N).eval s * s ^ j * cauchy Ω f s ^ j
        = s ^ N * ∑ j ∈ Q.support, (Q.coeff j).eval t * (s * cauchy Ω f s) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hrefl j hj]; ring
      _ = 0 := by rw [h0, mul_zero]

end SemialgMoments.Stadium

end
