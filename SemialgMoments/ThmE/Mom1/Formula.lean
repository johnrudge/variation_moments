module

public import SemialgMoments.ThmE.Mom1.Series
public import SemialgMoments.ThmE.Mom1.PF
public import SemialgMoments.ThmE.Mom1.BSep

/-!
# The closed form of the one-variable moment series

With `u = 1/t`, `D_u = lc⁻¹ (F - u)` is monic in `x` over `ℂ[u]`; dividing `u H` by it gives
`u H = D_u Q_u + R_u`. For small `t ≠ 0`, with `s` the roots of `1 - t F` (`moment_formula`):

`G(t) = -lc⁻¹ ∑_k Q_k(1/t)/(k+1) + ∑_{ξ ∈ s} H(ξ) B₀(t, ξ) D(t)⁻¹ log (1 - 1/ξ)`,

where `A₀ B + B₀ ∂B/∂x = D` is a Bézout relation for `B = 1 - t F`.
-/

@[expose] public section
noncomputable section

open Complex Real Polynomial Set MeasureTheory
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Concrete

/-- `D_u = lc⁻¹ (F - u)`. -/
def Du (F : ℂ[X]) : ℂ[X][X] := C (C F.leadingCoeff⁻¹) * (F.map C - C X)

/-- `H_u = u H`. -/
def Hu (H : ℂ[X]) : ℂ[X][X] := C X * H.map C

theorem natDegree_map_C (F : ℂ[X]) : (F.map (C : ℂ →+* ℂ[X])).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (C_injective) _

theorem lc_ne {F : ℂ[X]} (hd : 0 < F.natDegree) : F.leadingCoeff ≠ 0 := by
  intro h; rw [leadingCoeff_eq_zero] at h; subst h; simp at hd

theorem Du_monic {F : ℂ[X]} (hd : 0 < F.natDegree) : (Du F).Monic := by
  have hlt : (C X : ℂ[X][X]).degree < (F.map C).degree := by
    rw [degree_C X_ne_zero, degree_eq_natDegree (map_ne_zero (fun h => by simp [h] at hd)),
      natDegree_map_C]
    exact_mod_cast hd
  have h1 : (F.map C - C X).leadingCoeff = C F.leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_map_of_injective C_injective]
  rw [Monic, Du, leadingCoeff_mul, leadingCoeff_C, h1, ← C_mul, inv_mul_cancel₀ (lc_ne hd), C_1]

theorem natDegree_Du {F : ℂ[X]} (hd : 0 < F.natDegree) : (Du F).natDegree = F.natDegree := by
  have hlt : (C X : ℂ[X][X]).degree < (F.map C).degree := by
    rw [degree_C X_ne_zero, degree_eq_natDegree (map_ne_zero (fun h => by simp [h] at hd)),
      natDegree_map_C]
    exact_mod_cast hd
  rw [Du, natDegree_C_mul (C_ne_zero.2 (inv_ne_zero (lc_ne hd))),
    natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_C, natDegree_map_C]; exact hd), natDegree_map_C]

theorem evalC (u : ℂ) : (evalRingHom u).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext; simp

theorem spec_Du (F : ℂ[X]) (u : ℂ) : spec (Du F) u = C F.leadingCoeff⁻¹ * (F - C u) := by
  simp [Du, spec, Polynomial.map_map, evalC]

theorem spec_Hu (H : ℂ[X]) (u : ℂ) : spec (Hu H) u = C u * H := by
  simp [Hu, spec, Polynomial.map_map, evalC]

theorem spec_divmod (F H : ℂ[X]) (u : ℂ) :
    spec (Hu H) u = spec (Du F) u * spec (Hu H /ₘ Du F) u + spec (Hu H %ₘ Du F) u := by
  have := modByMonic_add_div (Hu H) (Du F)
  conv_lhs => rw [← this]
  simp only [spec, Polynomial.map_add, Polynomial.map_mul]; ring

theorem natDegree_spec_mod {F : ℂ[X]} (hd : 0 < F.natDegree) (H : ℂ[X]) (u : ℂ) :
    (spec (Hu H %ₘ Du F) u).natDegree < F.natDegree ∨ spec (Hu H %ₘ Du F) u = 0 := by
  by_cases h0 : spec (Hu H %ₘ Du F) u = 0
  · exact Or.inr h0
  left
  have h1 := degree_modByMonic_lt (Hu H) (Du_monic hd)
  have h2 : (spec (Hu H %ₘ Du F) u).degree ≤ (Hu H %ₘ Du F).degree := degree_map_le
  rw [degree_eq_natDegree (Du_monic hd).ne_zero, natDegree_Du hd] at h1
  rw [degree_eq_natDegree h0] at h2
  exact_mod_cast lt_of_le_of_lt h2 h1

theorem mem_roots_Du {F : ℂ[X]} {u : ℂ} {s : Finset ℂ}
    (hs : spec (Du F) u = ∏ ξ ∈ s, (X - C ξ)) {ξ : ℂ} (hξ : ξ ∈ s) (hd : 0 < F.natDegree) :
    F.eval ξ = u := by
  have h := congrArg (eval ξ) hs
  rw [eval_prod, Finset.prod_eq_zero hξ (by simp), spec_Du] at h
  simp only [eval_mul, eval_C, eval_sub] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (inv_eq_zero.1 h) (lc_ne hd)
  · exact sub_eq_zero.1 h

/-- **Partial fractions for `H / (1 - t F)`.** -/
theorem integrand_pf {F : ℂ[X]} (hd : 0 < F.natDegree) (H : ℂ[X]) {t : ℂ} (ht : t ≠ 0)
    {s : Finset ℂ} (hs : spec (Du F) t⁻¹ = ∏ ξ ∈ s, (X - C ξ)) (hcard : s.card = F.natDegree)
    {x : ℂ} (hx : 1 - t * F.eval x ≠ 0) :
    H.eval x / (1 - t * F.eval x) =
      -F.leadingCoeff⁻¹ * (spec (Hu H /ₘ Du F) t⁻¹).eval x +
        ∑ ξ ∈ s, -F.leadingCoeff⁻¹ * (t⁻¹ * H.eval ξ) / (∏ η ∈ s.erase ξ, (ξ - η)) / (x - ξ) := by
  set u := t⁻¹
  set lc := F.leadingCoeff
  have hlc : lc ≠ 0 := lc_ne hd
  set Q := spec (Hu H /ₘ Du F) u
  set R := spec (Hu H %ₘ Du F) u
  have hDx : ∀ y, (spec (Du F) u).eval y = ∏ ξ ∈ s, (y - ξ) := fun y => by
    rw [hs, eval_prod]; simp
  have hDx' : (spec (Du F) u).eval x = lc⁻¹ * (F.eval x - u) := by
    rw [spec_Du]; simp [lc]
  have hxs : x ∉ s := by
    intro h
    apply hx
    have := mem_roots_Du hs h hd
    rw [this]; simp [u, ht]
  have hPi : ∏ ξ ∈ s, (x - ξ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ξ hξ => sub_ne_zero.2 fun h => hxs (h ▸ hξ)
  have hR := pf_simple s R (by rw [hcard]; exact natDegree_spec_mod hd H u) hxs
  have hRξ : ∀ ξ ∈ s, R.eval ξ = u * H.eval ξ := fun ξ hξ => by
    have h := congrArg (eval ξ) (spec_divmod F H u)
    rw [spec_Hu, eval_add, eval_mul, eval_mul, eval_C, hDx, Finset.prod_eq_zero hξ (sub_self ξ),
      zero_mul, zero_add] at h
    exact h.symm
  have hmain := congrArg (eval x) (spec_divmod F H u)
  rw [spec_Hu, eval_add, eval_mul, eval_mul, eval_C] at hmain
  have h1 : 1 - t * F.eval x = -t * lc * (spec (Du F) u).eval x := by
    rw [hDx']; simp only [u]; field_simp; ring
  have hD0 : (spec (Du F) u).eval x ≠ 0 := by rw [hDx]; exact hPi
  rw [h1]
  have e2 : H.eval x / (-t * lc * (spec (Du F) u).eval x) =
      -lc⁻¹ * (Q.eval x + R.eval x / (spec (Du F) u).eval x) := by
    have hH : H.eval x = t * ((spec (Du F) u).eval x * Q.eval x + R.eval x) := by
      rw [← hmain]; simp only [u]; field_simp
    rw [hH]
    field_simp
  rw [e2, hDx x, hR, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [hRξ ξ hξ]; ring

theorem integral_poly01 (P : ℂ[X]) :
    ∫ y in (0:ℝ)..1, P.eval (y : ℂ) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k / (k + 1) := by
  simp_rw [eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum fun k _ => (Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have : ∫ y in (0:ℝ)..1, ((y : ℂ)) ^ k = ((∫ y in (0:ℝ)..1, y ^ k : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
  rw [this, integral_pow]
  push_cast; simp [div_eq_mul_inv]

theorem coeff_spec' (P : ℂ[X][X]) (u : ℂ) (k : ℕ) : (spec P u).coeff k = (P.coeff k).eval u := by
  simp [spec, coeff_map]

theorem integral_spec01 (P : ℂ[X][X]) (u : ℂ) :
    ∫ y in (0:ℝ)..1, (spec P u).eval (y : ℂ) =
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval u / (k + 1) := by
  rw [integral_poly01]
  have hle : (spec P u).natDegree ≤ P.natDegree := natDegree_map_le
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hle)]
  have hz : ∑ k ∈ Finset.Ico ((spec P u).natDegree + 1) (P.natDegree + 1),
      (P.coeff k).eval u / (k + 1) = 0 := Finset.sum_eq_zero fun k hk => by
    rw [← coeff_spec', coeff_eq_zero_of_natDegree_lt (by simp at hk; omega), zero_div]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_spec']

/-- **The closed form of the one-variable moment series.** -/
theorem moment_formula (f h : MvPolynomial (Fin 1) ℂ) (hd : 0 < (F1 f).natDegree) {t : ℂ}
    (ht0 : t ≠ 0) (ht : ‖t‖ * pbound (F1 f) < 1) {s : Finset ℂ}
    (hs : spec (Du (F1 f)) t⁻¹ = ∏ ξ ∈ s, (X - C ξ)) (hcard : s.card = (F1 f).natDegree)
    {A₀ B₀ : ℂ[X][X]} {D : ℂ[X]}
    (hUV : A₀ * Bp (F1 f) + B₀ * derivative (Bp (F1 f)) = C D) (hD : D.eval t ≠ 0) :
    PSEval.eval (momentSeries 1 f h) t =
      -(F1 f).leadingCoeff⁻¹ * ∑ k ∈ Finset.range ((Hu (F1 h) /ₘ Du (F1 f)).natDegree + 1),
          ((Hu (F1 h) /ₘ Du (F1 f)).coeff k).eval t⁻¹ / (k + 1) +
        ∑ ξ ∈ s, (F1 h).eval ξ * (spec B₀ t).eval ξ * (D.eval t)⁻¹ * Complex.log (1 - 1 / ξ) := by
  set F := F1 f
  set H := F1 h
  set lc := F.leadingCoeff
  have hlc : lc ≠ 0 := lc_ne hd
  have hne : ∀ y ∈ uIcc (0 : ℝ) 1, 1 - t * F.eval (y : ℂ) ≠ 0 := fun y hy h0 => by
    have h1 : ‖t * F.eval (y : ℂ)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_eval_le (norm_ofReal_le hy))
        (norm_nonneg _)) ht
    have h2 : t * F.eval (y : ℂ) = 1 := (sub_eq_zero.1 h0).symm
    rw [h2] at h1; simp at h1
  have hroot : ∀ ξ ∈ s, t * F.eval ξ = 1 := fun ξ hξ => by
    rw [mem_roots_Du hs hξ hd]; exact mul_inv_cancel₀ ht0
  have hbig : ∀ ξ ∈ s, 1 < ‖ξ‖ := fun ξ hξ => by
    by_contra hle
    push Not at hle
    have h1 : ‖t * F.eval ξ‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_eval_le hle) (norm_nonneg _)) ht
    rw [hroot ξ hξ] at h1; simp at h1
  have hsne : ∀ y ∈ uIcc (0 : ℝ) 1, ∀ ξ ∈ s, (y : ℂ) - ξ ≠ 0 := fun y hy ξ hξ h0 => by
    have h1 := hbig ξ hξ
    have hy1 := norm_ofReal_le hy
    rw [sub_eq_zero] at h0
    rw [← h0] at h1; linarith
  -- the coefficients
  have hcoef : ∀ ξ ∈ s, -lc⁻¹ * (t⁻¹ * H.eval ξ) / (∏ η ∈ s.erase ξ, (ξ - η)) =
      H.eval ξ * (spec B₀ t).eval ξ * (D.eval t)⁻¹ := by
    intro ξ hξ
    have hder : ∏ η ∈ s.erase ξ, (ξ - η) = lc⁻¹ * (derivative F).eval ξ := by
      have h1 := congrArg (fun P => (derivative P).eval ξ) hs
      rw [spec_Du, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
        derivative_C, sub_zero, eval_mul, eval_C] at h1
      rw [h1]
      have := eval_multiset_prod_X_sub_C_derivative (S := s.val) (r := ξ) hξ
      rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, this, Finset.erase_val]
    have hB := congrArg (fun P => (spec P t).eval ξ) hUV
    simp only [spec, Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul,
      eval_C] at hB
    have hBξ : ((Bp F).map (evalRingHom t)).eval ξ = 0 := by
      rw [show (Bp F).map (evalRingHom t) = spec (Bp F) t from rfl, spec_Bp]
      simp [hroot ξ hξ]
    have hB'ξ : ((derivative (Bp F)).map (evalRingHom t)).eval ξ = -t * (derivative F).eval ξ := by
      rw [derivative_Bp]; simp [Polynomial.map_map, evalC]
    rw [hBξ, hB'ξ, mul_zero, zero_add] at hB
    have hD' : (D.eval t) = ((B₀.map (evalRingHom t)).eval ξ) * (-t * (derivative F).eval ξ) :=
      hB.symm
    have hF' : (derivative F).eval ξ ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at hD'; exact hD hD'
    rw [hder, show (spec B₀ t) = B₀.map (evalRingHom t) from rfl, hD']
    have hB0 : (B₀.map (evalRingHom t)).eval ξ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hD'; exact hD hD'
    field_simp
  rw [eval_moment_one f h ht]
  have hcongr : ∀ y ∈ uIcc (0 : ℝ) 1, H.eval (y : ℂ) / (1 - t * F.eval (y : ℂ)) =
      -lc⁻¹ * (spec (Hu H /ₘ Du F) t⁻¹).eval (y : ℂ) +
        ∑ ξ ∈ s, (H.eval ξ * (spec B₀ t).eval ξ * (D.eval t)⁻¹) * ((y : ℂ) - ξ)⁻¹ := by
    intro y hy
    rw [integrand_pf hd H ht0 hs hcard (hne y hy)]
    congr 1
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [← hcoef ξ hξ, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun y : ℝ => -lc⁻¹ * (spec (Hu H /ₘ Du F) t⁻¹).eval (y : ℂ))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : ∀ ξ ∈ s, IntervalIntegrable
      (fun y : ℝ => (H.eval ξ * (spec B₀ t).eval ξ * (D.eval t)⁻¹) * ((y : ℂ) - ξ)⁻¹)
      MeasureTheory.volume 0 1 := fun ξ hξ =>
    ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.inv₀
      (Continuous.continuousOn (by fun_prop)) fun y hy => hsne y hy ξ hξ))
  have hint2' := IntervalIntegrable.sum s hint2
  rw [Finset.sum_fn] at hint2'
  rw [intervalIntegral.integral_add hint1 hint2', intervalIntegral.integral_const_mul, integral_spec01,
    intervalIntegral.integral_finsetSum hint2]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [intervalIntegral.integral_const_mul, integral_inv_sub (hbig ξ hξ)]

end SemialgMoments.ThmE.Mom1
