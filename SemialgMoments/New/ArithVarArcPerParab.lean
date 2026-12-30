module

public import SemialgMoments.New.ArithVarArcPerSquare

/-!
# `ArcPerDecomp` for a non-planar complex observable with two-dimensional image

The pair `(u, 1_{[0,1]²})` with `u(x, y) = x² + i y`.  The observable is not of the form
`F(αx + βy)` (so the pair is neither a planar nor a polytope term), its image is the square
`[0,1] + i[0,1]`, and its value distribution has the non-constant area density
`1/(2√(Re u))`.  The Green / `∂̄`-primitive step is done by hand: pointwise
`u^m = ∂_x (x u^m) + 2 i x² ∂_y (u^m)`, so (`parab_moment_eq`)
`∫∫ u^m = ∫₀¹ (1 + i s)^m ds + ∫₀¹ (s² + i)^m 2 i s² ds - ∫₀¹ (s²)^m 2 i s² ds`,
three boundary arcs with holomorphic densities whose jumps `ρ/φ'` are `-i`, `i √(u - i)`,
`-i √u`, roots of `w + i`, `w² + u - i`, `w² + u` over `ℚ̄`.  Hence `ArcPerDecomp` holds
(`arcPerDecomp_parab`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Leray
open SemialgMoments.ArithVar.Two

/-- The observable `x² + i y`. -/
def uPb (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) ^ 2 + Complex.I * (v 1 : ℂ)

theorem sa_uPb : Geo.SA ∅ uPb := by unfold uPb; sadef

theorem continuous_uPb : Continuous uPb := by unfold uPb; fun_prop

theorem integrable_uPb (m : ℕ) : Integrable fun x => uPb x ^ m * gSq x := by
  have e : (fun x => uPb x ^ m * gSq x) = (Icc (0 : Fin 2 → ℝ) 1).indicator fun x => uPb x ^ m := by
    funext x
    by_cases hx : x ∈ Icc (0 : Fin 2 → ℝ) 1 <;> simp [gSq, hx]
  rw [e]
  exact (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_uPb.pow m).continuousOn.integrableOn_compact isCompact_Icc)

/-- The pair `(x² + i y, 1_{[0,1]²})`. -/
def parabPair : SemialgPair where
  r := 1
  N := fun _ => 2
  f := fun _ => uPb
  g := fun _ => gSq
  semialg_f := fun _ => semialgFun_iff.2 sa_uPb
  semialg_g := fun _ => semialgFun_iff.2 sa_gSq
  integrable := fun _ m => integrable_uPb m

theorem parabPair_moment (m : ℕ) :
    parabPair.moment m = ∫ v in Icc (0 : Fin 2 → ℝ) 1, uPb v ^ m := by
  change ∑ _i : Fin 1, ∫ x, uPb x ^ m * gSq x = _
  rw [Fin.sum_univ_one, ← integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc (0 : Fin 2 → ℝ) 1 <;> simp [gSq, hx]

/-- The image of `u` on the support is the whole square `[0,1] + i [0,1]`. -/
theorem image_parab (w : ℂ) (h0 : w.re ∈ Icc (0 : ℝ) 1) (h1 : w.im ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ Icc (0 : Fin 2 → ℝ) 1, uPb v = w := by
  refine ⟨![Real.sqrt w.re, w.im], ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · fin_cases j
    · simp [Real.sqrt_nonneg]
    · simp [h1.1]
  · fin_cases j
    · simp [Real.sqrt_le_one, h0.2]
    · simp [h1.2]
  · simp only [uPb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0.1, mul_comm]
    exact Complex.re_add_im w

/-! ## Fubini on the unit square -/

theorem setIntegral_square {F : ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    (∫ v in Icc (0 : Fin 2 → ℝ) 1, F (v 0) (v 1)) = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y ∧
    (∫ v in Icc (0 : Fin 2 → ℝ) 1, F (v 0) (v 1)) = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x y := by
  set e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have mp := volume_preserving_finTwoArrow ℝ
  have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : Fin 2 → ℝ) 1 := by
    ext v
    simp only [mem_preimage, mem_prod, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    change ((0 ≤ v 0 ∧ v 0 ≤ 1) ∧ (0 ≤ v 1 ∧ v 1 ≤ 1)) ↔ _
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨fun i => by fin_cases i <;> simp [a, c], fun i => by fin_cases i <;> simp [b, d]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 0, h2 0⟩, h1 1, h2 1⟩
  have h1 : (∫ v in Icc (0 : Fin 2 → ℝ) 1, F (v 0) (v 1)) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p.1 p.2 := by
    have := mp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ => F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [hpre] at this
    exact this
  have hint : IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hii : ∀ G : ℝ → ℂ, ∫ x in Icc (0 : ℝ) 1, G x = ∫ x in (0 : ℝ)..1, G x := fun G => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  rw [Measure.volume_eq_prod] at h1 hint
  refine ⟨?_, ?_⟩
  · rw [h1, setIntegral_prod _ hint, hii]
    congr 1; funext x; exact hii _
  · rw [h1, ← setIntegral_prod_swap, setIntegral_prod _ ?_, hii]
    · congr 1; funext y; exact hii _
    · have : Continuous fun p : ℝ × ℝ => F p.2 p.1 := hF.comp continuous_swap
      exact this.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-! ## The Green identity -/

/-- `u(x, y) = x² + i y` as a function of two reals. -/
def uxy (x y : ℝ) : ℂ := (x : ℂ) ^ 2 + Complex.I * (y : ℂ)

theorem continuous_uxy : Continuous fun p : ℝ × ℝ => uxy p.1 p.2 := by unfold uxy; fun_prop

theorem hasDerivAt_x (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) * uxy x y ^ m)
      (uxy x y ^ m + 2 * m * (x : ℂ) ^ 2 * uxy x y ^ (m - 1)) x := by
  have hu : HasDerivAt (fun x : ℝ => uxy x y) (2 * (x : ℂ)) x := by
    have := ((hasDerivAt_id x).ofReal_comp.pow 2).add_const (Complex.I * (y : ℂ))
    simpa [uxy] using this
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  convert h1.fun_mul (hu.fun_pow m) using 1
  ring

theorem hasDerivAt_y (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => uxy x y ^ m) (Complex.I * m * uxy x y ^ (m - 1)) y := by
  have hu : HasDerivAt (fun y : ℝ => uxy x y) Complex.I y := by
    have := ((hasDerivAt_id y).ofReal_comp.const_mul Complex.I).const_add ((x : ℂ) ^ 2)
    simpa [uxy] using this
  convert hu.fun_pow m using 1
  ring

/-- **Green's identity for `x² + i y` on the square.** -/
theorem parab_moment_eq (m : ℕ) :
    (∫ v in Icc (0 : Fin 2 → ℝ) 1, uPb v ^ m) =
      (∫ s in (0 : ℝ)..1, (1 + Complex.I * (s : ℂ)) ^ m * 1) +
      (∫ s in (0 : ℝ)..1, ((s : ℂ) ^ 2 + Complex.I) ^ m * (2 * Complex.I * (s : ℂ) ^ 2)) +
      ∫ s in (0 : ℝ)..1, ((s : ℂ) ^ 2) ^ m * (-(2 * Complex.I * (s : ℂ) ^ 2)) := by
  set D1 : ℝ → ℝ → ℂ := fun x y => uxy x y ^ m + 2 * m * (x : ℂ) ^ 2 * uxy x y ^ (m - 1)
  set D2 : ℝ → ℝ → ℂ := fun x y => 2 * Complex.I * (x : ℂ) ^ 2 *
    (Complex.I * m * uxy x y ^ (m - 1))
  have hc1 : Continuous fun p : ℝ × ℝ => D1 p.1 p.2 := by
    simp only [D1]; have := continuous_uxy; fun_prop
  have hc2 : Continuous fun p : ℝ × ℝ => D2 p.1 p.2 := by
    simp only [D2]; have := continuous_uxy; fun_prop
  have hpt : ∀ x y, uxy x y ^ m = D1 x y + D2 x y := fun x y => by
    simp only [D1, D2]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-2 * ((m : ℂ) + 1) * (x : ℂ) ^ 2 * uxy x y ^ m) * hI
  have hL : (∫ v in Icc (0 : Fin 2 → ℝ) 1, uPb v ^ m) =
      ∫ v in Icc (0 : Fin 2 → ℝ) 1, (D1 (v 0) (v 1) + D2 (v 0) (v 1)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    rw [← hpt]; rfl
  have hD1c : ∀ y, Continuous fun x => D1 x y := fun y =>
    hc1.comp (continuous_id.prodMk continuous_const)
  have hD2c : ∀ x, Continuous fun y => D2 x y := fun x =>
    hc2.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous fun v : Fin 2 → ℝ => (v 0, v 1) := by fun_prop
  have hi1 : IntegrableOn (fun v : Fin 2 → ℝ => D1 (v 0) (v 1)) (Icc 0 1) :=
    (hc1.comp hv).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun v : Fin 2 → ℝ => D2 (v 0) (v 1)) (Icc 0 1) :=
    (hc2.comp hv).continuousOn.integrableOn_compact isCompact_Icc
  rw [hL, integral_add hi1 hi2, (setIntegral_square hc1).2, (setIntegral_square hc2).1]
  have e1 : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, D1 x y = (1 + Complex.I * (y : ℂ)) ^ m * 1 := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_x m x y)
      ((hD1c y).intervalIntegrable 0 1)]
    simp [uxy]
  have e2 : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, D2 x y =
      ((x : ℂ) ^ 2 + Complex.I) ^ m * (2 * Complex.I * (x : ℂ) ^ 2) +
        ((x : ℂ) ^ 2) ^ m * (-(2 * Complex.I * (x : ℂ) ^ 2)) := by
    intro x
    have hcu : Continuous fun y : ℝ => uxy x y := by unfold uxy; fun_prop
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_y m x y) (by
        have : Continuous fun y : ℝ => Complex.I * m * uxy x y ^ (m - 1) := by fun_prop
        exact this.intervalIntegrable 0 1)]
    simp only [uxy, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero]
    ring
  simp only [e1, e2]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), add_assoc]

/-! ## The three boundary arcs -/

/-- The arcs: the right side `1 + i s`, the image of the top side `s² + i`, of the bottom `s²`. -/
def φPb : Fin 3 → ℂ → ℂ := ![fun s => 1 + Complex.I * s, fun s => s ^ 2 + Complex.I, fun s => s ^ 2]

/-- The densities. -/
def ρPb : Fin 3 → ℂ → ℂ :=
  ![fun _ => 1, fun s => 2 * Complex.I * s ^ 2, fun s => -(2 * Complex.I * s ^ 2)]

/-- The jump curves `w + i = 0`, `w² + u - i = 0`, `w² + u = 0` over `ℚ̄`. -/
def qPb : Fin 3 → KZ.Qbar[X][X] := ![X + C (C iQ), X ^ 2 + C (X - C iQ), X ^ 2 + C X]

theorem iQ_val : ((iQ : KZ.Qbar) : ℂ) = Complex.I := rfl

theorem bev_qPb0 (z w : ℂ) : bev (qPb 0) z w = w + Complex.I := by
  simp [qPb, bev, iQ_val]

theorem bev_qPb1 (z w : ℂ) : bev (qPb 1) z w = w ^ 2 + (z - Complex.I) := by
  simp [qPb, bev, iQ_val]

theorem bev_qPb2 (z w : ℂ) : bev (qPb 2) z w = w ^ 2 + z := by
  simp [qPb, bev]

theorem qpoly2_toC (Q : KZ.Qbar[X][X]) : QPoly2 (toC Q) := fun i j => by
  simp only [toC, coeff_map, coe_mapRingHom]
  exact Subtype.coe_prop _

theorem toC_ne_zero {Q : KZ.Qbar[X][X]} (hQ : Q ≠ 0) : toC Q ≠ 0 := by
  rw [toC, Ne, Polynomial.map_eq_zero_iff]
  · exact hQ
  · exact Polynomial.map_injective _ (algebraMap KZ.Qbar ℂ).injective

theorem bev_zero' (z w : ℂ) : bev (0 : KZ.Qbar[X][X]) z w = 0 := by simp [bev]

theorem qPb_ne_zero (k : Fin 3) : qPb k ≠ 0 := by
  intro h
  fin_cases k
  · have h' : bev (qPb 0) 0 0 = bev 0 0 0 := by rw [show qPb 0 = 0 from h]
    rw [bev_qPb0, bev_zero'] at h'; simp at h'
  · have h' : bev (qPb 1) 0 1 = bev 0 0 1 := by rw [show qPb 1 = 0 from h]
    rw [bev_qPb1, bev_zero'] at h'
    have := congrArg Complex.re h'; simp at this
  · have h' : bev (qPb 2) 0 1 = bev 0 0 1 := by rw [show qPb 2 = 0 from h]
    rw [bev_qPb2, bev_zero'] at h'; simp at h'

theorem deriv_φPb0 : deriv (φPb 0) = fun _ => Complex.I := by
  funext y
  have : HasDerivAt (φPb 0) Complex.I y := by
    simpa [φPb] using ((hasDerivAt_id y).const_mul Complex.I).const_add (1 : ℂ)
  exact this.deriv

theorem deriv_φPb1 : deriv (φPb 1) = fun y => 2 * y := by
  funext y
  have : HasDerivAt (φPb 1) (2 * y) y := by
    simpa [φPb] using ((hasDerivAt_pow 2 y).add_const Complex.I)
  exact this.deriv

theorem deriv_φPb2 : deriv (φPb 2) = fun y => 2 * y := by
  funext y
  have : HasDerivAt (φPb 2) (2 * y) y := by simpa [φPb] using hasDerivAt_pow 2 y
  exact this.deriv

theorem alg_parab0 (y : ℂ) :
    (spec (toC (qPb 0)) (φPb 0 y)).eval (ρPb 0 y / deriv (φPb 0) y) = 0 := by
  rw [toC_eval, bev_qPb0, deriv_φPb0]
  show 1 / Complex.I + Complex.I = 0
  rw [one_div, Complex.inv_I]; ring

theorem alg_parab1 {y : ℂ} (hy : y ≠ 0) :
    (spec (toC (qPb 1)) (φPb 1 y)).eval (ρPb 1 y / deriv (φPb 1) y) = 0 := by
  rw [toC_eval, bev_qPb1, deriv_φPb1]
  show (2 * Complex.I * y ^ 2 / (2 * y)) ^ 2 + (y ^ 2 + Complex.I - Complex.I) = 0
  have e : 2 * Complex.I * y ^ 2 / (2 * y) = Complex.I * y := by field_simp
  rw [e]; linear_combination y ^ 2 * Complex.I_sq

theorem alg_parab2 {y : ℂ} (hy : y ≠ 0) :
    (spec (toC (qPb 2)) (φPb 2 y)).eval (ρPb 2 y / deriv (φPb 2) y) = 0 := by
  rw [toC_eval, bev_qPb2, deriv_φPb2]
  show (-(2 * Complex.I * y ^ 2) / (2 * y)) ^ 2 + y ^ 2 = 0
  have e : -(2 * Complex.I * y ^ 2) / (2 * y) = -(Complex.I * y) := by field_simp
  rw [e]; linear_combination y ^ 2 * Complex.I_sq

theorem analytic_φPb (k : Fin 3) (x : ℂ) : AnalyticAt ℂ (φPb k) x := by
  fin_cases k
  · show AnalyticAt ℂ (fun s : ℂ => 1 + Complex.I * s) x; fun_prop
  · show AnalyticAt ℂ (fun s : ℂ => s ^ 2 + Complex.I) x; fun_prop
  · show AnalyticAt ℂ (fun s : ℂ => s ^ 2) x; fun_prop

theorem analytic_ρPb (k : Fin 3) (x : ℂ) : AnalyticAt ℂ (ρPb k) x := by
  fin_cases k
  · show AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x; fun_prop
  · show AnalyticAt ℂ (fun s : ℂ => 2 * Complex.I * s ^ 2) x; fun_prop
  · show AnalyticAt ℂ (fun s : ℂ => -(2 * Complex.I * s ^ 2)) x; fun_prop

theorem arcData_parab (k : Fin 3) : ArcData (φPb k) (ρPb k) 0 1 (toC (qPb k)) := by
  refine ⟨zero_le_one, fun x _ => analytic_φPb k _, fun x _ => analytic_ρPb k _,
    fun x _ hd => ?_⟩
  fin_cases k
  · exact Eventually.of_forall fun y => alg_parab0 y
  · have hx : (x : ℂ) ≠ 0 := by
      intro h0; apply hd; show deriv (φPb 1) (x : ℂ) = 0; rw [deriv_φPb1, h0]; simp
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using alg_parab1 hy
  · have hx : (x : ℂ) ≠ 0 := by
      intro h0; apply hd; show deriv (φPb 2) (x : ℂ) = 0; rw [deriv_φPb2, h0]; simp
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using alg_parab2 hy

theorem crit_parab (k : Fin 3) :
    {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ deriv (φPb k) (x : ℂ) = 0}.Finite := by
  refine (Set.finite_singleton (0 : ℝ)).subset fun x hx => ?_
  obtain ⟨-, h⟩ := hx
  fin_cases k
  · change deriv (φPb 0) (x : ℂ) = 0 at h
    rw [deriv_φPb0] at h; exact absurd h Complex.I_ne_zero
  · change deriv (φPb 1) (x : ℂ) = 0 at h
    rw [deriv_φPb1] at h; simpa using h
  · change deriv (φPb 2) (x : ℂ) = 0 at h
    rw [deriv_φPb2] at h; simpa using h

theorem norm_φPb_le (k : Fin 3) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖φPb k (x : ℂ)‖ ≤ 2 := by
  have h0 := hx.1
  have h1 := hx.2
  fin_cases k
  · change ‖1 + Complex.I * (x : ℂ)‖ ≤ 2
    calc ‖1 + Complex.I * (x : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (x : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by simp [abs_of_nonneg h0]; linarith
  · change ‖(x : ℂ) ^ 2 + Complex.I‖ ≤ 2
    calc ‖(x : ℂ) ^ 2 + Complex.I‖ ≤ ‖(x : ℂ) ^ 2‖ + ‖Complex.I‖ := norm_add_le _ _
      _ ≤ 2 := by simp; nlinarith
  · change ‖(x : ℂ) ^ 2‖ ≤ 2
    simp; nlinarith

theorem hasSum_parab {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun m => parabPair.moment m * t ^ m)
      ((fun _ => (0 : ℂ)) t + ∑ k, momGen (φPb k) (ρPb k) ((fun _ => (0 : ℝ)) k)
        ((fun _ => (1 : ℝ)) k) t) := by
  have hk : ∀ k, HasSum (fun m : ℕ => t ^ m * ∫ x in (0 : ℝ)..1, φPb k (x : ℂ) ^ m * ρPb k (x : ℂ))
      (momGen (φPb k) (ρPb k) 0 1 t) := fun k =>
    hasSum_momGen zero_le_one ((arcData_parab k).continuousOn_φ le_rfl le_rfl)
      ((arcData_parab k).continuousOn_ρ le_rfl le_rfl) (norm_φPb_le k) (by linarith)
  have h3 := hasSum_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hk k
  simp only [zero_add]
  refine h3.congr_fun fun m => ?_
  rw [parabPair_moment, parab_moment_eq, Fin.sum_univ_three]
  change _ = t ^ m * (∫ x in (0 : ℝ)..1, (1 + Complex.I * (x : ℂ)) ^ m * 1) +
    t ^ m * (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ 2 + Complex.I) ^ m * (2 * Complex.I * (x : ℂ) ^ 2)) +
    t ^ m * (∫ x in (0 : ℝ)..1, ((x : ℂ) ^ 2) ^ m * (-(2 * Complex.I * (x : ℂ) ^ 2)))
  ring

/-- **`ArcPerDecomp` for the non-planar complex observable `x² + i y` on `[0,1]²`** (image the
full square, non-constant area density `1/(2√(Re u))`). -/
theorem arcPerDecomp_parab :
    ∃ 𝒟 : PerDatum, ArcPerDecomp parabPair.moment 𝒟 (1 / 2) φPb ρPb (fun _ => 0) (fun _ => 1)
      (fun _ => 0) ∅ :=
  arcPerDecomp_of_arcs (p := fun k => toC (qPb k)) (by norm_num) arcData_parab
    (fun k => toC_ne_zero (qPb_ne_zero k)) (fun k => qpoly2_toC _) crit_parab Set.finite_empty
    (fun _ _ => analyticAt_const) fun t ht => hasSum_parab ht

end SemialgMoments.ArithVar.ArcPer
