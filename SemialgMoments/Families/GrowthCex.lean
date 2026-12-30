module

public import SemialgMoments.Families.RayCube

/-!
# Guard: `GrowthHyp` (the explicit-lift growth bound) fails in general

`cexDatum`: `q = 1`, `k = 1`, `Y = {w (z₀ - z₁ - 5) = 1} ⊂ ℂ³`, `h = 1`, `U = z₀`,
`σ(x) = (x₀, x₁, 1/(x₀ - x₁ - 5))`. The explicit étale-chart lift of `∂/∂u` is
`ξ = (1, 0, -w²)` (off the faces `z₀ ∈ {0, 1}`), and on the fibre `U = s` the points
`(s, s - 5 - 1/w, w)`, `w → ∞`, have `‖ξ‖ ≥ |w|²` while `‖y‖ = O(|w|)`.

**`not_growthHyp_cex : ¬ GrowthHyp cexDatum`** and hence `¬ MalgrangeHyp cexDatum`.

The fibration is locally trivial off `{0, 1, 5, 6}`, and a cut-off lift with `ξ_{z₁} ≈ 1` near
`z₁ = z₀ - 5` has linear growth. So `CtrlLiftHyp` (any lift) is the right target, not the
explicit-lift `GrowthHyp`/`MalgrangeHyp`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Matrix ComplexConjugate MvPolynomial Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum ExplLift

/-- The defining equation `w ((z₀ - z₁)² + 1) - 1`. -/
def cexEq : MvPolynomial (Fin (1 + 1 + 1)) ℂ := X 2 * ((X 0 - X 1) ^ 2 + 1) - 1

/-- The same over `ℤ`. -/
def cexEqZ : MvPolynomial (Fin (1 + 1 + 1)) ℤ := X 2 * ((X 0 - X 1) ^ 2 + 1) - 1

theorem cexEq_eq_map : cexEq = MvPolynomial.map (Int.castRingHom ℂ) cexEqZ := by
  simp [cexEq, cexEqZ]

theorem qbar_coeff_int {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) :
    (MvPolynomial.map (Int.castRingHom ℂ) P).coeff d ∈ KZ.Qbar := by
  simp only [MvPolynomial.coeff_map, eq_intCast]
  exact intCast_mem _ _

theorem eval_cexEq (y : Fin (1 + 1 + 1) → ℂ) :
    MvPolynomial.eval y cexEq = y 2 * ((y 0 - y 1) ^ 2 + 1) - 1 := by
  simp [cexEq]

theorem eval_pderiv_w (y : Fin (1 + 1 + 1) → ℂ) :
    MvPolynomial.eval y (MvPolynomial.pderiv (Fin.natAdd (1 + 1) (0 : Fin 1)) cexEq) =
      (y 0 - y 1) ^ 2 + 1 := by
  simp [cexEq, Pi.single_apply]

theorem eval_pderiv_z0 (y : Fin (1 + 1 + 1) → ℂ) :
    MvPolynomial.eval y (MvPolynomial.pderiv (Fin.castAdd 1 (0 : Fin (1 + 1))) cexEq) =
      y 2 * (2 * (y 0 - y 1)) := by
  simp [cexEq, Pi.single_apply]

theorem cex_den_pos (x : Fin (1 + 1) → ℝ) : (0 : ℝ) < (x 0 - x 1) ^ 2 + 1 := by positivity

theorem cex_den_ne (x : Fin (1 + 1) → ℝ) : ((x 0 : ℂ) - (x 1 : ℂ)) ^ 2 + 1 ≠ 0 := by
  have : ((x 0 : ℂ) - (x 1 : ℂ)) ^ 2 + 1 = (((x 0 - x 1) ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact_mod_cast (cex_den_pos x).ne'

/-- The counterexample datum. -/
abbrev cexDatum : CubeDatum where
  q := 1
  k := 1
  eqs := fun _ => cexEq
  h := 1
  U := X 0
  b := 1
  etale := fun y hy _ => by
    have h := hy 0
    rw [eval_cexEq] at h
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply]
    rw [show (default : Fin 1) = 0 from rfl, eval_pderiv_w]
    intro h0
    rw [h0, mul_zero, zero_sub] at h
    exact one_ne_zero (neg_eq_zero.1 h)
  σ := fun x => ![(x 0 : ℂ), (x 1 : ℂ), ((((x 0 - x 1) ^ 2 + 1)⁻¹ : ℝ) : ℂ)]
  σ_smooth := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (1 + 1) → ℝ => ((x 0 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin (1 + 1)))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (1 + 1) → ℝ => ((x 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin (1 + 1)))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (1 + 1) → ℝ =>
        ((((x 0 - x 1) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
      refine Complex.ofRealCLM.contDiff.comp (ContDiff.inv ?_ fun x => (cex_den_pos x).ne')
      exact (((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).sub
        (contDiff_apply ℝ ℝ (1 : Fin (1 + 1)))).pow 2).add contDiff_const
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  σ_mem := fun x _ => ⟨fun _ => by
    rw [eval_cexEq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have := cex_den_ne x
    push_cast
    field_simp
    ring, by simp⟩
  σ_z := fun x _ i => by
    fin_cases i <;> rfl

theorem cexDatum_alg : CubeDatum.Alg (cexDatum) where
  qbar_eqs := fun _ d => by dsimp only [cexDatum]; rw [cexEq_eq_map]; exact qbar_coeff_int _ d
  qbar_h := fun d => by
    dsimp only [cexDatum]
    have : (1 : MvPolynomial (Fin (1 + 1 + 1)) ℂ) = MvPolynomial.map (Int.castRingHom ℂ) 1 := by
      simp
    rw [this]; exact qbar_coeff_int _ d
  qbar_U := fun d => by
    dsimp only [cexDatum]
    have : (X 0 : MvPolynomial (Fin (1 + 1 + 1)) ℂ) = MvPolynomial.map (Int.castRingHom ℂ) (X 0) := by
      simp
    rw [this]; exact qbar_coeff_int _ d
  qbar_b := fun d => by
    dsimp only [cexDatum]
    have : (1 : MvPolynomial (Fin (1 + 1 + 1)) ℂ) = MvPolynomial.map (Int.castRingHom ℂ) 1 := by
      simp
    rw [this]; exact qbar_coeff_int _ d


/-! ## The explicit lift on the test points -/

/-- The test point `(s, s - p, (p² + 1)⁻¹)` of `Y`. -/
def cexPt (s p : ℂ) : Fin cexDatum.N → ℂ := ![s, s - p, (p ^ 2 + 1)⁻¹]

theorem cexPt_mem {s p : ℂ} (hp : p ^ 2 + 1 ≠ 0) : cexPt s p ∈ cexDatum.Y := by
  refine ⟨fun _ => ?_, by simp [cexDatum]⟩
  show MvPolynomial.eval (cexPt s p) cexEq = 0
  rw [eval_cexEq]
  simp only [cexPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_sub_cancel]
  field_simp
  ring

theorem cexPt_U (s p : ℂ) : MvPolynomial.eval (cexPt s p) cexDatum.U = s := by
  simp [cexDatum, cexPt]

theorem cex_dJ {s p : ℂ} : dJ cexDatum (cexPt s p) = p ^ 2 + 1 := by
  rw [dJ, Matrix.det_unique]
  show MvPolynomial.eval (cexPt s p)
    (MvPolynomial.pderiv (Fin.natAdd (1 + 1) (0 : Fin 1)) cexEq) = _
  rw [eval_pderiv_w]
  simp [cexPt]

theorem cex_grad (s p : ℂ) (m : Fin (1 + 1)) :
    grad cexDatum (cexPt s p) m = if m = 0 then 1 else 0 := by
  simp only [grad]
  have h2 : MvPolynomial.pderiv (wi cexDatum (0 : Fin 1)) cexDatum.U = 0 := by
    simp [cexDatum, wi, Pi.single_apply]
  rw [Fin.sum_univ_one, show (0 : Fin 1) = 0 from rfl, h2]
  fin_cases m <;> simp [cexDatum, zi, Pi.single_apply]

theorem cex_Mz00 {s p : ℂ} (hp : p ^ 2 + 1 ≠ 0) :
    Mz cexDatum (cexPt s p) 0 0 = 2 * p * ((p ^ 2 + 1)⁻¹) ^ 2 := by
  simp only [Mz, Matrix.of_apply, cex_dJ, QP]
  rw [Matrix.adjugate_fin_one, Matrix.one_mul]
  show (p ^ 2 + 1)⁻¹ * MvPolynomial.eval (cexPt s p)
    (MvPolynomial.pderiv (Fin.castAdd 1 (0 : Fin (1 + 1))) cexEq) = _
  rw [eval_pderiv_z0]
  simp only [cexPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_sub_cancel]
  ring

theorem cex_wt0 (s p : ℂ) : wt cexDatum (cexPt s p) 0 = s * (s - 1) := by
  simp [wt, CubeDatum.z, cexPt]

theorem cex_Φ (s p : ℂ) : Φ cexDatum (cexPt s p) = ‖s * (s - 1)‖ ^ 2 := by
  simp only [Φ, Fin.sum_univ_two, cex_grad]
  simp [cex_wt0]

theorem cex_ξ_w {s p : ℂ} (hp : p ^ 2 + 1 ≠ 0) (hs : s * (s - 1) ≠ 0) :
    ξ cexDatum (cexPt s p) (Fin.natAdd (cexDatum.q + 1) 0) = -(2 * p * ((p ^ 2 + 1)⁻¹) ^ 2) := by
  simp only [ξ, liftv, Fin.append_right, Pi.neg_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hb1 : bco cexDatum 1 (cexPt s p) = 0 := by simp [bco, cex_grad]
  have hb0 : wt cexDatum (cexPt s p) 0 * bco cexDatum 0 (cexPt s p) = 1 := by
    simp only [bco, cex_grad, cex_Φ, cex_wt0, ite_true, mul_one]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_div_assoc', div_self (by
      exact mul_ne_zero hs ((map_ne_zero _).2 hs))]
  have hsum : ∀ (f : Fin (1 + 1) → ℂ), ∑ x, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [hsum, hb1, mul_zero, mul_zero, add_zero, hb0, mul_one, cex_Mz00 hp]

/-! ## The refutation -/

theorem cex_norm_le {s p : ℂ} (hp1 : ‖p‖ ≤ 1) {T : ℝ} (hT : ‖(p ^ 2 + 1)⁻¹‖ = T) :
    ‖cexPt s p‖ ≤ ‖s‖ + 1 + T := by
  have hT0 : 0 ≤ T := hT ▸ norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · show ‖s‖ ≤ _; linarith
  · show ‖s - p‖ ≤ _; linarith [norm_sub_le s p]
  · show ‖(p ^ 2 + 1)⁻¹‖ ≤ _; linarith [norm_nonneg s]

/-- **`GrowthHyp` fails for `cexDatum`.** -/
theorem not_growthHyp_cex : ¬ GrowthHyp cexDatum := by
  rintro ⟨E, hE, hG⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ∉ E ∪ {0, 1} :=
    (hE.union (Set.toFinite {(0 : ℂ), 1})).exists_notMem
  have hsE : s ∉ E := fun h => hs (Or.inl h)
  have hs0 : s * (s - 1) ≠ 0 := mul_ne_zero (fun h => hs (Or.inr (by simp [h])))
    (sub_ne_zero.2 fun h => hs (Or.inr (by simp [h])))
  obtain ⟨r, hr, C, hC⟩ := hG s hsE
  set T : ℝ := |C| * (3 + ‖s‖) + |C| + 2 with hTdef
  have hT2 : 2 ≤ T := by have := abs_nonneg C; have := norm_nonneg s; nlinarith
  set t : ℝ := T⁻¹ with htdef
  have ht0 : 0 < t := inv_pos.2 (by linarith)
  have ht1 : t ≤ 1 / 2 := by rw [htdef]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  set p : ℂ := Complex.I * (Real.sqrt (1 - t) : ℂ) with hpdef
  have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hp2 : p ^ 2 + 1 = (t : ℂ) := by
    rw [hpdef, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hsq]; push_cast; ring
  have hpne : p ^ 2 + 1 ≠ 0 := by rw [hp2]; exact_mod_cast ht0.ne'
  have hpn : ‖p‖ = Real.sqrt (1 - t) := by
    rw [hpdef, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp1 : ‖p‖ ≤ 1 := by
    rw [hpn, Real.sqrt_le_one]; linarith
  have hph : (1 : ℝ) / 2 ≤ ‖p‖ := by
    rw [hpn, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hwT : ‖(p ^ 2 + 1)⁻¹‖ = T := by
    rw [hp2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, htdef, inv_inv]
  set y := cexPt s p
  have hy := cexPt_mem (s := s) hpne
  have hU : dist (MvPolynomial.eval y cexDatum.U) s ≤ 3 * r := by
    rw [cexPt_U, dist_self]; positivity
  have hΦ : Φ cexDatum y ≠ 0 := by
    rw [cex_Φ]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hs0)
  have key := hC y hy hU hΦ
  have hh : MvPolynomial.eval y cexDatum.h = 1 := by simp [cexDatum]
  rw [hh, inv_one, norm_one] at key
  have hξ : T ^ 2 ≤ ‖ξ cexDatum y‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ (Fin.natAdd (cexDatum.q + 1) 0))
    rw [cex_ξ_w hpne hs0, norm_neg, norm_mul, norm_mul, norm_pow, hwT]
    simp only [Complex.norm_ofNat]
    nlinarith [sq_nonneg T]
  have hy' := cex_norm_le (s := s) hp1 hwT
  have h2 : 0 ≤ (1 : ℝ) ^ 2 * ‖LerayCalc.polyD cexDatum.h y (ξ cexDatum y)‖ := by positivity
  have hC' : C * (1 + ‖y‖ + 1) ≤ |C| * (3 + ‖s‖ + T) := by
    calc C * (1 + ‖y‖ + 1) ≤ |C| * (1 + ‖y‖ + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (3 + ‖s‖ + T) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have : T ^ 2 ≤ |C| * (3 + ‖s‖ + T) := by linarith
  have hA : 0 ≤ |C| * (3 + ‖s‖) := by positivity
  have hTT : T ^ 2 = T * (|C| * (3 + ‖s‖)) + T * |C| + 2 * T := by
    rw [sq]; nth_rewrite 2 [hTdef]; ring
  have h1 : |C| * (3 + ‖s‖) ≤ T * (|C| * (3 + ‖s‖)) :=
    le_mul_of_one_le_left hA (by linarith)
  have h3 : |C| * (3 + ‖s‖ + T) = |C| * (3 + ‖s‖) + T * |C| := by ring
  linarith

/-- Hence `MalgrangeHyp` (non-degeneracy plus the same growth bound) fails too. -/
theorem not_malgrangeHyp_cex : ¬ MalgrangeHyp cexDatum := fun ⟨E, hE, hM⟩ =>
  not_growthHyp_cex ⟨E, hE, fun s₀ hs₀ => by
    obtain ⟨r, hr, C, hC⟩ := hM s₀ hs₀
    exact ⟨r, hr, C, fun y hy hd _ => (hC y hy hd).2⟩⟩

end SemialgMoments.ArithVar.VarN
