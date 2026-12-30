module

public import SemialgMoments.Families.DiagPres

/-!
# Lemma diagpres for every admissible radius

`diag_moment` proves `(2πi)^n a_{(m,…,m)} = Σ_ε ∫ f_ε^m b_ε` for `ρ` small. Here it is proved for
every `ρ > 0` such that the denominator has no zero on the closed polydisc of radius `ρ`
(`diag_moment_gen`): the right side is holomorphic in a complex radius on a disc avoiding `0` and
the zeros of `Q`, and agrees with the constant left side for small real radii.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex MeasureTheory Metric

namespace SemialgMoments.DiagPres

variable {n : ℕ}

/-- **Holomorphic parameter integrals over the cube.** -/
theorem analyticAt_cube_param {φ : ℂ → (Fin n → ℝ) → ℂ} {r₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn (fun p : ℂ × (Fin n → ℝ) => φ p.1 p.2)
      (closedBall r₀ δ ×ˢ Icc (0 : Fin n → ℝ) 1))
    (hd : ∀ t ∈ Icc (0 : Fin n → ℝ) 1, DifferentiableOn ℂ (fun r => φ r t) (ball r₀ δ)) :
    AnalyticAt ℂ (fun r => ∫ t in Icc (0 : Fin n → ℝ) 1, φ r t) r₀ := by
  set μ := (volume : Measure (Fin n → ℝ)).restrict (Icc 0 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall r₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hδ4 : 0 < δ / 4 := by positivity
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ball_mem_nhds r₀ (half_pos hδ)] with r₁ hr₁
  have hr₁' : dist r₁ r₀ < δ / 2 := hr₁
  have hsub : ∀ x ∈ ball r₁ (δ / 4), closedBall x (δ / 4) ⊆ ball r₀ δ := by
    intro x hx z hz
    have h1 : dist x r₁ < δ / 4 := hx
    have h2 : dist z x ≤ δ / 4 := hz
    have := dist_triangle4 z x r₁ r₀
    show dist z r₀ < δ
    linarith
  have hdiffAt : ∀ t ∈ Icc (0 : Fin n → ℝ) 1, ∀ x ∈ ball r₁ (δ / 4),
      HasDerivAt (fun r => φ r t) (deriv (fun r => φ r t) x) x := by
    intro t ht x hx
    have hxb : x ∈ ball r₀ δ := hsub x hx (mem_closedBall_self hδ4.le)
    exact ((hd t ht).differentiableAt (isOpen_ball.mem_nhds hxb)).hasDerivAt
  have hbound : ∀ t ∈ Icc (0 : Fin n → ℝ) 1, ∀ x ∈ ball r₁ (δ / 4),
      ‖deriv (fun r => φ r t) x‖ ≤ M / (δ / 4) := by
    intro t ht x hx
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ4 ?_ fun z hz => ?_
    · refine ⟨(hd t ht).mono fun z hz => hsub x hx (ball_subset_closedBall hz), ?_⟩
      rw [closure_ball x hδ4.ne']
      exact (hd t ht).continuousOn.mono (hsub x hx)
    · have hz' : z ∈ closedBall r₀ δ :=
        ball_subset_closedBall (hsub x hx (sphere_subset_closedBall hz))
      exact hM (z, t) ⟨hz', ht⟩
  have hball : ball r₁ (δ / 4) ∈ 𝓝 r₁ := ball_mem_nhds _ hδ4
  have hcontt : ∀ x ∈ closedBall r₀ δ, ContinuousOn (fun t => φ x t) (Icc 0 1) := fun x hx =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hr₁b : r₁ ∈ closedBall r₀ δ := by
    rw [mem_closedBall]; linarith
  have hF'meas : AEStronglyMeasurable (fun t => deriv (fun r => φ r t) r₁) μ := by
    set u : ℕ → ℂ := fun n => r₁ + ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ) with hu
    have hun : ∀ n, u n ∈ closedBall r₀ δ := by
      intro n
      have hn : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
      have hle : δ / (8 * ((n : ℝ) + 1)) ≤ δ / 8 := by
        apply div_le_div_of_nonneg_left hδ.le (by norm_num)
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      rw [mem_closedBall, hu, dist_eq_norm, add_sub_right_comm]
      calc ‖r₁ - r₀ + ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ)‖
          ≤ ‖r₁ - r₀‖ + ‖((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ δ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [← dist_eq_norm]; linarith
    have hune : ∀ n, u n ≠ r₁ := by
      intro n h
      have : ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
        have := congrArg (· - r₁) h; simpa [hu] using this
      have hpos : (0 : ℝ) < δ / (8 * ((n : ℝ) + 1)) := by positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.1 this)
    have hut : Tendsto u atTop (𝓝[≠] r₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hune)
      have h0 : Tendsto (fun n : ℕ => δ / (8 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => (8 * ((n : ℝ) + 1))) atTop atTop := by
          refine Tendsto.const_mul_atTop (by norm_num) ?_
          exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        exact this.const_div_atTop δ
      have := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [hu] using (tendsto_const_nhds (x := r₁)).add this
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => slope (fun r => φ r t) r₁ (u n)) (fun n => ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      simp only [slope_def_field]
      exact ContinuousOn.div_const ((hcontt _ (hun n)).sub (hcontt _ hr₁b)) _
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
      exact (hasDerivAt_iff_tendsto_slope.1 (hdiffAt t ht r₁ (mem_ball_self hδ4))).comp hut
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := φ) (F' := fun x t => deriv (fun r => φ r t) x)
    (x₀ := r₁) (bound := fun _ => M / (δ / 4)) hball
    (Filter.mem_of_superset hball fun x hx => by
      refine ContinuousOn.aestronglyMeasurable (hcontt x ?_) measurableSet_Icc
      exact ball_subset_closedBall (hsub x hx (mem_closedBall_self hδ4.le)))
    ((hcontt r₁ hr₁b).integrableOn_compact isCompact_Icc) hF'meas
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht x hx => hbound t ht x hx))
    (integrable_const _)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht x hx => hdiffAt t ht x hx))
  exact key.2.differentiableAt

/-- Polynomials restricted to complex lines through `0` are entire. -/
theorem differentiable_eval_line (P : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) :
    Differentiable ℂ fun z : ℂ => MvPolynomial.eval (fun i => z * c i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    intro z
    simp only [map_add]
    exact (hp z).add (hq z)
  | mul_X p i hp =>
    intro z
    simp only [map_mul, MvPolynomial.eval_X]
    exact (hp z).mul (differentiableAt_id.mul_const (c i))


/-- The integrand `f_ε(v)^m b_ε(v)` at a complex radius. -/
def gE (P Q : MvPolynomial (Fin n) ℂ) (m : ℕ) (ε : Fin n → Bool) (z : ℂ) (v : Fin n → ℝ) : ℂ :=
  fE z ε v ^ m * bE P Q z ε v

theorem continuous_pt₂ (ε : Fin n → Bool) :
    Continuous fun p : ℂ × (Fin n → ℝ) => pt p.1 ε p.2 :=
  continuous_pi fun i => (continuous_fst.mul continuous_const).mul
    (continuous_cH.comp ((continuous_apply i).comp continuous_snd))

theorem norm_pt_c {z : ℂ} (ε : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n) :
    ‖pt z ε v i‖ = ‖z‖ := by
  simp [pt, norm_mul, norm_sgn, norm_cH]

/-- **Lemma diagpres**, the identity `(2πi)^n a_{(m,…,m)} = Σ_ε ∫ f_ε^m b_ε` for every `ρ > 0`
such that `Q` has no zero on the closed polydisc of radius `ρ`. -/
theorem diag_moment_gen (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hQρ : ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ ≤ ρ) → MvPolynomial.eval x Q ≠ 0)
    (m : ℕ) :
    ∑ ε : Fin n → Bool, ∫ v in Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε v ^ m * bE P Q ρ ε v =
      (2 * (Real.pi : ℂ) * I) ^ n *
        MvPowerSeries.coeff (dg m) ((P : MvPowerSeries (Fin n) ℂ) *
          (Q : MvPowerSeries (Fin n) ℂ)⁻¹) := by
  classical
  set A := (2 * (Real.pi : ℂ) * I) ^ n * MvPowerSeries.coeff (dg m)
    ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹) with hA
  -- a slightly larger polydisc without zeros of `Q`
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : Fin n → ℂ) ρ).exists_thickening_subset_open
    (isOpen_ne_fun (MvPolynomial.continuous_eval Q) continuous_const)
    (fun x hx => hQρ x fun i => (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx))
  rw [thickening_closedBall hδ hρ.le] at hthick
  have hQ' : ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ < δ + ρ) → MvPolynomial.eval x Q ≠ 0 := fun x hx =>
    hthick (mem_ball_zero_iff.2 ((pi_norm_lt_iff (by positivity)).2 hx))
  set I0 : ℂ → ℂ := fun z => ∑ ε : Fin n → Bool, ∫ v in Icc (0 : Fin n → ℝ) 1, gE P Q m ε z v
    with hI0
  -- small radii
  set K := max 1 (ThmE.Analytic.l1 (1 - Q)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  set ρ₀ := 1 / K with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  have hsmall : ∀ r : ℝ, 0 < r → r < ρ₀ → I0 (r : ℂ) = A := fun r hr hrK =>
    diag_moment P Q hQ hr (by rw [hρ₀def, lt_div_iff₀ (by positivity)] at hrK; linarith) m
  set s := min ρ ρ₀ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsρ : s < ρ := by have := min_le_left ρ ρ₀; rw [hs]; linarith
  have hsρ₀ : s < ρ₀ := by have := min_le_right ρ ρ₀; rw [hs]; linarith
  set η := min (s / 2) (δ / 2) with hη
  have hη0 : 0 < η := by positivity
  set c : ℝ := (s + ρ) / 2 with hcdef
  set R : ℝ := (ρ - s) / 2 + η with hRdef
  have hη1 : η ≤ s / 2 := min_le_left _ _
  have hη2 : η ≤ δ / 2 := min_le_right _ _
  have hc0 : 0 < c := by rw [hcdef]; linarith
  set B : Set ℂ := ball (c : ℂ) R
  have hB : ∀ z ∈ B, 0 < ‖z‖ ∧ ‖z‖ < δ + ρ := by
    intro z hz
    have hz' : ‖z - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
    have hc : ‖(c : ℂ)‖ = c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 := norm_sub_norm_le (c : ℂ) z
    have h2 := norm_sub_norm_le z (c : ℂ)
    rw [norm_sub_rev] at h1
    rw [hc] at h1 h2
    constructor
    · linarith
    · linarith
  -- the integrand is analytic on `B`
  have hpt : ∀ ε v z, z ∈ B → MvPolynomial.eval (pt z ε v) Q ≠ 0 := fun ε v z hz =>
    hQ' _ fun i => by rw [norm_pt_c]; exact (hB z hz).2
  have hz0 : ∀ z ∈ B, z ≠ 0 := fun z hz h => by have := (hB z hz).1; rw [h, norm_zero] at this; linarith
  have hana : AnalyticOnNhd ℂ I0 B := by
    intro z₀ hz₀
    obtain ⟨δ', hδ', hδ'B⟩ := Metric.isOpen_iff.1 isOpen_ball z₀ hz₀
    have hcl : closedBall z₀ (δ' / 2) ⊆ B := (closedBall_subset_ball (by linarith)).trans hδ'B
    have hsum := Finset.analyticAt_sum (𝕜 := ℂ) (c := z₀)
      (f := fun ε z => ∫ v in Icc (0 : Fin n → ℝ) 1, gE P Q m ε z v) Finset.univ
      (fun ε _ => ?_)
    · convert hsum using 1
      funext z
      simp [hI0, Finset.sum_apply]
    refine analyticAt_cube_param (half_pos hδ') ?_ fun v _ => ?_
    · intro p hp
      have hpB : p.1 ∈ B := hcl hp.1
      refine ContinuousAt.continuousWithinAt ?_
      have hptc := continuous_pt₂ (n := n) ε
      have hne : ∀ i, pt p.1 ε p.2 i ≠ 0 := fun i => pt_ne (hz0 _ hpB) ε p.2 i
      unfold gE fE bE jP
      refine ContinuousAt.mul (ContinuousAt.pow (tendsto_finsetProd Finset.univ fun i _ =>
        (((continuous_apply i).comp hptc).continuousAt).inv₀ (hne i)) m) ?_
      · refine ContinuousAt.mul ?_ (continuous_finsetProd _ fun i _ =>
          continuous_jH.comp ((continuous_apply i).comp continuous_snd)).continuousAt
        exact (((MvPolynomial.continuous_eval P).comp hptc).continuousAt).div
          (((MvPolynomial.continuous_eval Q).comp hptc).continuousAt) (hpt ε p.2 p.1 hpB)
    · intro z hz
      have hzB : z ∈ B := hcl (ball_subset_closedBall hz)
      have hline : ∀ (F : MvPolynomial (Fin n) ℂ), DifferentiableAt ℂ
          (fun w : ℂ => MvPolynomial.eval (pt w ε v) F) z := fun F => by
        have e : (fun w : ℂ => MvPolynomial.eval (pt w ε v) F) =
            fun w => MvPolynomial.eval (fun i => w * (sgn (ε i) * cH (v i))) F := by
          funext w
          have : pt w ε v = fun i => w * (sgn (ε i) * cH (v i)) := by funext i; simp [pt, mul_assoc]
          rw [this]
        rw [e]
        exact differentiable_eval_line F (fun i => sgn (ε i) * cH (v i)) z
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold gE fE bE
      have hprod : DifferentiableAt ℂ (fun r : ℂ => ∏ i, (pt r ε v i)⁻¹) z := by
        have := DifferentiableAt.finsetProd (u := Finset.univ) (x := z)
          (f := fun i (r : ℂ) => (pt r ε v i)⁻¹) fun i _ =>
            DifferentiableAt.inv ((differentiableAt_id.mul_const _).mul_const _)
              (pt_ne (hz0 z hzB) ε v i)
        convert this using 1
        funext r; simp [Finset.prod_apply]
      exact DifferentiableAt.mul (hprod.pow m)
        (((hline P).div (hline Q) (hpt ε v z hzB)).mul_const _)
  -- the identity theorem
  have hsB : (s : ℂ) ∈ B := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by rw [hcdef]; linarith)]
    rw [hcdef, hRdef]; linarith
  have hρB : (ρ : ℂ) ∈ B := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by rw [hcdef]; linarith)]
    rw [hcdef, hRdef]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (s : ℂ), I0 z = A := by
    set u : ℕ → ℝ := fun k => s + s / (4 * ((k : ℝ) + 1)) with hu
    have hu0 : ∀ k, 0 < u k := fun k => by positivity
    have hs2 : 2 * s ≤ ρ₀ := by have := min_le_right ρ ρ₀; rw [hs]; linarith
    have hu1 : ∀ k, u k < ρ₀ := fun k => by
      have : s / (4 * ((k : ℝ) + 1)) ≤ s / 4 := div_le_div_of_nonneg_left hs0.le (by norm_num)
        (by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith)
      simp only [hu]; nlinarith
    have hut : Tendsto (fun k => (u k : ℂ)) atTop (𝓝[≠] (s : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k h => ?_)
      · have h0 : Tendsto (fun k : ℕ => s / (4 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
          have : Tendsto (fun k : ℕ => (4 * ((k : ℝ) + 1))) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num)
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          exact this.const_div_atTop s
        have h2 : Tendsto (fun k : ℕ => s + s / (4 * ((k : ℝ) + 1))) atTop (𝓝 s) := by
          simpa using (tendsto_const_nhds (x := s)).add h0
        exact (Complex.continuous_ofReal.tendsto s).comp h2
      · have : u k = s := Complex.ofReal_injective h
        have hp : 0 < s / (4 * ((k : ℝ) + 1)) := by positivity
        simp only [hu] at this; linarith
    exact hut.frequently (Frequently.of_forall fun k => hsmall (u k) (hu0 k) (hu1 k))
  have heq := hana.eqOn_of_preconnected_of_frequently_eq (g := fun _ => A) analyticOnNhd_const
    (convex_ball _ _).isPreconnected hsB hfreq
  exact heq hρB


/-! ### `D_R ∈ 𝖣₀` and the series identity -/

/-- The class `𝖣₀`: series with algebraic coefficients `a_m` such that `(π^d a_m)` has a
presentation of dimension at most `d`, for some `d`. -/
def InD0 (a : ℕ → ℂ) : Prop :=
  (∀ m, IsAlgebraic ℚ (a m)) ∧ ∃ d : ℕ, ArithVar.HasPres d fun m => (Real.pi : ℂ) ^ d * a m

theorem hasPres_const_mul {d : ℕ} {M : ℕ → ℂ} {c : ℂ} (hc : IsAlgebraic ℚ c)
    (h : ArithVar.HasPres d M) : ArithVar.HasPres d fun m => c * M m := by
  obtain ⟨P, hN, hM⟩ := h
  refine ⟨{ r := P.r, N := P.N, f := P.f, g := fun i x => c * P.g i x, semialg_f := P.semialg_f
            semialg_g := fun i => semialgFun_iff.2 (by
              have h1 := semialgFun_iff.1 (P.semialg_g i)
              have h2 := sa_const (X := Fin (P.N i) → ℝ) hc
              sadef)
            integrable := fun i m => by
              simpa [mul_left_comm] using (P.integrable i m).const_mul c }, hN, fun m => ?_⟩
  show (∑ i, ∫ x, P.f i x ^ m * (c * P.g i x)) = c * M m
  rw [← hM m]
  simp only [SemialgPair.moment, Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  show P.f i x ^ m * (c * P.g i x) = c * (P.f i x ^ m * P.g i x)
  ring

theorem coeff_inv_alg (Q : MvPolynomial (Fin n) ℂ) (hQ1 : MvPolynomial.constantCoeff Q = 1)
    (hQ : ∀ s, IsAlgebraic ℚ (Q.coeff s)) :
    ∀ d, IsAlgebraic ℚ (MvPowerSeries.coeff d (Q : MvPowerSeries (Fin n) ℂ)⁻¹) := by
  classical
  have hc : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) ℂ) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ1]
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    rw [MvPowerSeries.coeff_inv, hc, inv_one]
    split_ifs
    · exact isAlgebraic_one
    · refine (Subalgebra.mul_mem _ isAlgebraic_one.neg.isIntegral
        (Subalgebra.sum_mem (integralClosure ℚ ℂ) fun x _ => ?_)).isAlgebraic
      split_ifs with hlt
      · exact Subalgebra.mul_mem _ (by rw [MvPolynomial.coeff_coe]; exact (hQ _).isIntegral)
          (ih _ hlt).isIntegral
      · exact isIntegral_zero

/-- **Lemma diagpres**, last sentence: for algebraic coefficients, `D_R ∈ 𝖣₀`. -/
theorem diag_mem_D0 (P Q : MvPolynomial (Fin n) ℂ) (hQ1 : MvPolynomial.constantCoeff Q = 1)
    (hP : ∀ s, P.coeff s ∈ Problem26.KZ.Qbar) (hQ : ∀ s, Q.coeff s ∈ Problem26.KZ.Qbar) :
    InD0 fun m => PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q) := by
  classical
  have hPa : ∀ s, IsAlgebraic ℚ (P.coeff s) := fun s => mem_algebraicClosure_iff.1 (hP s)
  have hQa : ∀ s, IsAlgebraic ℚ (Q.coeff s) := fun s => mem_algebraicClosure_iff.1 (hQ s)
  refine ⟨fun m => ?_, n, ?_⟩
  · show IsAlgebraic ℚ (PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q))
    rw [ThmE.Concrete.diagSeries, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul]
    refine (Subalgebra.sum_mem (integralClosure ℚ ℂ) fun x _ =>
      Subalgebra.mul_mem _ ?_ (coeff_inv_alg Q hQ1 hQa _).isIntegral).isAlgebraic
    rw [MvPolynomial.coeff_coe]; exact (hPa _).isIntegral
  · have h := hasPres_const_mul (c := ((2 * I) ^ n)⁻¹) ?_ (hasPres_diag P Q hQ1 hP hQ)
    · have e : (fun m => ((2 * I) ^ n)⁻¹ * ((2 * (Real.pi : ℂ) * I) ^ n *
          PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q))) =
          fun m => (Real.pi : ℂ) ^ n * PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q) := by
        funext m
        have hI : (2 * I : ℂ) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero I_ne_zero)
        have e2 : ((2 * I) ^ n)⁻¹ * ((2 * (Real.pi : ℂ) * I) ^ n) = (Real.pi : ℂ) ^ n := by
          rw [show (2 * (Real.pi : ℂ) * I) = (2 * I) * Real.pi by ring, mul_pow (2 * I) (Real.pi : ℂ) n, ← mul_assoc,
            inv_mul_cancel₀ hI, one_mul]
        rw [← mul_assoc, e2]
      rw [e] at h
      exact h
    · have h2 : IsAlgebraic ℚ (2 : ℂ) := by
        have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
        simpa using this
      exact ((h2.mul isAlg_I).pow n).inv

/-- **Lemma diagpres**, eq. (diagformula): `(2πi)^n D_R(t) = Σ_ε ∫ b_ε/(1 - t f_ε)` for
`|t| < ρ^n`, for every admissible `ρ`. -/
theorem diag_formula (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hQρ : ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ ≤ ρ) → MvPolynomial.eval x Q ≠ 0)
    {t : ℂ} (ht : ‖t‖ < ρ ^ n) :
    HasSum (fun m => (2 * (Real.pi : ℂ) * I) ^ n *
        PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q) * t ^ m)
      (∑ ε : Fin n → Bool, ∫ v in Icc (0 : Fin n → ℝ) 1, bE P Q ρ ε v / (1 - t * fE (ρ : ℂ) ε v)) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  set q := ‖t‖ * ρ⁻¹ ^ n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact ht
  have hQne : ∀ ε v, MvPolynomial.eval (pt (ρ : ℂ) ε v) Q ≠ 0 := fun ε v =>
    hQρ _ fun i => (norm_pt hρ.le ε v i).le
  have hb : ∀ ε, Continuous (bE P Q ρ ε) := fun ε => continuous_bE ε (hQne ε)
  have hterm : ∀ ε, HasSum (fun m => ∫ v in Icc (0 : Fin n → ℝ) 1, t ^ m * (fE (ρ : ℂ) ε v ^ m *
      bE P Q ρ ε v)) (∫ v in Icc (0 : Fin n → ℝ) 1, bE P Q ρ ε v / (1 - t * fE (ρ : ℂ) ε v)) := by
    intro ε
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hb ε).continuousOn
    refine hasSum_integral_of_dominated_convergence (fun m _ => q ^ m * C)
      (fun m => ((continuous_const.mul (((continuous_fE hρ0 ε).pow m).mul (hb ε)))).aestronglyMeasurable)
      (fun m => ?_) ?_ (integrable_const _) ?_
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun v hv => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_fE hρ.le, ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (hC v hv) (by positivity)
    · exact Eventually.of_forall fun v => (summable_geometric_of_lt_one hq0 hq1).mul_right C
    · refine Eventually.of_forall fun v => ?_
      have hn : ‖t * fE (ρ : ℂ) ε v‖ < 1 := by
        rw [norm_mul, norm_fE hρ.le]; exact hq1
      have := (hasSum_geometric_of_norm_lt_one hn).mul_right (bE P Q ρ ε v)
      convert this using 1
      · funext m; rw [mul_pow]; ring
      · rw [div_eq_mul_inv, mul_comm]
  have hsum := hasSum_sum (s := Finset.univ) fun ε _ => hterm ε
  convert hsum using 1
  funext m
  rw [ThmE.Concrete.diagSeries, PowerSeries.coeff_mk]
  rw [show (Finsupp.equivFunOnFinite.symm fun _ : Fin n => m) = dg m from rfl,
    ← diag_moment_gen P Q hQ hρ hQρ m]
  simp only [Finset.sum_mul, ← integral_mul_const]
  refine Finset.sum_congr rfl fun ε _ => integral_congr_ae (ae_of_all _ fun v => ?_)
  show fE (ρ : ℂ) ε v ^ m * bE P Q ρ ε v * t ^ m = _
  ring

end SemialgMoments.DiagPres

end
