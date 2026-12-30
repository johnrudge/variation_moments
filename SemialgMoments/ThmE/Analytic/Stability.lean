module

public import SemialgMoments.ThmE.Analytic.StabHelp
public import SemialgMoments.ThmE.Analytic.OperatorPoly
public import SemialgMoments.ThmE.Analytic.NilsExt

/-!
# The stability step of Lemma special

`ode_of_rel`: a relation `∑_{k ≤ ℓ} P_k · dt k f = 0` of power series gives, near a point where
`P_ℓ ≠ 0` inside the disc of convergence, the linear equation
`f^{(ℓ)} = ∑_{k < ℓ} (-P_k/P_ℓ) f^{(k)}`; hence `f` continues off the zeros of `P_ℓ`
(`cont_of_rel`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-- The coefficients of the companion equation. -/
def odeCoef {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℂ) (k : Fin ℓ) (w : ℂ) : ℂ :=
  -(P k.castSucc).eval w / (P (Fin.last ℓ)).eval w

theorem odeCoef_diff {ℓ : ℕ} (P : Fin (ℓ + 1) → Polynomial ℂ) (k : Fin ℓ) {U : Set ℂ}
    (hU : ∀ w ∈ U, (P (Fin.last ℓ)).eval w ≠ 0) : DifferentiableOn ℂ (odeCoef P k) U :=
  fun w hw => (((P k.castSucc).differentiable w).neg.div ((P (Fin.last ℓ)).differentiable w)
    (hU w hw)).differentiableWithinAt

/-- **From a relation of series to a linear differential equation.** -/
theorem ode_of_rel {C R : ℝ} {f : ℂ⟦X⟧} (hf : GBnd C R f) (hR : 0 ≤ R) {ℓ : ℕ}
    (P : Fin (ℓ + 1) → Polynomial ℂ) (hrel : ∑ k, (P k : ℂ⟦X⟧) * dt k f = 0) {t₁ : ℂ}
    (ht₁ : ‖t₁‖ * (2 ^ (ℓ + 1) * R) < 1) (hQ : (P (Fin.last ℓ)).eval t₁ ≠ 0) :
    AnalyticAt ℂ (eval f) t₁ ∧ ∀ᶠ w in 𝓝 t₁,
      iteratedDeriv ℓ (eval f) w = ∑ k : Fin ℓ, odeCoef P k w * iteratedDeriv k (eval f) w := by
  have hopen : IsOpen {w : ℂ | ‖w‖ * (2 ^ (ℓ + 1) * R) < 1} :=
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hQopen : IsOpen {w : ℂ | (P (Fin.last ℓ)).eval w ≠ 0} :=
    isOpen_ne_fun (P (Fin.last ℓ)).continuous continuous_const
  constructor
  · -- a radius between `‖t₁‖` and `1/R`
    obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, ‖t₁‖ < ρ ∧ ρ * R < 1 := by
      have h2 : ‖t₁‖ * R * 2 < 1 := by
        have : ‖t₁‖ * R * 2 ≤ ‖t₁‖ * (2 ^ (ℓ + 1) * R) := by
          have h2l : (2 : ℝ) ≤ 2 ^ (ℓ + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : 0 ≤ ‖t₁‖ * R := by positivity
          nlinarith [norm_nonneg t₁]
        linarith
      refine ⟨‖t₁‖ + (1 - ‖t₁‖ * R) / (2 * (R + 1)), ?_, ?_⟩
      · have : 0 < (1 - ‖t₁‖ * R) / (2 * (R + 1)) := by
          apply div_pos <;> nlinarith [norm_nonneg t₁]
        linarith
      · have h0 : (1 - ‖t₁‖ * R) / (2 * (R + 1)) * R ≤ (1 - ‖t₁‖ * R) / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg t₁]
        nlinarith
    exact analyticOnNhd_eval (hf.absConv (lt_of_le_of_lt (norm_nonneg _) hρ1).le hρ2 hR) t₁
      (mem_ball_zero_iff.2 hρ1)
  filter_upwards [hopen.mem_nhds ht₁, hQopen.mem_nhds hQ] with w hw hQw
  have hw' : ∀ k : Fin (ℓ + 1), ‖w‖ * (2 ^ (k : ℕ) * R) < 1 := fun k => by
    refine lt_of_le_of_lt ?_ hw
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (norm_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  choose Ck hCk using fun k : Fin (ℓ + 1) => GBnd.dt' hR hf k
  have habs : ∀ k : Fin (ℓ + 1), AbsConv (dt k f) ‖w‖ := fun k =>
    (hCk k).absConv (norm_nonneg _) (by have := hw' k; linarith [mul_comm ‖w‖ (2 ^ (k:ℕ) * R)])
      (by positivity)
  have habs' : ∀ k ∈ (Finset.univ : Finset (Fin (ℓ + 1))),
      AbsConv ((P k : ℂ⟦X⟧) * dt k f) ‖w‖ :=
    fun k _ => (AbsConv.polynomial (norm_nonneg _) _).mul (norm_nonneg _) (habs k)
  have h0 := congrArg (fun g => eval g w) hrel
  simp only [eval_zero] at h0
  rw [eval_sum (norm_nonneg _) le_rfl _ _ habs'] at h0
  have hterm : ∀ k : Fin (ℓ + 1), eval ((P k : ℂ⟦X⟧) * dt k f) w =
      (P k).eval w * iteratedDeriv k (eval f) w := by
    intro k
    rw [eval_mul (norm_nonneg _) (AbsConv.polynomial (norm_nonneg _) _) (habs k) le_rfl,
      eval_polynomial (norm_nonneg _) _ le_rfl, hf.iteratedDeriv_eval k hR w (hw' k)]
  simp only [hterm] at h0
  rw [Fin.sum_univ_castSucc] at h0
  simp only [Fin.val_castSucc, Fin.val_last] at h0
  have hQw' : (P (Fin.last ℓ)).eval w ≠ 0 := hQw
  field_simp [odeCoef]
  simp only [odeCoef, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hQw']
  have : ∑ x : Fin ℓ, -(P x.castSucc).eval w * iteratedDeriv x (eval f) w =
      -∑ x : Fin ℓ, (P x.castSucc).eval w * iteratedDeriv x (eval f) w := by
    rw [← Finset.sum_neg_distrib]; simp [neg_mul]
  rw [this]
  linear_combination h0

/-- **Continuation off the zeros of the leading coefficient.** -/
theorem cont_of_rel {C R : ℝ} {f : ℂ⟦X⟧} (hf : GBnd C R f) (hR : 0 ≤ R) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (P : Fin (ℓ + 1) → Polynomial ℂ) (hrel : ∑ k, (P k : ℂ⟦X⟧) * dt k f = 0) {t₁ : ℂ}
    (ht₁ : ‖t₁‖ * (2 ^ (ℓ + 1) * R) < 1) (hQ : (P (Fin.last ℓ)).eval t₁ ≠ 0) :
    Cont {w | (P (Fin.last ℓ)).eval w = 0} t₁ (eval f) := by
  obtain ⟨hy, hL⟩ := ode_of_rel hf hR P hrel ht₁ hQ
  refine cont_of_ode (isClosed_eq (P (Fin.last ℓ)).continuous continuous_const) hℓ
    (fun k => odeCoef_diff P k fun w hw => hw) hy hL

theorem GBnd.dt_unif {C R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ∃ C', ∀ f : ℂ⟦X⟧, GBnd C R f → GBnd C' (2 ^ k * R) (Concrete.dt k f) := by
  induction k with
  | zero => exact ⟨C, fun f hf => by simpa [Concrete.dt] using hf⟩
  | succ k ih =>
    obtain ⟨C', h⟩ := ih
    refine ⟨C' * (2 ^ k * R), fun f hf => ?_⟩
    have e : Concrete.dt (k + 1) f = PowerSeries.derivative (R := ℂ) (Concrete.dt k f) := by
      simp only [Concrete.dt, Function.iterate_succ_apply']
    rw [e, show 2 ^ (k + 1) * R = 2 * (2 ^ k * R) by ring]
    exact (h f hf).derivative (by positivity)

theorem tendsto_coeff_dt {V : Type*} {l : Filter V} {f : V → ℂ⟦X⟧} {f₀ : ℂ⟦X⟧}
    (hc : ∀ N, Tendsto (fun z => PowerSeries.coeff N (f z)) l (𝓝 (PowerSeries.coeff N f₀)))
    (k N : ℕ) :
    Tendsto (fun z => PowerSeries.coeff N (dt k (f z))) l (𝓝 (PowerSeries.coeff N (dt k f₀))) := by
  induction k generalizing N with
  | zero => simpa [dt] using hc N
  | succ k ih =>
    have e : ∀ g : ℂ⟦X⟧, dt (k + 1) g = PowerSeries.derivative (R := ℂ) (dt k g) := fun g => by
      simp only [dt, Function.iterate_succ_apply']
    simp only [e, PowerSeries.coeff_derivative]
    exact (ih (N + 1)).mul_const _

/-- **Convergence of the jets.** -/
theorem tendsto_jet {V : Type*} {l : Filter V} {f : V → ℂ⟦X⟧} {f₀ : ℂ⟦X⟧} {C R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ᶠ z in l, GBnd C R (f z)) (hf₀ : GBnd C R f₀)
    (hc : ∀ N, Tendsto (fun z => PowerSeries.coeff N (f z)) l (𝓝 (PowerSeries.coeff N f₀)))
    {ℓ : ℕ} {t₁ : ℂ} (ht₁ : ‖t₁‖ * (2 ^ ℓ * R) < 1) :
    Tendsto (fun z => ODE.jet ℓ (eval (f z)) t₁) l (𝓝 (ODE.jet ℓ (eval f₀) t₁)) := by
  rw [tendsto_pi_nhds]
  intro k
  have hk : ‖t₁‖ * (2 ^ (k : ℕ) * R) < 1 := by
    refine lt_of_le_of_lt ?_ ht₁
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (norm_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) k.2.le
  obtain ⟨C', hC'⟩ := GBnd.dt_unif (C := C) hR k
  simp only [ODE.jet]
  rw [hf₀.iteratedDeriv_eval k hR t₁ hk]
  refine (tendsto_eval_of_gbnd (C := C') (R := 2 ^ (k : ℕ) * R) (by positivity) ?_
    (tendsto_coeff_dt hc k) hk).congr' ?_
  · filter_upwards [hf] with z hz using hC' _ hz
  · filter_upwards [hf] with z hz
    rw [hz.iteratedDeriv_eval k hR t₁ hk]

open unitInterval in
/-- **Convergence of continuations along one path.** -/
theorem pair_data {V : Type*} {l : Filter V} {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℕ}
    {a : V → Fin (ℓ + 1) → Fin (d + 1) → ℂ} {a₀ : Fin (ℓ + 1) → Fin (d + 1) → ℂ}
    (ha : ∀ k, Tendsto (fun z => a z k) l (𝓝 (a₀ k)))
    {f : V → ℂ⟦X⟧} {f₀ : ℂ⟦X⟧} {C R : ℝ} (hR : 0 ≤ R) (hf : ∀ᶠ z in l, GBnd C R (f z))
    (hf₀ : GBnd C R f₀)
    (hc : ∀ N, Tendsto (fun z => PowerSeries.coeff N (f z)) l (𝓝 (PowerSeries.coeff N f₀)))
    (hrel : ∀ᶠ z in l, ∑ k, (polyOf (a z k) : ℂ⟦X⟧) * dt k (f z) = 0)
    (hrel₀ : ∑ k, (polyOf (a₀ k) : ℂ⟦X⟧) * dt k f₀ = 0)
    {γ : I → ℂ} (hγ : Continuous γ) (ht₁ : ‖γ 0‖ * (2 ^ (ℓ + 1) * R) < 1)
    (hQ : ∀ t, (polyOf (a₀ (Fin.last ℓ))).eval (γ t) ≠ 0) :
    (∀ᶠ z in l, ∀ t, (polyOf (a z (Fin.last ℓ))).eval (γ t) ≠ 0) ∧
    ∃ (F : I → ℂ → ℂ) (Fp : V → I → ℂ → ℂ) (r : ℝ), 0 < r ∧
      IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] eval f₀ ∧ AnalyticOnNhd ℂ (F 1) (ball (γ 1) r) ∧
      (∀ᶠ z in l, IsContinuation γ (Fp z) ∧ Fp z 0 =ᶠ[𝓝 (γ 0)] eval (f z) ∧
        AnalyticOnNhd ℂ (Fp z 1) (ball (γ 1) r)) ∧
      ∀ w ∈ ball (γ 1) r, Tendsto (fun z => Fp z 1 w) l (𝓝 (F 1 w)) := by
  set P : V → Fin (ℓ + 1) → Polynomial ℂ := fun z k => polyOf (a z k)
  set P₀ : Fin (ℓ + 1) → Polynomial ℂ := fun k => polyOf (a₀ k)
  set Q₀ := P₀ (Fin.last ℓ)
  have hK0 : IsCompact (range γ) := isCompact_range hγ
  -- a lower bound for `Q₀` on the path
  obtain ⟨w₀, ⟨t₀', rfl⟩, hmin⟩ := hK0.exists_isMinOn (range_nonempty γ)
    ((Q₀.continuous.norm).continuousOn)
  set η := ‖Q₀.eval (γ t₀')‖
  have hη : 0 < η := norm_pos_iff.2 (hQ t₀')
  have hηle : ∀ t, η ≤ ‖Q₀.eval (γ t)‖ := fun t => hmin ⟨t, rfl⟩
  -- a bound for the path
  obtain ⟨B₀, hB₀⟩ := hK0.isBounded.subset_closedBall 0
  set B := max B₀ 0 + 1
  have hB : 0 ≤ B := by positivity
  have hγB : ∀ t, ‖γ t‖ < B := fun t => by
    have := hB₀ ⟨t, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    linarith [le_max_left B₀ 0]
  -- bounds for the coefficients on the disc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    (f := fun w => ∑ k, ‖(P₀ k).eval w‖) (continuous_finsetSum _ fun k _ =>
      (P₀ k).continuous.norm).continuousOn
  have hMk : ∀ k, ∀ w ∈ closedBall (0 : ℂ) B, ‖(P₀ k).eval w‖ ≤ M := fun k w hw => by
    have h1 := hM w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun k => ‖(P₀ k).eval w‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)).trans h1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMk 0 0 (by simp [hB]))
  -- the open set
  set U := {w : ℂ | ‖w‖ < B ∧ η / 2 < ‖Q₀.eval w‖}
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Q₀.continuous.norm)
  have hγU : ∀ t, γ t ∈ U := fun t => ⟨hγB t, by linarith [hηle t]⟩
  -- closeness of the coefficients
  have hclose : ∀ δ > 0, ∀ᶠ z in l, ∀ k, ∀ w : ℂ, ‖w‖ ≤ B →
      ‖(P z k).eval w - (P₀ k).eval w‖ ≤ δ := fun δ hδ =>
    eventually_all.2 fun k => tendsto_unif_polyOf (ha k) hB δ hδ
  have hQz : ∀ᶠ z in l, ∀ w ∈ U, η / 4 ≤ ‖(P z (Fin.last ℓ)).eval w‖ := by
    filter_upwards [hclose (η / 4) (by positivity)] with z hz w hw
    have h1 := hz (Fin.last ℓ) w hw.1.le
    have h2 := norm_sub_norm_le (Q₀.eval w) ((P z (Fin.last ℓ)).eval w)
    rw [norm_sub_rev] at h1
    have := hw.2
    linarith
  have hQz' : ∀ᶠ z in l, ∀ w ∈ U, (P z (Fin.last ℓ)).eval w ≠ 0 := by
    filter_upwards [hQz] with z hz w hw
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hz w hw))
  refine ⟨?_, ?_⟩
  · filter_upwards [hQz'] with z hz t using hz _ (hγU t)
  have hQ₀U : ∀ w ∈ U, Q₀.eval w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (lt_trans (by positivity) hw.2)
  have hunif : ∀ K ⊆ U, IsCompact K → ∀ ε > 0, ∀ᶠ z in l, ∀ w ∈ K, ∀ k : Fin ℓ,
      ‖odeCoef (P z) k w - odeCoef P₀ k w‖ ≤ ε := by
    intro K hKU _ ε hε
    set δ := min (η / 4) (ε * η ^ 2 / (16 * (M + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [hclose δ hδ, hQz] with z hz hzQ w hwK k
    have hw := hKU hwK
    have hwB : ‖w‖ ≤ B := hw.1.le
    have hwB' : w ∈ closedBall (0 : ℂ) B := mem_closedBall_zero_iff.2 hwB
    have hb := hzQ w hw
    have hb₀ : η / 2 < ‖Q₀.eval w‖ := hw.2
    have hbne : (P z (Fin.last ℓ)).eval w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hb)
    unfold odeCoef
    refine (norm_div_sub_div_le hbne (hQ₀U w hw)).trans ?_
    have e1 : ‖-(P z k.castSucc).eval w - -(P₀ k.castSucc).eval w‖ ≤ δ := by
      rw [neg_sub_neg, norm_sub_rev]; exact hz _ w hwB
    have e2 : ‖Q₀.eval w - (P z (Fin.last ℓ)).eval w‖ ≤ δ := by
      rw [norm_sub_rev]; exact hz _ w hwB
    have e3 : ‖-(P₀ k.castSucc).eval w‖ ≤ M := by rw [norm_neg]; exact hMk _ w hwB'
    have e4 : ‖Q₀.eval w‖ ≤ M := hMk _ w hwB'
    have hden : η / 4 * (η / 2) ≤ ‖(P z (Fin.last ℓ)).eval w‖ * ‖Q₀.eval w‖ :=
      mul_le_mul hb hb₀.le (by positivity) (norm_nonneg _)
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    calc ‖-(P z k.castSucc).eval w - -(P₀ k.castSucc).eval w‖ * ‖Q₀.eval w‖ +
          ‖-(P₀ k.castSucc).eval w‖ * ‖Q₀.eval w - (P z (Fin.last ℓ)).eval w‖
        ≤ δ * M + M * δ := add_le_add (mul_le_mul e1 e4 (norm_nonneg _) hδ.le)
          (mul_le_mul e3 e2 (norm_nonneg _) hM0)
      _ = 2 * M * δ := by ring
      _ ≤ 2 * M * (ε * η ^ 2 / (16 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ ε * (η / 4 * (η / 2)) := by
          rw [show 2 * M * (ε * η ^ 2 / (16 * (M + 1))) = ε * (η / 4 * (η / 2)) * (M / (M + 1))
            by field_simp; ring]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      _ ≤ ε * (‖(P z (Fin.last ℓ)).eval w‖ * ‖Q₀.eval w‖) :=
          mul_le_mul_of_nonneg_left hden hε.le
  have hcp : ∀ᶠ z in l, ∀ k, DifferentiableOn ℂ (odeCoef (P z) k) U := by
    filter_upwards [hQz'] with z hz k using odeCoef_diff _ k hz
  obtain ⟨hy, hL⟩ := ode_of_rel hf₀ hR P₀ hrel₀ ht₁ (hQ 0)
  have hyp : ∀ᶠ z in l, AnalyticAt ℂ (eval (f z)) (γ 0) ∧
      ∀ᶠ w in 𝓝 (γ 0), iteratedDeriv ℓ (eval (f z)) w =
        ∑ k : Fin ℓ, odeCoef (P z) k w * iteratedDeriv k (eval (f z)) w := by
    filter_upwards [hf, hrel, hQz'] with z hz hrz hQ' using
      ode_of_rel hz hR (P z) hrz ht₁ (hQ' _ (hγU 0))
  have hjet := tendsto_jet hR hf hf₀ hc (ℓ := ℓ) (t₁ := γ 0) (by
    refine lt_of_le_of_lt ?_ ht₁
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (norm_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) (by omega))
  exact tendsto_end_ball hU hγ hγU hℓ (fun k => odeCoef_diff P₀ k hQ₀U) hcp hunif hy hL hyp hjet

theorem smul_of_FS {S : Set ℂ} {t₀ : ℂ} (γ : Loop S t₀) (x : FS S t₀) :
    FreeGroup.of γ • x = contField γ x := by
  show monodromy (FreeGroup.of γ) x = _
  rw [monodromy, FreeGroup.lift_apply_of]

theorem analyticOn_det {κ : Type} [Fintype κ] {G : κ → κ → ℂ → ℂ} {s : Set ℂ}
    (hG : ∀ i j, AnalyticOnNhd ℂ (G i j) s) :
    AnalyticOnNhd ℂ (fun w => (Matrix.of fun i j => G i j w).det) s := by
  intro w hw
  simp only [Matrix.det_apply]
  have : ∀ σ : Equiv.Perm κ, AnalyticAt ℂ
      (fun w => Equiv.Perm.sign σ • ∏ i, (Matrix.of fun i j => G i j w) (σ i) i) w := by
    intro σ
    have hp : AnalyticAt ℂ (fun w => ∏ i, (Matrix.of fun i j => G i j w) (σ i) i) w := by
      simp only [Matrix.of_apply]
      have := Finset.analyticAt_prod (N := Finset.univ) (f := fun i w => G (σ i) i w)
        (fun i _ => hG (σ i) i w hw)
      convert this using 1; funext v; simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp only [h, one_smul,
      Units.neg_smul] <;> [exact hp; exact hp.neg]
  have := Finset.analyticAt_sum (N := Finset.univ) (fun σ _ => this σ)
  convert this using 1; funext v; simp

open unitInterval in
/-- **Stability** (Lemma special): the certificates of independence persist near the point. -/
theorem stability {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)
    (hemb : Function.Injective emb) {V : Type*} {l : Filter V} {κ : Type} [Fintype κ]
    (ℓ : κ → ℕ) (hℓ : ∀ i, 0 < ℓ i) {d : ℕ}
    (a : V → (i : κ) → Fin (ℓ i + 1) → Fin (d + 1) → ℂ)
    (a₀ : (i : κ) → Fin (ℓ i + 1) → Fin (d + 1) → ℂ)
    (ha : ∀ i k, Tendsto (fun z => a z i k) l (𝓝 (a₀ i k)))
    (f : V → κ → ℂ⟦X⟧) (f₀ : κ → ℂ⟦X⟧) {C R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ᶠ z in l, ∀ i, GBnd C R (f z i)) (hf₀ : ∀ i, GBnd C R (f₀ i))
    (hc : ∀ i N, Tendsto (fun z => PowerSeries.coeff N (f z i)) l (𝓝 (PowerSeries.coeff N (f₀ i))))
    (hrel : ∀ᶠ z in l, ∀ i, ∑ k, (polyOf (a z i k) : ℂ⟦X⟧) * dt k (f z i) = 0)
    (hrel₀ : ∀ i, ∑ k, (polyOf (a₀ i k) : ℂ⟦X⟧) * dt k (f₀ i) = 0)
    {t₁ : ℂ} (ht₁ : ∀ i, ‖t₁‖ * (2 ^ (ℓ i + 1) * R) < 1) (ht₁R : ‖t₁‖ * (2 * R) < 1)
    {S' : Set ℂ} (δ : κ → Loop S' t₁)
    (hδ : ∀ i j t, (polyOf (a₀ i (Fin.last _))).eval ((δ j).1 t) ≠ 0)
    (φ : κ → O S' t₁) (hφ : ∀ i, rep (φ i) =ᶠ[𝓝 t₁] eval (f₀ i))
    (hdet : (Matrix.of fun j i => Analytic.contMap (δ j) (φ i)).det ≠ 0) :
    ∀ᶠ z in l, Cert emb (fun i => emb (f z i)) := by
  -- the data along each loop
  have hpair := fun i j => pair_data (hℓ i) (ha i) hR (hf.mono fun z hz => hz i) (hf₀ i) (hc i)
    (hrel.mono fun z hz => hz i) (hrel₀ i) (δ j).1.continuous
    (by rw [(δ j).1.source]; exact ht₁ i) (hδ i j)
  choose hav F Fp r hr hF hF0 hFa hFp hFt using hpair
  obtain ⟨r₀, hr₀, hr₀le⟩ := exists_pos_le (fun p : κ × κ => r p.1 p.2) fun p => hr p.1 p.2
  have hend : ∀ j : κ, (δ j).1 1 = t₁ := fun j => (δ j).1.target
  have hball : ∀ i j, ball t₁ r₀ ⊆ ball ((δ j).1 1) (r i j) := fun i j => by
    rw [hend]; exact ball_subset_ball (hr₀le (i, j))
  -- the determinant at the point
  set W : ℂ → ℂ := fun w => (Matrix.of fun j i => F i j 1 w).det
  have hWa : AnalyticOnNhd ℂ W (ball t₁ r₀) :=
    analyticOn_det fun j i => (hFa i j).mono (hball i j)
  have hrepφ : ∀ i j, rep (Analytic.contMap (δ j) (φ i)) =ᶠ[𝓝 t₁] F i j 1 := by
    intro i j
    have h0 : F i j 0 =ᶠ[𝓝 t₁] rep (φ i) := by
      have := hF0 i j; rw [(δ j).1.source] at this; exact this.trans (hφ i).symm
    have hmk := contMap_eq (δ j) (rep_cont (φ i)) (hF i j) h0
    rw [← eq_mk (φ i)] at hmk
    rw [hmk]
    exact rep_mk (cont_end (δ j) (rep_cont (φ i)) (hF i j) h0)
  have hrepW := rep_det _ (fun j i => F i j 1) fun j i => hrepφ i j
  obtain ⟨t₂, ht₂, hWt₂⟩ := exists_ne_zero_of_germ hdet hWa hr₀ hrepW
  -- the determinants nearby converge at `t₂`
  have hWz : Tendsto (fun z => (Matrix.of fun j i => Fp i j z 1 t₂).det) l (𝓝 (W t₂)) := by
    have hcont : Continuous fun M : Matrix κ κ ℂ => M.det := continuous_id.matrix_det
    refine (hcont.tendsto _).comp ?_
    change Tendsto (fun z => fun j i => Fp i j z 1 t₂) l (𝓝 fun j i => F i j 1 t₂)
    exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun i => hFt i j t₂ (hball i j ht₂)
  have hWne : ∀ᶠ z in l, (Matrix.of fun j i => Fp i j z 1 t₂).det ≠ 0 :=
    hWz.eventually (isOpen_ne.mem_nhds hWt₂)
  -- choose a radius of convergence beyond `t₁`
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, ‖t₁‖ < ρ ∧ ρ * R < 1 := by
    refine ⟨‖t₁‖ + (1 - ‖t₁‖ * R) / (2 * (R + 1)), ?_, ?_⟩
    · have : 0 < (1 - ‖t₁‖ * R) / (2 * (R + 1)) := by
        apply div_pos <;> nlinarith [norm_nonneg t₁]
      linarith
    · have h0 : (1 - ‖t₁‖ * R) / (2 * (R + 1)) * R ≤ (1 - ‖t₁‖ * R) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg t₁]
      nlinarith
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ1.le
  have hall := eventually_all.2 fun i => eventually_all.2 fun j => hav i j
  have hall' := eventually_all.2 fun i => eventually_all.2 fun j => hFp i j
  filter_upwards [hf, hrel, hall, hall', hWne] with z hz hrz havz hFpz hWnez
  -- the new set of punctures
  set Sz : Set ℂ := ⋃ i, {w | (polyOf (a z i (Fin.last _))).eval w = 0}
  have hSz : IsClosed Sz := isClosed_iUnion_of_finite fun i =>
    isClosed_eq (Polynomial.continuous _) continuous_const
  have havS : ∀ j t, (δ j).1 t ∉ Sz := fun j t hmem => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem; exact havz i j t hi
  have hQt₁ : ∀ i, (polyOf (a z i (Fin.last _))).eval t₁ ≠ 0 := fun i => by
    have := havz i i 0; rwa [(δ i).1.source] at this
  -- the series continue off `Sz`
  have hcont : ∀ i, Cont Sz t₁ (eval (f z i)) := fun i =>
    (cont_of_rel (hz i) hR (hℓ i) (fun k => polyOf (a z i k)) (hrz i) (ht₁ i)
      (hQt₁ i)).mono_set (subset_iUnion (fun i => {w | (polyOf (a z i (Fin.last _))).eval w = 0}) i)
  have hmem : ∀ i, f z i ∈ CO Sz hρ1 := fun i =>
    ⟨(hz i).absConv hρ0 hρ2 hR, mk (hcont i), rep_mk _⟩
  set fi : κ → CO Sz hρ1 := fun i => ⟨f z i, hmem i⟩
  set δ' : κ → Loop Sz t₁ := fun j => ⟨(δ j).1, havS j⟩
  refine cert_of_det hρ1 emb hemb fi (fun j => FreeGroup.of (δ' j)) ?_
  have hsum : ∀ i, sumO hρ1 (fi i) = mk (hcont i) :=
    fun i => O_ext' ((sumO_spec hρ1 (fi i)).trans (rep_mk (hcont i)).symm)
  have hG : ∀ i j, rep (Analytic.contMap (δ' j) (sumO hρ1 (fi i))) =ᶠ[𝓝 t₁] Fp i j z 1 := by
    intro i j
    have h0 : Fp i j z 0 =ᶠ[𝓝 t₁] eval (f z i) := by
      have := (hFpz i j).2.1; rw [(δ j).1.source] at this; exact this
    rw [hsum i, contMap_eq (δ' j) (hcont i) (hFpz i j).1 h0]
    exact rep_mk _
  have hWza : AnalyticOnNhd ℂ (fun w => (Matrix.of fun j i => Fp i j z 1 w).det) (ball t₁ r₀) :=
    analyticOn_det fun j i => ((hFpz i j).2.2).mono (hball i j)
  have hne : (Matrix.of fun j i => Analytic.contMap (δ' j) (sumO hρ1 (fi i))).det ≠ 0 :=
    ne_zero_of_germ hWza (rep_det _ (fun j i => Fp i j z 1) fun j i => hG i j) ht₂ hWnez
  have e1 : (Matrix.of fun j i => FreeGroup.of (δ' j) •
      algebraMap (O Sz t₁) (FS Sz t₁) (sumO hρ1 (fi i))) =
      (algebraMap (O Sz t₁) (FS Sz t₁)).mapMatrix
        (Matrix.of fun j i => Analytic.contMap (δ' j) (sumO hρ1 (fi i))) := by
    ext j i; simp [smul_of_FS, contField_algebraMap]
  rw [e1, ← RingHom.map_det]
  exact fun h => hne ((IsFractionRing.injective (O Sz t₁) (FS Sz t₁)) (h.trans (map_zero _).symm))

end SemialgMoments.ThmE.Analytic
