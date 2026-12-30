module

public import SemialgMoments.ThmE.Analytic.ODE
public import SemialgMoments.Monodromy.Continuation

/-!
# Continuation of solutions along a path

Fix a path `γ`, a radius `r` and a bound `M` with `M r ≤ 1/2` such that the coefficients are
holomorphic and bounded by `M` on every disc `B(γ t, r)`, and `N` with `dist (γ s) (γ t) < r/4`
for `|s - t| ≤ 1/N`. Then the solutions on the discs about `γ(k/N)` with matching values form a
continuation along `γ` (`chainF`, `chain_locally_eq`), whose end value `chainVal N` depends
continuously on the coefficients and the initial value (`tendsto_chainVal`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval

namespace SemialgMoments.ThmE.Analytic.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The grid point `k/N` of `[0, 1]`. -/
def grid (N : ℕ) (k : ℕ) : I := Set.projIcc 0 1 zero_le_one ((k : ℝ) / N)

/-- The grid index of `t`. -/
def gidx (N : ℕ) (t : I) : ℕ := min ⌊(t : ℝ) * N⌋₊ (N - 1)

theorem grid_zero (N : ℕ) : grid N 0 = 0 := by
  simp [grid]

theorem grid_N {N : ℕ} (hN : 0 < N) : grid N N = 1 := by
  simp only [grid]
  rw [div_self ((Nat.cast_ne_zero (R := ℝ)).2 hN.ne')]
  simp

theorem gidx_zero {N : ℕ} : gidx N 0 = 0 := by simp [gidx]

theorem gidx_one {N : ℕ} : gidx N 1 = N - 1 := by
  simp [gidx]

theorem gidx_lt {N : ℕ} (hN : 0 < N) (t : I) : gidx N t < N := by
  unfold gidx; omega

theorem dist_grid_gidx {N : ℕ} (hN : 0 < N) (t : I) :
    |(t : ℝ) - (grid N (gidx N t) : ℝ)| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ht0 := t.2.1
  have ht1 := t.2.2
  set k := gidx N t
  have hkN : k < N := gidx_lt hN t
  have hk : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one hN']; exact_mod_cast hkN.le⟩
  have hg : (grid N k : ℝ) = (k : ℝ) / N := by simp [grid, Set.projIcc_of_mem _ hk]
  rw [hg]
  have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ t * N)
  have hlt := Nat.lt_floor_add_one ((t : ℝ) * N)
  have key : |(t : ℝ) * N - k| ≤ 1 := by
    rw [abs_le]
    rcases le_total ⌊(t : ℝ) * N⌋₊ (N - 1) with h | h
    · have hk' : k = ⌊(t : ℝ) * N⌋₊ := by simp [k, gidx, h]
      rw [hk']; constructor <;> linarith
    · have hk' : k = N - 1 := by simp [k, gidx, h]
      have hN1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have h' : ((N - 1 : ℕ) : ℝ) ≤ ⌊(t : ℝ) * N⌋₊ := by exact_mod_cast h
      rw [hk', hN1]; rw [hN1] at h'
      constructor <;> nlinarith
  have e : (t : ℝ) - k / N = ((t : ℝ) * N - k) / N := by field_simp
  rw [e, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right key hN'.le

theorem gidx_close {N : ℕ} (s t : I) (h : |(s : ℝ) - t| < 1 / N) (hN : 0 < N) :
    gidx N s ≤ gidx N t + 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (s : ℝ) * N < t * N + 1 := by
    have := (abs_lt.1 h).2
    rw [lt_div_iff₀ hN'] at this; nlinarith
  have h2 : ⌊(s : ℝ) * N⌋₊ ≤ ⌊(t : ℝ) * N⌋₊ + 1 := by
    have := Nat.floor_le_floor (le_of_lt h1) (R := ℝ)
    rw [Nat.floor_add_one (by have := t.2.1; positivity)] at this
    exact this
  unfold gidx; omega

theorem grid_val {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) : (grid N k : ℝ) = (k : ℝ) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk' : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one hN']; exact_mod_cast hk⟩
  simp [grid, Set.projIcc_of_mem _ hk']

theorem grid_succ {N k : ℕ} (hN : 0 < N) (hk : k + 1 ≤ N) :
    |(grid N k : ℝ) - grid N (k + 1)| ≤ 1 / N := by
  rw [grid_val hN (by omega), grid_val hN hk]
  push_cast
  rw [abs_le]; constructor <;> (field_simp; linarith)

section Chain

/-! ### The chain -/

variable (γ : I → ℂ) (r : ℝ) (N : ℕ) (A : ℂ → E →L[ℂ] E) (a₀ : E)

/-- The centres. -/
def ctr (k : ℕ) : ℂ := γ (grid N k)

/-- The values at the centres. -/
def chainVal : ℕ → E
  | 0 => a₀
  | k + 1 => sol (ctr γ N k) r A (chainVal k) (ctr γ N (k + 1))

/-- The solution on the `k`-th disc. -/
def chainFun (k : ℕ) : ℂ → E := sol (ctr γ N k) r A (chainVal γ r N A a₀ k)

/-- The continuation. -/
def chainF (t : I) : ℂ → E := chainFun γ r N A a₀ (gidx N t)

/-- The hypotheses on the path and the coefficients. -/
structure Good (M : ℝ) : Prop where
  hN : 0 < N
  hγ : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / N → dist (γ s) (γ t) < r / 4
  hA : ∀ t : I, DifferentiableOn ℂ A (ball (γ t) r)
  hM : ∀ t : I, ∀ w ∈ ball (γ t) r, ‖A w‖ ≤ M
  hMr : M * r ≤ 1 / 2

variable {γ r N A a₀} {M : ℝ} (G : Good γ r N A M)
include G

theorem Good.r_pos : 0 < r := by
  by_contra h
  push Not at h
  have := G.hγ 0 0 (by simp)
  simp at this; linarith

theorem chainFun_sol (k : ℕ) {w : ℂ} (hw : w ∈ ball (ctr γ N k) r) :
    HasDerivAt (chainFun γ r N A a₀ k) (A w (chainFun γ r N A a₀ k w)) w :=
  sol_hasDerivAt (G.hA _) (G.hM _) G.hMr hw

theorem chainFun_center (k : ℕ) : chainFun γ r N A a₀ k (ctr γ N k) = chainVal γ r N A a₀ k :=
  sol_center (G.hA _) (G.hM _) G.hMr G.r_pos

theorem dist_ctr_succ {k : ℕ} (hk : k + 1 ≤ N) : dist (ctr γ N k) (ctr γ N (k + 1)) < r / 4 :=
  G.hγ _ _ (grid_succ G.hN hk)

/-- Consecutive solutions agree on the overlap. -/
theorem chainFun_succ {k : ℕ} (hk : k + 1 ≤ N) :
    EqOn (chainFun γ r N A a₀ k) (chainFun γ r N A a₀ (k + 1))
      (ball (ctr γ N k) r ∩ ball (ctr γ N (k + 1)) r) := by
  have hr := G.r_pos
  have hd := dist_ctr_succ G hk
  refine eqOn_of_sol (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ((G.hA _).mono inter_subset_left)
    (fun w hw => chainFun_sol G k hw.1) (fun w hw => chainFun_sol G (k + 1) hw.2)
    (z := ctr γ N (k + 1)) ⟨?_, mem_ball_self hr⟩ ?_
  · show dist (ctr γ N (k + 1)) (ctr γ N k) < r
    rw [dist_comm]; linarith
  · rw [chainFun_center G (k + 1)]; rfl

theorem dist_gidx (t : I) : dist (γ t) (ctr γ N (gidx N t)) < r / 4 :=
  G.hγ _ _ (dist_grid_gidx G.hN t)

theorem chainF_analyticAt (t : I) : AnalyticAt ℂ (chainF γ r N A a₀ t) (γ t) := by
  have hr := G.r_pos
  have hmem : γ t ∈ ball (ctr γ N (gidx N t)) r := by
    rw [mem_ball]; linarith [dist_gidx G t]
  exact (DifferentiableOn.analyticOnNhd (fun w hw => (chainFun_sol G _ hw).differentiableAt
    |>.differentiableWithinAt) isOpen_ball) _ hmem

theorem chainF_locally_eq (t : I) :
    ∀ᶠ s in 𝓝 t, chainF γ r N A a₀ s =ᶠ[𝓝 (γ s)] chainF γ r N A a₀ t := by
  have hr := G.r_pos
  have hN' : (0 : ℝ) < 1 / N := one_div_pos.2 (Nat.cast_pos.2 G.hN)
  have hnear : ∀ᶠ s : I in 𝓝 t, |(s : ℝ) - t| < 1 / N := by
    have : Tendsto (fun s : I => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) := continuous_subtype_val.tendsto t
    filter_upwards [this.eventually (Metric.ball_mem_nhds (t : ℝ) hN')] with s hs
    rwa [Real.dist_eq] at hs
  filter_upwards [hnear] with s hs
  have hst : dist (γ s) (γ t) < r / 4 := G.hγ s t hs.le
  have h1 := gidx_close s t hs G.hN
  have h2 := gidx_close t s (by rwa [abs_sub_comm]) G.hN
  have hs1 := dist_gidx G s
  have ht1 := dist_gidx G t
  have hlt := gidx_lt G.hN t
  have hls := gidx_lt G.hN s
  -- `γ s` lies in both discs
  have hin1 : γ s ∈ ball (ctr γ N (gidx N s)) r := by rw [mem_ball]; linarith
  have hin2 : γ s ∈ ball (ctr γ N (gidx N t)) r := by
    rw [mem_ball]; linarith [dist_triangle (γ s) (γ t) (ctr γ N (gidx N t))]
  have hU : ball (ctr γ N (gidx N s)) r ∩ ball (ctr γ N (gidx N t)) r ∈ 𝓝 (γ s) :=
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hin1, hin2⟩
  unfold chainF
  rcases Nat.lt_trichotomy (gidx N s) (gidx N t) with h | h | h
  · have he : gidx N t = gidx N s + 1 := by omega
    filter_upwards [hU] with w hw
    rw [he] at hw ⊢
    exact chainFun_succ G (by omega) hw
  · rw [h]
  · have he : gidx N s = gidx N t + 1 := by omega
    filter_upwards [hU] with w hw
    rw [he] at hw ⊢
    exact (chainFun_succ G (by omega) ⟨hw.2, hw.1⟩).symm

theorem ctr_zero : ctr γ N 0 = γ 0 := by simp [ctr, grid_zero]

omit G in
theorem chainF_zero : chainF γ r N A a₀ 0 = sol (ctr γ N 0) r A a₀ := by
  simp [chainF, gidx_zero, chainFun, chainVal]

/-- The end value. -/
theorem chainF_one : chainF γ r N A a₀ 1 (γ 1) = chainVal γ r N A a₀ N := by
  have hN := G.hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [chainF, gidx_one, Nat.add_sub_cancel, chainFun, chainVal]
  congr 1
  simp [ctr, grid_N hN]

omit G in
/-- **Continuous dependence of the end value.** -/
theorem tendsto_chainVal {P : Type*} {l : Filter P} {Ap : P → ℂ → E →L[ℂ] E} {ap : P → E}
    (G : Good γ r N A M) (hG : ∀ᶠ p in l, Good γ r N (Ap p) M)
    (hunif : ∀ ε > 0, ∀ᶠ p in l, ∀ t : I, ∀ w ∈ ball (γ t) r, ‖Ap p w - A w‖ ≤ ε)
    (ha : Tendsto ap l (𝓝 a₀)) (k : ℕ) (hk : k ≤ N) :
    Tendsto (fun p => chainVal γ r N (Ap p) (ap p) k) l (𝓝 (chainVal γ r N A a₀ k)) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have ih := ih (by omega)
    have hr := G.r_pos
    rw [Metric.tendsto_nhds] at ih ⊢
    intro η hη
    set x₀ := chainVal γ r N A a₀ k
    set ε := η / (8 * (r * ‖x₀‖ + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hmem : ctr γ N (k + 1) ∈ ball (ctr γ N k) r := by
      rw [mem_ball, dist_comm]; linarith [dist_ctr_succ G (k := k) (by omega)]
    filter_upwards [ih (η / 4) (by positivity), hG, hunif ε hε0] with p hp hGp hu
    rw [dist_eq_norm]
    show ‖sol (ctr γ N k) r (Ap p) (chainVal γ r N (Ap p) (ap p) k) (ctr γ N (k + 1)) -
      sol (ctr γ N k) r A x₀ (ctr γ N (k + 1))‖ < η
    have h := norm_sol_sub_sol (hGp.hA _) (hGp.hM _) G.hMr (G.hA _) (G.hM _)
      (u₀ := chainVal γ r N (Ap p) (ap p) k) (v₀ := x₀) (fun w hw => hu _ w hw) hmem
    rw [dist_eq_norm] at hp
    refine lt_of_le_of_lt h ?_
    have h1 : 2 * r * ε * ‖x₀‖ ≤ η / 4 := by
      rw [hε]
      have : 0 ≤ r * ‖x₀‖ := by positivity
      rw [show 2 * r * (η / (8 * (r * ‖x₀‖ + 1))) * ‖x₀‖ = η / 4 * (r * ‖x₀‖ / (r * ‖x₀‖ + 1))
        by field_simp; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    linarith

omit G in
/-- Convergence of the last solution on the last disc. -/
theorem tendsto_chainFun {P : Type*} {l : Filter P} {Ap : P → ℂ → E →L[ℂ] E} {ap : P → E}
    (G : Good γ r N A M) (hG : ∀ᶠ p in l, Good γ r N (Ap p) M)
    (hunif : ∀ ε > 0, ∀ᶠ p in l, ∀ t : I, ∀ w ∈ ball (γ t) r, ‖Ap p w - A w‖ ≤ ε)
    (ha : Tendsto ap l (𝓝 a₀)) (k : ℕ) (hk : k ≤ N) {w : ℂ} (hmem : w ∈ ball (ctr γ N k) r) :
    Tendsto (fun p => chainFun γ r N (Ap p) (ap p) k w) l (𝓝 (chainFun γ r N A a₀ k w)) := by
  have ih := tendsto_chainVal G hG hunif ha k hk
  have hr := G.r_pos
  rw [Metric.tendsto_nhds] at ih ⊢
  intro η hη
  set x₀ := chainVal γ r N A a₀ k
  set ε := η / (8 * (r * ‖x₀‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [ih (η / 4) (by positivity), hG, hunif ε hε0] with p hp hGp hu
  rw [dist_eq_norm]
  show ‖sol (ctr γ N k) r (Ap p) (chainVal γ r N (Ap p) (ap p) k) w -
    sol (ctr γ N k) r A x₀ w‖ < η
  have h := norm_sol_sub_sol (hGp.hA _) (hGp.hM _) G.hMr (G.hA _) (G.hM _)
    (u₀ := chainVal γ r N (Ap p) (ap p) k) (v₀ := x₀) (fun w hw => hu _ w hw) hmem
  rw [dist_eq_norm] at hp
  refine lt_of_le_of_lt h ?_
  have h1 : 2 * r * ε * ‖x₀‖ ≤ η / 4 := by
    rw [hε]
    have : 0 ≤ r * ‖x₀‖ := by positivity
    rw [show 2 * r * (η / (8 * (r * ‖x₀‖ + 1))) * ‖x₀‖ = η / 4 * (r * ‖x₀‖ / (r * ‖x₀‖ + 1))
      by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- The end function on a disc around the end point. -/
theorem chainF_one_eq {w : ℂ} (hw : w ∈ ball (γ 1) (r / 2)) :
    w ∈ ball (ctr γ N (N - 1)) r ∧ chainF γ r N A a₀ 1 w = chainFun γ r N A a₀ (N - 1) w := by
  have hd := dist_gidx G 1
  rw [gidx_one] at hd
  refine ⟨?_, by simp only [chainF, gidx_one]⟩
  rw [mem_ball] at hw ⊢
  have hr := G.r_pos
  linarith [dist_triangle w (γ 1) (ctr γ N (N - 1))]

theorem chainF_one_analytic : AnalyticOnNhd ℂ (chainF γ r N A a₀ 1) (ball (γ 1) (r / 2)) := by
  intro w hw
  have hU : ball (γ 1) (r / 2) ∈ 𝓝 w := isOpen_ball.mem_nhds hw
  have heq : chainFun γ r N A a₀ (N - 1) =ᶠ[𝓝 w] chainF γ r N A a₀ 1 := by
    filter_upwards [hU] with v hv
    exact ((chainF_one_eq G hv).2).symm
  refine (DifferentiableOn.analyticAt (s := ball (ctr γ N (N - 1)) r)
    (fun v hv => (chainFun_sol G _ hv).differentiableAt.differentiableWithinAt)
    (isOpen_ball.mem_nhds (chainF_one_eq (a₀ := a₀) G hw).1)).congr heq

end Chain

/-! ### Good data for a path -/

/-- For a path in an open set on which the coefficients are holomorphic, good data exist, and
they stay good for nearby coefficients. -/
theorem exists_good {U : Set ℂ} (hU : IsOpen U) {γ : I → ℂ} (hγ : Continuous γ)
    (hγU : ∀ t, γ t ∈ U) {A : ℂ → E →L[ℂ] E} (hA : DifferentiableOn ℂ A U) :
    ∃ (r M : ℝ) (N : ℕ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧ (∀ t, ball (γ t) r ⊆ K) ∧
      Good γ r N A M ∧ ∀ B : ℂ → E →L[ℂ] E, DifferentiableOn ℂ B U →
        (∀ w ∈ K, ‖B w - A w‖ ≤ 1) → Good γ r N B M := by
  have hK0 : IsCompact (range γ) := isCompact_range hγ
  obtain ⟨δ, hδ, hδU⟩ := hK0.exists_cthickening_subset_open hU (by rintro _ ⟨t, rfl⟩; exact hγU t)
  set K := cthickening δ (range γ)
  have hK : IsCompact K := hK0.cthickening
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hδU)
  set M := max M₀ 0 + 1
  have hM : 0 < M := by positivity
  set r := min δ (1 / (2 * M))
  have hr : 0 < r := by positivity
  have hball : ∀ t, ball (γ t) r ⊆ K := fun t =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))).trans
      (closedBall_subset_cthickening (mem_range_self t) δ)
  have hMr : M * r ≤ 1 / 2 := by
    calc M * r ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = 1 / 2 := by field_simp
  -- uniform continuity of `γ`
  obtain ⟨η, hη, hηγ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hγ) (r / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hγN : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / ((N + 1 : ℕ) : ℝ) → dist (γ s) (γ t) < r / 4 :=
    fun s t hst => hηγ (by
      rw [Subtype.dist_eq, Real.dist_eq]; push_cast at hst ⊢; linarith)
  have good : ∀ B : ℂ → E →L[ℂ] E, DifferentiableOn ℂ B U → (∀ w ∈ K, ‖B w‖ ≤ M) →
      Good γ r (N + 1) B M := fun B hB hBM =>
    { hN := Nat.succ_pos N
      hγ := hγN
      hA := fun t => hB.mono ((hball t).trans hδU)
      hM := fun t w hw => hBM w (hball t hw)
      hMr := hMr }
  refine ⟨r, M, N + 1, K, hK, hδU, hball, good A hA fun w hw => ?_, fun B hB hBA => ?_⟩
  · linarith [hM₀ w hw, le_max_left M₀ 0]
  · refine good B hB fun w hw => ?_
    calc ‖B w‖ = ‖(B w - A w) + A w‖ := by rw [sub_add_cancel]
      _ ≤ 1 + M₀ := (norm_add_le _ _).trans (add_le_add (hBA w hw) (hM₀ w hw))
      _ ≤ M := by linarith [le_max_left M₀ 0]

open SemialgMoments.Monodromy in
/-- The chain is an analytic continuation (after a linear functional) of any solution germ with
the initial value. -/
theorem chain_isContinuation {γ : I → ℂ} {r : ℝ} {N : ℕ} {A : ℂ → E →L[ℂ] E} {M : ℝ}
    (G : Good γ r N A M) {u : ℂ → E} (hu : ∀ᶠ w in 𝓝 (γ 0), HasDerivAt u (A w (u w)) w)
    (ℓ : E →L[ℂ] ℂ) :
    IsContinuation γ (fun t w => ℓ (chainF γ r N A (u (γ 0)) t w)) ∧
      chainF γ r N A (u (γ 0)) 0 =ᶠ[𝓝 (γ 0)] u := by
  have hr := G.r_pos
  refine ⟨⟨fun t => (ℓ.analyticAt _).comp (chainF_analyticAt G t), fun t => ?_⟩, ?_⟩
  · filter_upwards [chainF_locally_eq (a₀ := u (γ 0)) G t] with s hs
    filter_upwards [hs] with w hw
    simp only [hw]
  · obtain ⟨ρ, hρ, hρu⟩ := Metric.eventually_nhds_iff.1 hu
    have hc : ctr γ N 0 = γ 0 := ctr_zero G
    rw [chainF_zero, hc]
    set U' := ball (γ 0) (min ρ r)
    have hU'r : U' ⊆ ball (γ 0) r := ball_subset_ball (min_le_right _ _)
    have heq : EqOn (sol (γ 0) r A (u (γ 0))) u U' := by
      refine eqOn_of_sol isOpen_ball (convex_ball _ _).isPreconnected ((G.hA 0).mono hU'r)
        (fun w hw => sol_hasDerivAt (G.hA 0) (G.hM 0) G.hMr (hU'r hw))
        (fun w hw => hρu (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)))
        (mem_ball_self (lt_min hρ hr)) ?_
      exact sol_center (G.hA 0) (G.hM 0) G.hMr hr
    filter_upwards [ball_mem_nhds (γ 0) (lt_min hρ hr)] with w hw
    exact heq hw

end SemialgMoments.ThmE.Analytic.ODE
