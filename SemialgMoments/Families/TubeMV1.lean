module

public import SemialgMoments.Families.TubeLog

/-!
# The tube argument, I: transports and paths

`TubeSetup 𝔇 s` packages two local trivialisations `φP`, `φT` of `U` near `s` (for compacta
`K ⊆ Y` and `K' ⊇ φP(B̄(s, 2ρ) × K)`), and regularity of `U|_Y` near `F_s`.

* `mv a t y = φT (s + t a) (φP (s + t (s - U y)) y)`: transport `y` to `F_s` and back out by `a`,
  both scaled by `t`.  `mv a 0 = id`, `mv a 1 y = φT (s + a) (P y)` with `P y ∈ F_s`.
* `mv_spec`: for `y ∈ K` near `F_s`, `mv a t y ∈ Y` has `U = s + (1 - t)(U y - s) + t a`, and
  `mv` preserves `D`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {𝔇 : CubeDatum} {s : ℂ}

/-- A local trivialisation of `U` at `s` on a compact `K`. -/
structure Triv (𝔇 : CubeDatum) (s : ℂ) (r : ℝ) (K : Set (Fin 𝔇.N → ℂ)) where
  φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2)
  id : φ s = _root_.id
  prop : ∀ a ∈ ball s r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
    ∀ u ∈ ball s r, (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s) ↔ MvPolynomial.eval y 𝔇.U = u)

theorem Triv.evalU {r : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (T : Triv 𝔇 s r K) {a : ℂ} (ha : a ∈ ball s r)
    {y : Fin 𝔇.N → ℂ} (hy : y ∈ K) (hu : MvPolynomial.eval y 𝔇.U ∈ ball s r) :
    MvPolynomial.eval (T.φ a y) 𝔇.U = MvPolynomial.eval y 𝔇.U + (a - s) :=
  ((T.prop a ha y hy).2.2 _ hu).2 rfl

/-- **The setup of the tube argument.** -/
structure TubeSetup (𝔇 : CubeDatum) (s : ℂ) where
  r : ℝ
  ρ : ℝ
  hρ : 0 < ρ
  hρr : 4 * ρ < r
  K : Set (Fin 𝔇.N → ℂ)
  K' : Set (Fin 𝔇.N → ℂ)
  P : Triv 𝔇 s r K
  T : Triv 𝔇 s r K'
  mapsK : ∀ a ∈ closedBall s (2 * ρ), ∀ y ∈ K, P.φ a y ∈ K'
  reg : ∀ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s ≤ r →
    ∃ ξ : Fin 𝔇.N → ℂ, (∀ i, polyD (𝔇.eqs i) y ξ = 0) ∧ polyD 𝔇.U y ξ ≠ 0

namespace TubeSetup

variable (S : TubeSetup 𝔇 s)

theorem r_pos : 0 < S.r := by linarith [S.hρ, S.hρr]

/-- The transport `y ↦ φT (s + t a) (φP (s + t (s - U y)) y)`. -/
def mv (a : ℂ) (t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.T.φ (s + t * a) (S.P.φ (s + t * (s - MvPolynomial.eval y 𝔇.U)) y)

/-- The projection to `F_s`. -/
def proj (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ := S.P.φ (s + (s - MvPolynomial.eval y 𝔇.U)) y

theorem mv_zero (a : ℂ) : S.mv a 0 = _root_.id := by
  funext y; simp [mv, S.P.id, S.T.id]

theorem mv_one (a : ℂ) (y : Fin 𝔇.N → ℂ) : S.mv a 1 y = S.T.φ (s + a) (S.proj y) := by
  simp [mv, proj]

omit S in
theorem contDiff_evalU : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U :=
  (CtrlIso.contDiff_mvEval 𝔇.U).restrict_scalars ℝ

theorem contDiff_mv : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × ℝ × (Fin 𝔇.N → ℂ) => S.mv p.1 p.2.1 p.2.2 := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × ℝ × (Fin 𝔇.N → ℂ) =>
      S.P.φ (s + (p.2.1 : ℂ) * (s - MvPolynomial.eval p.2.2 𝔇.U)) p.2.2 := by
    refine S.P.smooth.comp (ContDiff.prodMk ?_ (by fun_prop))
    exact contDiff_const.add ((ofRealCLM.contDiff.comp (by fun_prop)).mul
      (contDiff_const.sub (contDiff_evalU.comp (by fun_prop))))
  refine S.T.smooth.comp (ContDiff.prodMk ?_ hP)
  exact contDiff_const.add ((ofRealCLM.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem contDiff_proj : ContDiff ℝ (⊤ : ℕ∞) S.proj := by
  have := S.contDiff_mv.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 𝔇.N → ℂ => ((0 : ℂ), (1 : ℝ), y))
  have e : (fun y => S.mv 0 1 y) = S.proj := by
    funext y; rw [S.mv_one]; simp [S.T.id]
  rw [← e]; exact this

theorem norm_sub_lt_r {y : Fin 𝔇.N → ℂ} (hy : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ) :
    MvPolynomial.eval y 𝔇.U ∈ ball s S.r := by
  rw [mem_ball]; linarith [S.hρ, S.hρr]

/-- **The transport stays in `Y`, moves `U` as prescribed and preserves `D`.** -/
theorem mv_spec {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K) (hy : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a : ℂ} (ha : ‖a‖ ≤ S.ρ) :
    S.mv a t y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → S.mv a t y ∈ 𝔇.D) ∧
      MvPolynomial.eval (S.mv a t y) 𝔇.U =
        s + (1 - t) * (MvPolynomial.eval y 𝔇.U - s) + t * a := by
  set u := MvPolynomial.eval y 𝔇.U with hu
  have hρ := S.hρ
  have hr := S.hρr
  have hdu : ‖u - s‖ < S.ρ := by rwa [← Complex.dist_eq]
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hnt : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1
  -- inner transport
  set a₁ := s + t * (s - u) with ha₁
  have ha₁b : a₁ ∈ closedBall s (2 * S.ρ) := by
    rw [mem_closedBall, Complex.dist_eq, ha₁, add_sub_cancel_left, norm_mul, norm_sub_rev]
    nlinarith [norm_nonneg (u - s)]
  have ha₁r : a₁ ∈ ball s S.r := by
    rw [mem_ball]; rw [mem_closedBall] at ha₁b; linarith
  have hy₁ := S.P.prop a₁ ha₁r y hyK
  have hU₁ : MvPolynomial.eval (S.P.φ a₁ y) 𝔇.U = u + (a₁ - s) :=
    S.P.evalU ha₁r hyK (S.norm_sub_lt_r hy)
  have hK₁ : S.P.φ a₁ y ∈ S.K' := S.mapsK a₁ ha₁b y hyK
  -- outer transport
  set a₂ := s + t * a with ha₂
  have ha₂r : a₂ ∈ ball s S.r := by
    rw [mem_ball, Complex.dist_eq, ha₂, add_sub_cancel_left, norm_mul]
    nlinarith [norm_nonneg a]
  have hu₁ : u + (a₁ - s) ∈ ball s S.r := by
    rw [mem_ball, Complex.dist_eq, ha₁]
    have : u + (s + t * (s - u) - s) - s = (1 - t) * (u - s) := by ring
    rw [this, norm_mul]
    have : ‖((1 : ℂ) - t)‖ ≤ 1 := by
      rw [show ((1 : ℂ) - t) = ((1 - t : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    nlinarith [norm_nonneg (u - s), norm_nonneg ((1 : ℂ) - t)]
  have hy₂ := S.T.prop a₂ ha₂r _ hK₁
  have hU₂ := ((hy₂.2.2 _ hu₁).2 hU₁)
  refine ⟨hy₂.1, fun hD => hy₂.2.1 (hy₁.2.1 hD), ?_⟩
  show MvPolynomial.eval (S.T.φ a₂ (S.P.φ a₁ y)) 𝔇.U = _
  rw [hU₂, ha₁, ha₂]; ring

theorem proj_spec {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K) (hy : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ) :
    S.proj y ∈ S.K' ∧ S.proj y ∈ 𝔇.F s ∧ (y ∈ 𝔇.D → S.proj y ∈ 𝔇.D) := by
  have hdu : ‖MvPolynomial.eval y 𝔇.U - s‖ < S.ρ := by rwa [← Complex.dist_eq]
  have ha : s + (s - MvPolynomial.eval y 𝔇.U) ∈ closedBall s (2 * S.ρ) := by
    rw [mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_sub_rev]; linarith [S.hρ]
  have har : s + (s - MvPolynomial.eval y 𝔇.U) ∈ ball s S.r := by
    rw [mem_ball]; rw [mem_closedBall] at ha; linarith [S.hρr, S.hρ]
  have h1 := S.P.prop _ har y hyK
  refine ⟨S.mapsK _ ha y hyK, ⟨h1.1, ?_⟩, h1.2.1⟩
  show MvPolynomial.eval (S.P.φ _ y) 𝔇.U = s
  rw [S.P.evalU har hyK (S.norm_sub_lt_r hy)]; ring

/-- Transport out of `F_s` along `T`. -/
theorem T_spec {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K') (hy : y ∈ 𝔇.F s) {a : ℂ} (ha : ‖a‖ ≤ S.ρ) :
    S.T.φ (s + a) y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → S.T.φ (s + a) y ∈ 𝔇.D) ∧
      MvPolynomial.eval (S.T.φ (s + a) y) 𝔇.U = s + a := by
  have har : s + a ∈ ball s S.r := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left]; linarith [S.hρr, S.hρ]
  have h1 := S.T.prop _ har y hyK
  refine ⟨h1.1, h1.2.1, ?_⟩
  have hs : MvPolynomial.eval y 𝔇.U ∈ ball s S.r := by
    rw [hy.2]; exact mem_ball_self S.r_pos
  rw [S.T.evalU har hyK hs, hy.2]; ring

end TubeSetup

end SemialgMoments.ArithVar.VarN.TubeOps
