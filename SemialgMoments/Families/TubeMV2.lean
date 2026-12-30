module

public import SemialgMoments.Families.TubeMV1

/-!
# The tube argument, II: the sector homotopies, the squares and the arcs

With cutoffs `χ₁, χ₂` (supported in the slit plane), `L₂ w = log(w/ρ*)` and `L₁ w = log(-w/ρ*)`
near the relevant sets:

* `K₂ t y`, `K₁ t y`: transport `y` out along the log-polar contraction of `U y - s` to `+ρ*`,
  resp. `-ρ*` (prisms over the sectors avoiding the negative, resp. positive, real axis);
* `Qp`, `Qm`: two-parameter families from `K₂` (`σ = 0`) to `K₁` (`σ = 1`), above, resp. below,
  the real axis; at `t = 0` they are the identity, at `t = 1` the upper, resp. lower, arc;
* `Ap`, `Am`: the arcs `σ ↦ s + ρ* e^{± iπσ}` transported along `φT`.

All the boundary identities used later hold literally (`Qp_zero`, `Qp_one`, ...); the membership
lemmas (`K₂_spec`, ...) give `Y`, `D` and the avoidance of `F_s` on the relevant cube points.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {𝔇 : CubeDatum} {s : ℂ}

/-- A cutoff supported in the slit plane. -/
structure Cut where
  χ : ℂ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  supp : ∀ w ∉ slitPlane, χ =ᶠ[𝓝 w] 0

namespace TubeSetup

variable (S : TubeSetup 𝔇 s) (C₁ C₂ : Cut)

/-- The radius of the arcs. -/
def ρs : ℝ := 3 * S.ρ / 4

theorem ρs_pos : 0 < S.ρs := by unfold ρs; linarith [S.hρ]

theorem ρs_lt : S.ρs < S.ρ := by unfold ρs; linarith [S.hρ]

def L₂ (w : ℂ) : ℂ := lhat C₂.χ S.ρs w
def L₁ (w : ℂ) : ℂ := lhat C₁.χ S.ρs (-w)

def h₂ (t : ℝ) (w : ℂ) : ℂ := S.ρs * Complex.exp ((1 - t : ℂ) * S.L₂ C₂ w)
def h₁ (t : ℝ) (w : ℂ) : ℂ := -(S.ρs * Complex.exp ((1 - t : ℂ) * S.L₁ C₁ w))

def K₂ (t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.mv (S.h₂ C₂ t (MvPolynomial.eval y 𝔇.U - s)) t y
def K₁ (t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.mv (S.h₁ C₁ t (MvPolynomial.eval y 𝔇.U - s)) t y

def qp (σ t : ℝ) (w : ℂ) : ℂ := S.ρs * Complex.exp ((1 - t : ℂ) *
  ((1 - σ : ℂ) * S.L₂ C₂ w + σ * (S.L₁ C₁ w + Real.pi * I)) + t * σ * Real.pi * I)
def qm (σ t : ℝ) (w : ℂ) : ℂ := S.ρs * Complex.exp ((1 - t : ℂ) *
  ((1 - σ : ℂ) * (S.L₂ C₂ w + 2 * Real.pi * I) + σ * (S.L₁ C₁ w + Real.pi * I)) +
    t * ((1 - σ) * 2 * Real.pi + σ * Real.pi) * I)

def Qp (σ t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.mv (S.qp C₁ C₂ σ t (MvPolynomial.eval y 𝔇.U - s)) t y
def Qm (σ t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.mv (S.qm C₁ C₂ σ t (MvPolynomial.eval y 𝔇.U - s)) t y

def Ap (σ : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.T.φ (s + S.ρs * Complex.exp (σ * Real.pi * I)) y
def Am (σ : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  S.T.φ (s + S.ρs * Complex.exp (-(σ * Real.pi) * I)) y

/-! ## Literal identities -/

theorem K₂_zero : S.K₂ C₂ 0 = _root_.id := by
  funext y; simp only [K₂]; rw [S.mv_zero]

theorem K₁_zero : S.K₁ C₁ 0 = _root_.id := by
  funext y; simp only [K₁]; rw [S.mv_zero]

theorem K₂_one : S.K₂ C₂ 1 = fun y => S.T.φ (s + S.ρs) (S.proj y) := by
  funext y; simp only [K₂, h₂]; rw [S.mv_one]; simp

theorem K₁_one : S.K₁ C₁ 1 = fun y => S.T.φ (s + -S.ρs) (S.proj y) := by
  funext y; simp only [K₁, h₁]; rw [S.mv_one]; simp

theorem Qp_zero : S.Qp C₁ C₂ 0 = S.K₂ C₂ := by
  funext t y; simp only [Qp, K₂, qp, h₂]; congr 2; push_cast; ring_nf

theorem Qp_one : S.Qp C₁ C₂ 1 = S.K₁ C₁ := by
  funext t y
  simp only [Qp, K₁, qp, h₁]
  congr 1
  have : (1 - t : ℂ) * ((1 - ((1 : ℝ) : ℂ)) * S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) +
      ((1 : ℝ) : ℂ) * (S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I)) +
      t * ((1 : ℝ) : ℂ) * Real.pi * I =
      (1 - t : ℂ) * S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem Qp_t_zero : (fun σ => S.Qp C₁ C₂ σ 0) = fun _ => _root_.id := by
  funext σ y; simp only [Qp]; rw [S.mv_zero]

theorem Qp_t_one : (fun σ => S.Qp C₁ C₂ σ 1) = fun σ y => S.Ap σ (S.proj y) := by
  funext σ y; simp only [Qp, qp, Ap]; rw [S.mv_one]; congr 3; push_cast; ring_nf

theorem Qm_zero : S.Qm C₁ C₂ 0 = S.K₂ C₂ := by
  funext t y
  simp only [Qm, K₂, qm, h₂]
  congr 1
  have : (1 - t : ℂ) * ((1 - ((0 : ℝ) : ℂ)) * (S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) +
      2 * Real.pi * I) + ((0 : ℝ) : ℂ) * (S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I)) +
      t * ((1 - ((0 : ℝ) : ℂ)) * 2 * Real.pi + ((0 : ℝ) : ℂ) * Real.pi) * I =
      (1 - t : ℂ) * S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) + 2 * Real.pi * I := by push_cast; ring
  push_cast at this ⊢
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem Qm_one : S.Qm C₁ C₂ 1 = S.K₁ C₁ := by
  funext t y
  simp only [Qm, K₁, qm, h₁]
  congr 1
  have : (1 - t : ℂ) * ((1 - ((1 : ℝ) : ℂ)) * (S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) +
      2 * Real.pi * I) + ((1 : ℝ) : ℂ) * (S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I)) +
      t * ((1 - ((1 : ℝ) : ℂ)) * 2 * Real.pi + ((1 : ℝ) : ℂ) * Real.pi) * I =
      (1 - t : ℂ) * S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I := by push_cast; ring
  push_cast at this ⊢
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem Qm_t_zero : (fun σ => S.Qm C₁ C₂ σ 0) = fun _ => _root_.id := by
  funext σ y; simp only [Qm]; rw [S.mv_zero]

theorem Qm_t_one : (fun σ => S.Qm C₁ C₂ σ 1) = fun σ y => S.Am σ (S.proj y) := by
  funext σ y
  simp only [Qm, qm, Am]
  rw [S.mv_one]
  congr 3
  have : (1 - ((1 : ℝ) : ℂ)) * ((1 - (σ : ℂ)) * (S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) +
      2 * Real.pi * I) + σ * (S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) + Real.pi * I)) +
      ((1 : ℝ) : ℂ) * ((1 - σ) * 2 * Real.pi + σ * Real.pi) * I =
      -(σ * Real.pi) * I + 2 * Real.pi * I := by push_cast; ring
  push_cast at this ⊢
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ## Smoothness -/

theorem contDiff_L₂ : ContDiff ℝ (⊤ : ℕ∞) (S.L₂ C₂) := contDiff_lhat C₂.smooth C₂.supp S.ρs_pos

theorem contDiff_L₁ : ContDiff ℝ (⊤ : ℕ∞) (S.L₁ C₁) :=
  (contDiff_lhat C₁.smooth C₁.supp S.ρs_pos).comp contDiff_neg

omit S in
theorem contDiff_w : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U - s :=
  contDiff_evalU.sub contDiff_const

theorem contDiff_K₂ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => S.K₂ C₂ p.1 p.2 := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) =>
      (S.h₂ C₂ p.1 (MvPolynomial.eval p.2 𝔇.U - s), p.1, p.2) := by
    refine ContDiff.prodMk ?_ (contDiff_fst.prodMk contDiff_snd)
    simp only [h₂]
    refine contDiff_const.mul (Complex.contDiff_exp.comp (ContDiff.mul ?_ ?_))
    · exact contDiff_const.sub (ofRealCLM.contDiff.comp contDiff_fst)
    · exact (S.contDiff_L₂ C₂).comp (contDiff_w (s := s).comp contDiff_snd)
  exact S.contDiff_mv.comp h

theorem contDiff_K₁ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => S.K₁ C₁ p.1 p.2 := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) =>
      (S.h₁ C₁ p.1 (MvPolynomial.eval p.2 𝔇.U - s), p.1, p.2) := by
    refine ContDiff.prodMk ?_ (contDiff_fst.prodMk contDiff_snd)
    simp only [h₁]
    refine (contDiff_const.mul (Complex.contDiff_exp.comp (ContDiff.mul ?_ ?_))).neg
    · exact contDiff_const.sub (ofRealCLM.contDiff.comp contDiff_fst)
    · exact (S.contDiff_L₁ C₁).comp (contDiff_w (s := s).comp contDiff_snd)
  exact S.contDiff_mv.comp h

theorem contDiff_Qp :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => S.Qp C₁ C₂ p.1 p.2.1 p.2.2 := by
  have hw := contDiff_w (s := s).comp (contDiff_snd.comp contDiff_snd :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => p.2.2)
  have hσ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => ((p.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => ((p.2.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) =>
      (S.qp C₁ C₂ p.1 p.2.1 (MvPolynomial.eval p.2.2 𝔇.U - s), p.2.1, p.2.2) := by
    refine ContDiff.prodMk ?_ ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd))
    simp only [qp]
    refine contDiff_const.mul (Complex.contDiff_exp.comp ?_)
    refine ContDiff.add (ContDiff.mul (contDiff_const.sub ht) (ContDiff.add
      (ContDiff.mul (contDiff_const.sub hσ) ((S.contDiff_L₂ C₂).comp hw))
      (ContDiff.mul hσ (((S.contDiff_L₁ C₁).comp hw).add contDiff_const)))) ?_
    exact ((ht.mul hσ).mul contDiff_const).mul contDiff_const
  exact S.contDiff_mv.comp h

theorem contDiff_Qm :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => S.Qm C₁ C₂ p.1 p.2.1 p.2.2 := by
  have hw := contDiff_w (s := s).comp (contDiff_snd.comp contDiff_snd :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => p.2.2)
  have hσ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => ((p.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) => ((p.2.1 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × (Fin 𝔇.N → ℂ) =>
      (S.qm C₁ C₂ p.1 p.2.1 (MvPolynomial.eval p.2.2 𝔇.U - s), p.2.1, p.2.2) := by
    refine ContDiff.prodMk ?_ ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd))
    simp only [qm]
    refine contDiff_const.mul (Complex.contDiff_exp.comp ?_)
    refine ContDiff.add (ContDiff.mul (contDiff_const.sub ht) (ContDiff.add
      (ContDiff.mul (contDiff_const.sub hσ) (((S.contDiff_L₂ C₂).comp hw).add contDiff_const))
      (ContDiff.mul hσ (((S.contDiff_L₁ C₁).comp hw).add contDiff_const)))) ?_
    refine ContDiff.mul (ht.mul (ContDiff.add ?_ ?_)) contDiff_const
    · exact ((contDiff_const.sub hσ).mul contDiff_const).mul contDiff_const
    · exact hσ.mul contDiff_const
  exact S.contDiff_mv.comp h

theorem contDiff_Ap : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => S.Ap p.1 p.2 := by
  refine S.T.smooth.comp (ContDiff.prodMk ?_ contDiff_snd)
  exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
    (((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).mul contDiff_const)))

theorem contDiff_Am : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => S.Am p.1 p.2 := by
  refine S.T.smooth.comp (ContDiff.prodMk ?_ contDiff_snd)
  exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
    ((((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).neg).mul contDiff_const)))

end TubeSetup

end SemialgMoments.ArithVar.VarN.TubeOps
