module

public import SemialgMoments.ThmE.Analytic.SeriesBound
public import SemialgMoments.ThmE.Coeff

/-!
# Locally uniform geometric bounds for polynomial families

`LGB F`: near every point `c₀` of the parameter space, the series `F c` have a common geometric
coefficient bound. This holds for the moment series (`|∫ f^m h| ≤ ‖f‖₁^m ‖h‖₁` on the cube), for
the diagonals (`1/Q = 1 + (1 - Q)/Q` gives `|coeff_α (1/Q)| ≤ max(1, ‖1 - Q‖₁)^{|α|}`), and is
stable under the ring operations and `d/dt`; hence for all polynomial families (`lgb_fval`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex MeasureTheory
open scoped PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.PSEval SemialgMoments.ThmE.Concrete
open PowerSeries (coeff)

/-! ### The `ℓ¹` norm of a polynomial -/

/-- The sum of the absolute values of the coefficients. -/
def l1 {σ : Type*} (f : MvPolynomial σ ℂ) : ℝ := ∑ d ∈ f.support, ‖f.coeff d‖

theorem l1_nonneg {σ : Type*} (f : MvPolynomial σ ℂ) : 0 ≤ l1 f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eval_le_l1 {n : ℕ} (f : MvPolynomial (Fin n) ℂ) {x : Fin n → ℂ}
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖MvPolynomial.eval x f‖ ≤ l1 f := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)

/-- **Moment coefficients.** -/
theorem norm_cubeMoment_le (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    ‖cubeMoment n f h m‖ ≤ l1 h * l1 f ^ m := by
  unfold cubeMoment
  have hvol : volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  have hb : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1,
      ‖(MvPolynomial.eval (fun i => (x i : ℂ)) f) ^ m * MvPolynomial.eval (fun i => (x i : ℂ)) h‖
        ≤ l1 h * l1 f ^ m := by
    intro x hx
    have hx1 : ∀ i, ‖((x i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]; exact hx.2 i
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (norm_eval_le_l1 h hx1) (pow_le_pow_left₀ (norm_nonneg _)
      (norm_eval_le_l1 f hx1) m) (by positivity) (l1_nonneg h)
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (by rw [hvol]; simp) hb
  rwa [Measure.real, hvol, ENNReal.toReal_one, mul_one] at this

theorem gbnd_moment (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) :
    GBnd (l1 h) (l1 f) (momentSeries n f h) := fun m => by
  rw [momentSeries, PowerSeries.coeff_mk]; exact norm_cubeMoment_le n f h m

/-! ### Diagonals -/

section Diag

variable {n : ℕ}

theorem sum_antidiag_le_l1 (q : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, ‖q.coeff p.1‖ ≤ l1 q := by
  classical
  rw [← Finset.sum_image (g := Prod.fst) (f := fun β => ‖q.coeff β‖) (fun p hp p' hp' h => by
    have e1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have e2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp'
    ext1
    · exact h
    · have : p.2 = p'.2 := by
        have := e1.trans e2.symm
        rw [h] at this
        exact add_left_cancel this
      exact this)]
  rw [← Finset.sum_filter_of_ne (p := fun β => β ∈ q.support) (fun β _ hβ => by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hβ (by rw [h, norm_zero]))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ => (Finset.mem_filter.1 hβ).2)
    fun _ _ _ => norm_nonneg _

/-- **Coefficients of `1/Q`.** -/
theorem norm_coeff_inv_le (Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    (α : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff α ((Q : MvPowerSeries (Fin n) ℂ)⁻¹)‖ ≤
      max 1 (l1 (1 - Q)) ^ (Finsupp.degree α) := by
  classical
  set K := max 1 (l1 (1 - Q))
  set G := (Q : MvPowerSeries (Fin n) ℂ)⁻¹
  have hc1 : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) ℂ) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]
  have hQG : (Q : MvPowerSeries (Fin n) ℂ) * G = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by rw [hc1]; exact one_ne_zero)
  have hrec : G = 1 + ((1 - Q : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) * G := by
    have : ((1 - Q : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) =
        1 - (Q : MvPowerSeries (Fin n) ℂ) := by
      ext β
      rw [MvPolynomial.coeff_coe, map_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_coe,
        MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
      split_ifs <;> simp_all
    rw [this, sub_mul, one_mul, hQG]; ring
  have hq0 : (1 - Q).coeff 0 = 0 := by
    rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, ← MvPolynomial.constantCoeff_eq, hQ,
      sub_self]
  have hK1 : 1 ≤ K := le_max_left _ _
  induction h : Finsupp.degree α using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    rw [hrec, map_add, MvPowerSeries.coeff_mul]
    by_cases hα : α = 0
    · subst hα
      rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
      simp only [MvPolynomial.coeff_coe, hq0, zero_mul, add_zero, MvPowerSeries.coeff_one,
        ite_true, norm_one]
      exact one_le_pow₀ hK1
    · rw [MvPowerSeries.coeff_one, ite_eq_right hα, zero_add]
      have hd : 0 < d := by
        rw [← h]; by_contra h0; push Not at h0
        exact hα ((Finsupp.degree_eq_zero_iff α).1 (by omega))
      have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          ‖MvPowerSeries.coeff p.1 ((1 - Q : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) *
            MvPowerSeries.coeff p.2 G‖ ≤ ‖(1 - Q).coeff p.1‖ * K ^ (d - 1) := by
        intro p hp
        rw [norm_mul, MvPolynomial.coeff_coe]
        by_cases hp1 : p.1 = 0
        · rw [hp1, hq0, norm_zero, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hsum := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
          rw [map_add, h] at hsum
          have hp1' : 0 < Finsupp.degree p.1 := by
            by_contra h0; push Not at h0
            exact hp1 ((Finsupp.degree_eq_zero_iff _).1 (by omega))
          refine (ih _ (by omega) p.2 rfl).trans ?_
          exact pow_le_pow_right₀ hK1 (by omega)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
      rw [← Finset.sum_mul]
      calc (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, ‖(1 - Q).coeff p.1‖) * K ^ (d - 1)
          ≤ K * K ^ (d - 1) := mul_le_mul_of_nonneg_right
            ((sum_antidiag_le_l1 _ α).trans (le_max_right _ _)) (by positivity)
        _ = K ^ d := by rw [← pow_succ']; congr 1; omega


theorem gbnd_diag (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) :
    GBnd (l1 P) (max 1 (l1 (1 - Q)) ^ n) (diagSeries n P Q) := fun m => by
  classical
  set K := max 1 (l1 (1 - Q))
  have hK1 : 1 ≤ K := le_max_left _ _
  set α := Finsupp.equivFunOnFinite.symm fun _ : Fin n => m
  have hdeg : Finsupp.degree α = n * m := by
    rw [Finsupp.degree_eq_sum]; simp [α]
  rw [diagSeries, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      ‖MvPowerSeries.coeff p.1 (P : MvPowerSeries (Fin n) ℂ) *
        MvPowerSeries.coeff p.2 ((Q : MvPowerSeries (Fin n) ℂ)⁻¹)‖ ≤ ‖P.coeff p.1‖ * K ^ (n * m) := by
    intro p hp
    rw [norm_mul, MvPolynomial.coeff_coe]
    refine mul_le_mul_of_nonneg_left ((norm_coeff_inv_le Q hQ p.2).trans
      (pow_le_pow_right₀ hK1 ?_)) (norm_nonneg _)
    have hsum := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add, hdeg] at hsum
    omega
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (sum_antidiag_le_l1 P α) (by positivity)

end Diag

/-! ### Locally uniform bounds on the parameter space -/

section LGB

variable {Param : Type}

theorem cont_aeval' {s : Type} (a : MvPolynomial s ℚ) :
    Continuous fun y : s → ℂ => MvPolynomial.aeval y a := by
  have : (fun y : s → ℂ => MvPolynomial.aeval y a) =
      fun y => MvPolynomial.eval y (MvPolynomial.map (algebraMap ℚ ℂ) a) := by
    funext y; rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _

/-- Locally uniform geometric bounds. -/
def LGB (F : (Param → ℂ) → ℂ⟦X⟧) : Prop :=
  ∀ c₀ : Param → ℂ, ∃ C R : ℝ, 1 ≤ R ∧ ∀ᶠ c in 𝓝 c₀, GBnd C R (F c)

variable {F G : (Param → ℂ) → ℂ⟦X⟧}

theorem LGB.add (hF : LGB F) (hG : LGB G) : LGB fun c => F c + G c := fun c₀ => by
  obtain ⟨C, R, hR, h1⟩ := hF c₀
  obtain ⟨D, R', hR', h2⟩ := hG c₀
  refine ⟨C + D, max R R', le_max_of_le_left hR, ?_⟩
  filter_upwards [h1, h2] with c hc hc'
  exact (hc.mono le_rfl (by linarith) (le_max_left _ _)).add
    (hc'.mono le_rfl (by linarith) (le_max_right _ _))

theorem LGB.mul (hF : LGB F) (hG : LGB G) : LGB fun c => F c * G c := fun c₀ => by
  obtain ⟨C, R, hR, h1⟩ := hF c₀
  obtain ⟨D, R', hR', h2⟩ := hG c₀
  refine ⟨C * D, 2 * max R R', by linarith [le_max_left R R'], ?_⟩
  filter_upwards [h1, h2] with c hc hc'
  exact (hc.mono le_rfl (by linarith) (le_max_left _ _)).mul (by positivity)
    (hc'.mono le_rfl (by linarith) (le_max_right _ _))

theorem LGB.one : LGB fun _ : Param → ℂ => (1 : ℂ⟦X⟧) := fun _ =>
  ⟨1, 1, le_rfl, Eventually.of_forall fun _ => by
    simpa using GBnd.const (R := 1) zero_le_one 1⟩

theorem LGB.algMap (a : ℚ) : LGB fun _ : Param → ℂ => algebraMap ℚ ℂ⟦X⟧ a := fun _ =>
  ⟨‖(a : ℂ)‖, 1, le_rfl, Eventually.of_forall fun _ => by
    have := GBnd.const (R := 1) zero_le_one (a : ℂ)
    rwa [show PowerSeries.C (a : ℂ) = algebraMap ℚ ℂ⟦X⟧ a by
      rw [IsScalarTower.algebraMap_apply ℚ ℂ ℂ⟦X⟧]; rfl] at this⟩

theorem LGB.X : LGB fun _ : Param → ℂ => (PowerSeries.X : ℂ⟦X⟧) := fun _ =>
  ⟨1, 1, le_rfl, Eventually.of_forall fun _ => GBnd.X le_rfl⟩

theorem LGB.param (p : Param) : LGB fun c : Param → ℂ => PowerSeries.C (c p) := fun c₀ => by
  refine ⟨‖c₀ p‖ + 1, 1, le_rfl, ?_⟩
  have hc : ContinuousAt (fun c : Param → ℂ => ‖c p‖) c₀ :=
    (continuous_norm.comp (continuous_apply p)).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one ‖c₀ p‖))] with c hcp
  exact (GBnd.const zero_le_one (c p)).mono hcp.le zero_le_one le_rfl

theorem LGB.pow (hF : LGB F) (k : ℕ) : LGB fun c => F c ^ k := by
  induction k with
  | zero => simpa using (LGB.one (Param := Param))
  | succ k ih => simpa [pow_succ] using ih.mul hF

theorem LGB.sum {ι : Type*} (s : Finset ι) (F : ι → (Param → ℂ) → ℂ⟦X⟧) (h : ∀ i ∈ s, LGB (F i)) :
    LGB fun c => ∑ i ∈ s, F i c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c₀; exact ⟨0, 1, le_rfl, Eventually.of_forall fun _ N => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LGB.prod {ι : Type*} (s : Finset ι) (F : ι → (Param → ℂ) → ℂ⟦X⟧) (h : ∀ i ∈ s, LGB (F i)) :
    LGB fun c => ∏ i ∈ s, F i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LGB.one (Param := Param))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LGB.dt (hF : LGB F) (e : ℕ) : LGB fun c => Concrete.dt e (F c) := fun c₀ => by
  obtain ⟨C, R, hR, h1⟩ := hF c₀
  -- the bounds of `GBnd.dt` depend only on `C` and `R`
  have key : ∀ k : ℕ, ∃ C' R' : ℝ, R ≤ R' ∧ ∀ f : ℂ⟦X⟧, GBnd C R f → GBnd C' R' (Concrete.dt k f) := by
    intro k
    induction k with
    | zero => exact ⟨C, R, le_rfl, fun f hf => hf⟩
    | succ k ih =>
      obtain ⟨C', R', hle, h⟩ := ih
      refine ⟨C' * R', 2 * R', by linarith, fun f hf => ?_⟩
      have : Concrete.dt (k + 1) f = PowerSeries.derivative (R := ℂ) (Concrete.dt k f) := by
        simp only [Concrete.dt, Function.iterate_succ_apply']
      rw [this]; exact (h f hf).derivative (by linarith)
  obtain ⟨C', R', hle, h⟩ := key e
  exact ⟨C', R', by linarith, h1.mono fun c hc => h _ hc⟩

/-- `l1` of the evaluation of a template is bounded by a continuous function of the point. -/
theorem l1_ev_le {n : ℕ} (f : Tmpl Param n) (c : Param → ℂ) :
    l1 (f.ev c) ≤ ∑ d ∈ f.support, ‖MvPolynomial.aeval c (f.coeff d)‖ := by
  unfold l1 Tmpl.ev
  refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_map_subset _ _)
    fun _ _ _ => norm_nonneg _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
  rw [MvPolynomial.coeff_map]; rfl

theorem eventually_l1_le {n : ℕ} (f : Tmpl Param n) (c₀ : Param → ℂ) :
    ∃ B, ∀ᶠ c in 𝓝 c₀, l1 (f.ev c) ≤ B := by
  set g : (Param → ℂ) → ℝ := fun c => ∑ d ∈ f.support, ‖MvPolynomial.aeval c (f.coeff d)‖
  have hg : Continuous g := continuous_finsetSum _ fun d _ => (cont_aeval' _).norm
  refine ⟨g c₀ + 1, ?_⟩
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds (lt_add_one (g c₀)))] with c hc
  exact (l1_ev_le f c).trans hc.le

theorem LGB.moment {n : ℕ} (f h : Tmpl Param n) :
    LGB fun c => momentSeries n (f.ev c) (h.ev c) := fun c₀ => by
  obtain ⟨B, hB⟩ := eventually_l1_le f c₀
  obtain ⟨B', hB'⟩ := eventually_l1_le h c₀
  refine ⟨B', max B 1, le_max_right _ _, ?_⟩
  filter_upwards [hB, hB'] with c hc hc'
  exact (gbnd_moment n _ _).mono hc' (l1_nonneg _) (hc.trans (le_max_left _ _))

theorem LGB.diag {n : ℕ} (P Q : Tmpl Param n) (hQ : MvPolynomial.constantCoeff Q = 1) :
    LGB fun c => diagSeries n (P.ev c) (Q.ev c) := fun c₀ => by
  obtain ⟨B, hB⟩ := eventually_l1_le P c₀
  obtain ⟨B', hB'⟩ := eventually_l1_le (1 - Q) c₀
  refine ⟨B, max B' 1 ^ n, one_le_pow₀ (le_max_right _ _), ?_⟩
  filter_upwards [hB, hB'] with c hc hc'
  have hQc : MvPolynomial.constantCoeff (Q.ev c) = 1 := by
    rw [Tmpl.ev, MvPolynomial.constantCoeff_map, hQ, map_one]
  have h1 : (1 - Q).ev c = 1 - Q.ev c := by simp [Tmpl.ev]
  refine (gbnd_diag _ _ hQc).mono hc (by positivity) (pow_le_pow_left₀ (by positivity) ?_ n)
  rw [← h1]
  exact max_le (le_max_right _ _) (hc'.trans (le_max_left _ _))

theorem LGB.varVal (v : Var Param) : LGB fun c => varVal c v := by
  rcases v with p | _ | s | s
  · exact LGB.param p
  · exact LGB.X
  · exact (LGB.moment s.f s.h).dt s.e
  · exact (LGB.diag s.P s.Q s.hQ).dt s.e

/-- **All polynomial families have locally uniform geometric bounds.** -/
theorem lgb_fval (W : Fam Param) : LGB fun c => fval c W := by
  have e : ∀ c, fval c W = ∑ d ∈ W.support, algebraMap ℚ ℂ⟦X⟧ (W.coeff d) *
      ∏ v ∈ d.support, varVal c v ^ d v := fun c => by
    rw [fval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp only [e]
  exact LGB.sum _ _ fun d _ => (LGB.algMap _).mul (LGB.prod _ _ fun v _ => (LGB.varVal v).pow _)

end LGB

end SemialgMoments.ThmE.Analytic
