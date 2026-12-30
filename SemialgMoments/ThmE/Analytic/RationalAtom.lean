module

public import SemialgMoments.ThmE.Analytic.ComplexData
public import SemialgMoments.ThmE.Analytic.AlgNils
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The data of Lemma complexdata for rational series

`atomData_rat`: a series with geometric coefficient bounds which satisfies `Q f = P` for
polynomials `P`, `Q ≠ 0` has the data of Lemma complexdata. The Nilsson germ of `1/Q` comes from
the algebraic germs of `AlgNils.lean`. This covers the moment series in `0` variables and the
diagonals in `0` variables (`atomData_moment_zero`, `atomData_diag_zero`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-- The algebraic equation `Q(z) w - 1 = 0` of `1/Q`. -/
def invEqn (Q : Polynomial ℂ) : Polynomial (Polynomial ℂ) := Polynomial.C Q * Polynomial.X - 1

theorem spec_invEqn (Q : Polynomial ℂ) (z : ℂ) :
    spec (invEqn Q) z = Polynomial.C (Q.eval z) * Polynomial.X - 1 := by
  simp [spec, invEqn]

theorem regular_invEqn {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    (Regular (invEqn Q))ᶜ ⊆ {z | Q.eval z = 0} := by
  intro z hz
  by_contra h
  apply hz
  have hdeg : (1 : Polynomial (Polynomial ℂ)).degree < (Polynomial.C Q * Polynomial.X).degree := by
    rw [Polynomial.degree_C_mul_X hQ, Polynomial.degree_one]; exact zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [invEqn, Polynomial.leadingCoeff_sub_of_degree_lt hdeg, Polynomial.leadingCoeff_C_mul_X]
    exact h
  · rw [spec_invEqn, Polynomial.separable_def]
    have hd : Polynomial.derivative (Polynomial.C (Q.eval z) * Polynomial.X - 1) =
        Polynomial.C (Q.eval z) := by simp
    rw [hd]
    exact ⟨0, Polynomial.C (Q.eval z)⁻¹, by
      rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1]⟩

theorem exists_pos_le_fin {α : Type*} {t : Set α} (ht : t.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ t, 0 < f x) : ∃ ε > 0, ∀ x ∈ t, ε ≤ f x := by
  rcases t.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
  · obtain ⟨x, hx, hmin⟩ := ht.toFinset.exists_min_image f (by simpa using h)
    exact ⟨f x, hf x (by simpa using hx), fun y hy => hmin y (by simpa using hy)⟩

/-- **Rational series.** -/
theorem atomData_rat {f : ℂ⟦X⟧} {C R : ℝ} (hR : 0 ≤ R) (hf : GBnd C R f) {P Q : Polynomial ℂ}
    (hQ : Q ≠ 0) (hrel : (Q : ℂ⟦X⟧) * f = P) : AtomData f := by
  set Sg : Set ℂ := {z | Q.eval z = 0}
  have hSg : Sg.Finite := Polynomial.finite_setOfPred_isRoot hQ
  obtain ⟨τ₁, hτ₁, hτ₁le⟩ := exists_pos_le_fin (hSg.sdiff (t := {0}))
    (f := fun r => ‖r‖) fun r hr => norm_pos_iff.2 hr.2
  set τ := min τ₁ (1 / (2 * (R + 1)))
  have hτ : 0 < τ := lt_min hτ₁ (by positivity)
  have hray : ∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg := fun s h0 h1 hs => by
    have := hτ₁le (s : ℂ) ⟨hs, by simpa using h0.ne'⟩
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    linarith [min_le_left τ₁ (1 / (2 * (R + 1)))]
  refine ⟨Sg, hSg, τ, hτ, hray, fun t₀ h0 h1 => ?_⟩
  have ht₀ : (t₀ : ℂ) ∉ Sg := hray t₀ h0 h1
  have hn : ‖(t₀ : ℂ)‖ = t₀ := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  set ρ := 2 * t₀
  have hρ : ‖(t₀ : ℂ)‖ < ρ := by rw [hn]; simp only [ρ]; linarith
  have hρR : ρ * R < 1 := by
    have h2 : t₀ < 1 / (2 * (R + 1)) := h1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    simp only [ρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have habs : AbsConv f ρ := hf.absConv hρ0 hρR hR
  -- the germ of `1/Q`
  have hQt : Q.eval (t₀ : ℂ) ≠ 0 := ht₀
  have hQev : ∀ᶠ z in 𝓝 (t₀ : ℂ), Q.eval z ≠ 0 :=
    (isOpen_ne_fun Q.continuous continuous_const).mem_nhds hQt
  have han : AnalyticAt ℂ (fun z => (Q.eval z)⁻¹) (t₀ : ℂ) :=
    (Q.differentiable.analyticAt _).inv hQt
  have hroot : ∀ᶠ z in 𝓝 (t₀ : ℂ), (spec (invEqn Q) z).eval ((Q.eval z)⁻¹) = 0 := by
    filter_upwards [hQev] with z hz
    rw [spec_invEqn]; simp [hz]
  set iQ : NR (t₀ : ℂ) hSg := algN hSg (regular_invEqn hQ) ht₀ han hroot
  have hiQ : rep (iQ : O Sg (t₀ : ℂ)) =ᶠ[𝓝 (t₀ : ℂ)] fun z => (Q.eval z)⁻¹ :=
    rep_mk (cont_of_root (regular_invEqn hQ) ht₀ han hroot)
  set x : NR (t₀ : ℂ) hSg := polyN hSg P * iQ
  have hx : rep (x : O Sg (t₀ : ℂ)) =ᶠ[𝓝 (t₀ : ℂ)] eval f := by
    have h1 : rep (x : O Sg (t₀ : ℂ)) =ᶠ[𝓝 (t₀ : ℂ)] fun z => P.eval z * (Q.eval z)⁻¹ :=
      (rep_mul _ _).trans ((rep_polyN' hSg P).mul hiQ)
    refine h1.trans ?_
    filter_upwards [hQev, (isOpen_lt continuous_norm continuous_const).mem_nhds hρ] with z hz hzρ
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hfz : AbsConv f ‖z‖ := AbsConv.mono_radius habs hz0 hzρ.le
    have e : eval ((Q : ℂ⟦X⟧) * f) z = eval (P : ℂ⟦X⟧) z := by rw [hrel]
    rw [eval_mul hz0 (AbsConv.polynomial hz0 Q) hfz le_rfl, eval_polynomial hz0 Q le_rfl,
      eval_polynomial hz0 P le_rfl] at e
    rw [← e]; field_simp
  have hmem : f ∈ CR (t₀ : ℂ) hSg ρ hρ := ⟨habs, x, hx⟩
  have hsum : sumN hSg hρ ⟨f, hmem⟩ = x := NR_ext hSg ((sumN_spec hSg hρ _).trans hx.symm)
  -- `1/Q` is fixed by continuation
  have hinv : iQ * polyN hSg Q = 1 := NR_ext hSg ((rep_mul _ _).trans ((hiQ.mul (rep_polyN' hSg Q)).trans
    (by
      have h1 : rep ((1 : NR (t₀ : ℂ) hSg) : O Sg (t₀ : ℂ)) =ᶠ[𝓝 (t₀ : ℂ)] 1 :=
        Germ.coe_eq.1 (rep_coe 1)
      filter_upwards [hQev, h1] with z hz hz1
      rw [hz1]; simp [hz])))
  have hfix : ∀ γ : Loop Sg (t₀ : ℂ), contEquivN hSg γ x = x := by
    intro γ
    have h2 : contEquivN hSg γ iQ * polyN hSg Q = 1 := by
      rw [← contEquivN_polyN hSg γ Q, ← map_mul, hinv, map_one]
    have h3 : contEquivN hSg γ iQ = iQ := by
      calc contEquivN hSg γ iQ = contEquivN hSg γ iQ * (iQ * polyN hSg Q) := by rw [hinv, mul_one]
        _ = iQ * (contEquivN hSg γ iQ * polyN hSg Q) := by ring
        _ = iQ := by rw [h2, mul_one]
    simp only [x, map_mul, contEquivN_polyN, h3]
  refine ⟨ρ, hρ, hmem, 1, ![x], by rw [hsum]; exact mem_cSpan hSg ![x] 0, fun γ i => ?_⟩
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
  rw [hfix]; exact mem_cSpan hSg ![x] 0

/-! ### Zero variables -/

theorem cubeMoment_zero (f h : MvPolynomial (Fin 0) ℂ) (m : ℕ) :
    cubeMoment 0 f h m =
      (MvPolynomial.eval Fin.elim0 f) ^ m * MvPolynomial.eval Fin.elim0 h := by
  have hIcc : Set.Icc (0 : Fin 0 → ℝ) 1 = Set.univ := Set.eq_univ_of_forall fun x =>
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) = MeasureTheory.Measure.dirac 0 := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty]
    congr 1; funext i; exact i.elim0
  have he : (fun i : Fin 0 => (((0 : Fin 0 → ℝ) i : ℝ) : ℂ)) = Fin.elim0 := funext fun i => i.elim0
  rw [cubeMoment, hIcc, MeasureTheory.Measure.restrict_univ, hvol, MeasureTheory.integral_dirac, he]

theorem atomData_moment_zero (f h : MvPolynomial (Fin 0) ℂ) : AtomData (momentSeries 0 f h) := by
  set a := MvPolynomial.eval Fin.elim0 f
  set b := MvPolynomial.eval Fin.elim0 h
  refine atomData_rat (l1_nonneg f) (gbnd_moment 0 f h) (P := Polynomial.C b)
    (Q := 1 - Polynomial.C a * Polynomial.X) ?_ ?_
  · intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  · ext n
    rw [momentSeries]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, map_sub]
    rcases n with _ | n
    · simp [cubeMoment_zero, a, b]
    · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [cubeMoment_zero, a, b, pow_succ]
      ring

theorem atomData_diag_zero (P Q : MvPolynomial (Fin 0) ℂ) : AtomData (diagSeries 0 P Q) := by
  set c := MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ)
    ((P : MvPowerSeries (Fin 0) ℂ) * (Q : MvPowerSeries (Fin 0) ℂ)⁻¹)
  have hd : diagSeries 0 P Q = PowerSeries.mk fun _ => c := by
    rw [diagSeries]; congr 1; funext m
    rw [show (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => m) = 0 from Subsingleton.elim _ _]
  rw [hd]
  refine atomData_rat (C := ‖c‖) (R := 1) zero_le_one (fun N => by simp) (P := Polynomial.C c)
    (Q := 1 - Polynomial.X) ?_ ?_
  · intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  · ext n
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, sub_mul,
      one_mul, map_sub]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul]; simp

/-! ### One variable -/

/-- The embedding `Fin 1 ↪ Unit`. -/
def eOne : Fin 1 ↪ Unit := ⟨fun _ => (), fun a b _ => Subsingleton.elim a b⟩

/-- `ℂ[[x]] → ℂ[[t]]`, renaming the variable. -/
def toPS : MvPowerSeries (Fin 1) ℂ →ₐ[ℂ] ℂ⟦X⟧ := MvPowerSeries.rename eOne

theorem coeff_toPS (g : MvPowerSeries (Fin 1) ℂ) (m : ℕ) :
    PowerSeries.coeff m (toPS g) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m) g := by
  rw [← MvPowerSeries.coeff_embDomain_rename eOne g]
  show MvPowerSeries.coeff (Finsupp.single () m) _ = _
  congr 2
  ext u
  simp [Finsupp.embDomain_apply, eOne]

/-- A polynomial in one variable as a polynomial in `t`. -/
def polyOne (P : MvPolynomial (Fin 1) ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m)) * Polynomial.X ^ m

theorem coe_polyOne (P : MvPolynomial (Fin 1) ℂ) :
    ((polyOne P : Polynomial ℂ) : ℂ⟦X⟧) = toPS (P : MvPowerSeries (Fin 1) ℂ) := by
  ext m
  rw [Polynomial.coeff_coe, coeff_toPS, MvPolynomial.coeff_coe, polyOne,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m (fun b _ hb => ite_eq_right (Ne.symm hb))]
  · rw [ite_eq_left rfl]
  · intro hm
    rw [ite_eq_left rfl]
    have hd : ∑ i ∈ (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m).support,
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m) i = m := by
      have h1 : (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m) = Finsupp.single 0 m := by
        refine Finsupp.ext fun j => ?_
        rw [Subsingleton.elim j 0]; simp
      rw [h1]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [Finsupp.support_single _ hm0]; simp
    have := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (f := P)
      (d := Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => m) (by rw [hd]; simpa using hm)
    rw [this]

theorem atomData_diag_one (P Q : MvPolynomial (Fin 1) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) :
    AtomData (diagSeries 1 P Q) := by
  have hd : diagSeries 1 P Q = toPS ((P : MvPowerSeries (Fin 1) ℂ) * (Q : MvPowerSeries (Fin 1) ℂ)⁻¹) := by
    ext m; rw [coeff_toPS, diagSeries, PowerSeries.coeff_mk]
  have hQ' : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin 1) ℂ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]; exact one_ne_zero
  refine atomData_rat (by positivity) (gbnd_diag P Q hQ) (P := polyOne P) (Q := polyOne Q) ?_ ?_
  · intro h0
    have h1 := congrArg (fun g : Polynomial ℂ => PowerSeries.coeff 0 (g : ℂ⟦X⟧)) h0
    simp only [coe_polyOne, coeff_toPS, Polynomial.coe_zero, map_zero] at h1
    apply hQ'
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    convert h1 using 2
    congr 1; exact Finsupp.ext fun _ => rfl
  · rw [hd, coe_polyOne, coe_polyOne, ← map_mul, ← mul_assoc, mul_comm (Q : MvPowerSeries (Fin 1) ℂ),
      mul_assoc, MvPowerSeries.mul_inv_cancel _ hQ', mul_one]

/-! ### The reduced atomic hypothesis -/

/-- **The geometric input of Lemma complexdata, reduced**: the data for moment series in at least
one variable and diagonals in at least two variables. The remaining atoms are rational. -/
def AtomHyp₁ : Prop :=
  (∀ n, 1 ≤ n → ∀ f h : MvPolynomial (Fin n) ℂ, AtomData (momentSeries n f h)) ∧
    (∀ n, 2 ≤ n → ∀ P Q : MvPolynomial (Fin n) ℂ, MvPolynomial.constantCoeff Q = 1 →
      AtomData (diagSeries n P Q))

theorem atomData_moment (h₁ : AtomHyp₁) (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) :
    AtomData (momentSeries n f h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact atomData_moment_zero f h
  · exact h₁.1 n hn f h

theorem atomData_diag (h₁ : AtomHyp₁) (n : ℕ) (P Q : MvPolynomial (Fin n) ℂ)
    (hQ : MvPolynomial.constantCoeff Q = 1) : AtomData (diagSeries n P Q) := by
  rcases n with _ | _ | n
  · exact atomData_diag_zero P Q
  · exact atomData_diag_one P Q hQ
  · exact h₁.2 _ (by omega) P Q hQ

theorem atomHyp_of_atomHyp₁ (h₁ : AtomHyp₁) : AtomHyp := fun Param c =>
  ⟨fun s hs => by
    rw [MSym.series, hs]; exact atomData_moment h₁ _ _ _,
   fun s hs => by
    rw [DSym.series, hs]
    exact atomData_diag h₁ _ _ _ (by rw [Tmpl.ev, MvPolynomial.constantCoeff_map, s.hQ, map_one])⟩

end SemialgMoments.ThmE.Analytic
