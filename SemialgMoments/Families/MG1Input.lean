module

public import SemialgMoments.Families.MG1
public import SemialgMoments.ThmE.Analytic.ComplexData
public import SemialgMoments.ThmE.Analytic.NilsExt
public import SemialgMoments.PolyThms

/-!
# Lemma mg(1) for the series of Theorem E

`mk_mem_CR`: the moment series of a presentation lies in the ring `CR` of absolutely convergent
series with Nilsson sums, for a finite set `S` of algebraic punctures and every base point
`0 < |t₀|` small. `msym_mem_CR`: the same for the parametrised moment series `MSym.series` of
Theorem E (derivatives included) at an algebraic point. This is the field `ser'` of
`ModelInput`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped PowerSeries
open SemialgMoments.PSEval SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete
open OAI.NumberTheory.Transcendence Problem26 SemialgMoments.ArithVar

namespace SemialgMoments.MG

/-- A power series converging on the disc of radius `ρ₀` converges absolutely on smaller discs. -/
theorem absConv_of_hasSum {M : ℕ → ℂ} {ρ₀ ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < ρ₀)
    (hG : ∀ t : ℂ, ‖t‖ < ρ₀ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) :
    AbsConv (PowerSeries.mk M) ρ := by
  set r : ℝ := (ρ + ρ₀) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrlt : ‖((r : ℝ) : ℂ)‖ < ρ₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le, hr]; linarith
  have hs := (hG _ hrlt).summable
  obtain ⟨C, hC⟩ := (hs.tendsto_atTop_zero.norm).bddAbove_range
  have hB : GBnd C r⁻¹ (PowerSeries.mk M) := by
    intro N
    have h1 : ‖M N * ((r : ℝ) : ℂ) ^ N‖ ≤ C := hC ⟨N, rfl⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
    rw [PowerSeries.coeff_mk, inv_pow]
    rw [le_mul_inv_iff₀ (pow_pos hr0 N)]
    exact h1
  refine hB.absConv hρ ?_ (inv_nonneg.2 hr0.le)
  rw [← div_eq_mul_inv, div_lt_one hr0, hr]; linarith

theorem eval_mk (M : ℕ → ℂ) (t : ℂ) : eval (PowerSeries.mk M) t = ∑' m, M m * t ^ m := by
  simp only [eval, PowerSeries.coeff_mk]

/-- **Lemma mg(1), series form.** -/
theorem mk_mem_CR {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      0 < ρ₀ ∧ ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        ∀ (ρ : ℝ) (hρ : ‖t₀‖ < ρ), ρ < ρ₀ → PowerSeries.mk M ∈ CR t₀ hS ρ hρ := by
  obtain ⟨S, hS, ρ₀, h0, hSa, hρ₀, hG, hN⟩ := mg1 hM
  refine ⟨S, hS, ρ₀, h0, hSa, hρ₀, fun t₀ ht₀ ht₀ρ => ?_⟩
  obtain ⟨hnS, φ, hφ⟩ := hN t₀ ht₀ ht₀ρ
  refine ⟨hnS, fun ρ hρ hρρ₀ => ⟨absConv_of_hasSum ((norm_nonneg _).trans hρ.le) hρρ₀ hG, φ, ?_⟩⟩
  refine hφ.trans (Eventually.of_forall fun t => ?_)
  exact (eval_mk M t).symm

/-- Derivatives stay in `CR`, on a smaller disc. -/
theorem cr_deriv {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} {ρ : ℝ} {hρ : ‖t₀‖ < ρ} {f : ℂ⟦X⟧}
    (hf : f ∈ CR t₀ hS ρ hρ) {ρ' : ℝ} (hρ' : ‖t₀‖ < ρ') (hρ'ρ : ρ' < ρ) :
    PowerSeries.derivative (R := ℂ) f ∈ CR t₀ hS ρ' hρ' := by
  have hρ'0 : 0 ≤ ρ' := (norm_nonneg _).trans hρ'.le
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  set x := sumN hS hρ ⟨f, hf⟩
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ0 hf.1
  have hrep : rep ((derivN hS x : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
      eval (PowerSeries.derivative (R := ℂ) f) := by
    have h1 : rep ((derivN hS x : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] _root_.deriv (eval f) :=
      (rep_derivO (x : O S t₀)).trans (sumN_spec hS hρ ⟨f, hf⟩).deriv
    refine h1.trans ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hρ'] with y hy
    refine (hC.hasDerivAt (inv_nonneg.2 hρ0.le) (lt_of_le_of_lt (norm_nonneg _) hρ') ?_ hy).deriv
    rw [← div_eq_mul_inv, div_lt_one hρ0]; exact hρ'ρ
  exact ⟨absConv_derivative hρ'0 hρ'ρ hf.1, derivN hS x, hrep⟩

theorem cr_dt {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} {ρ : ℝ} {hρ : ‖t₀‖ < ρ} {f : ℂ⟦X⟧}
    (hf : f ∈ CR t₀ hS ρ hρ) (e : ℕ) {ρ' : ℝ} (hρ' : ‖t₀‖ < ρ') (hρ'ρ : ρ' < ρ) :
    dt e f ∈ CR t₀ hS ρ' hρ' := by
  induction e generalizing ρ' with
  | zero => exact CR_anti hS hρ hρ' hρ'ρ.le hf
  | succ e ih =>
    have h1 : dt (e + 1) f = PowerSeries.derivative (R := ℂ) (dt e f) := by
      simp only [dt, Function.iterate_succ_apply']
    set ρ'' := (ρ' + ρ) / 2
    have h2 : ‖t₀‖ < ρ'' := by simp only [ρ'']; linarith
    rw [h1]
    exact cr_deriv hS (ih h2 (by simp only [ρ'']; linarith)) hρ' (by simp only [ρ'']; linarith)

/-! ### Cube moments with algebraic coefficients -/

theorem hasPres_cube {n : ℕ} {f h : MvPolynomial (Fin n) ℂ} (hf : ∀ s, f.coeff s ∈ KZ.Qbar)
    (hh : ∀ s, h.coeff s ∈ KZ.Qbar) : HasPres n (cubeMoment n f h) := by
  refine ⟨polyPair (r := 1) (n := fun _ => n) (fun _ => f) (fun _ => h) (fun _ => hf)
    (fun _ => hh), fun _ => le_rfl, fun m => ?_⟩
  rw [polyPair_moment]
  simp only [polyMoment, Fin.sum_univ_one, cubeMoment, evR]
  all_goals rfl

theorem aeval_mem_Qbar {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (q : MvPolynomial Param ℚ) : MvPolynomial.aeval c q ∈ KZ.Qbar := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (mem_algebraicClosure_iff.2 (hc i))

theorem ev_coeff_mem {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p)) {n : ℕ}
    (f : Tmpl Param n) (s : Fin n →₀ ℕ) : (f.ev c).coeff s ∈ KZ.Qbar := by
  have e : (f.ev c).coeff s = (MvPolynomial.aeval c) (f.coeff s) :=
    _root_.MvPolynomial.coeff_map _ _ _
  rw [e]
  exact aeval_mem_Qbar hc _

/-- **Lemma mg(1) for `MSym.series`.** -/
theorem msym_mem_CR {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    (s : MSym Param) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      0 < ρ₀ ∧ ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        ∀ (ρ : ℝ) (hρ : ‖t₀‖ < ρ), ρ < ρ₀ → s.series c ∈ CR t₀ hS ρ hρ := by
  obtain ⟨S, hS, ρ₀, h0, hSa, hρ₀, hN⟩ :=
    mk_mem_CR (n := s.n) (hasPres_cube (ev_coeff_mem hc s.f) (ev_coeff_mem hc s.h))
  refine ⟨S, hS, ρ₀, h0, hSa, hρ₀, fun t₀ ht₀ ht₀ρ => ⟨(hN t₀ ht₀ ht₀ρ).1, fun ρ hρ hρρ₀ => ?_⟩⟩
  set ρ₁ := (ρ + ρ₀) / 2
  have h1 : ‖t₀‖ < ρ₁ := by simp only [ρ₁]; linarith
  exact cr_dt hS ((hN t₀ ht₀ ht₀ρ).2 ρ₁ h1 (by simp only [ρ₁]; linarith)) s.e hρ
    (by simp only [ρ₁]; linarith)

/-! ### A common base point for finitely many series -/

/-- The conclusion of `mk_mem_CR` for a single series. -/
def MgGood (F : ℂ⟦X⟧) : Prop :=
  ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
    0 < ρ₀ ∧ ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
      ∀ (ρ : ℝ) (hρ : ‖t₀‖ < ρ), ρ < ρ₀ → F ∈ CR t₀ hS ρ hρ

theorem exists_pos_le {ι : Type*} [Finite ι] (ρf : ι → ℝ) (h : ∀ i, 0 < ρf i) :
    ∃ m > 0, ∀ i, m ≤ ρf i := by
  cases nonempty_fintype ι
  classical
  set T : Finset ℝ := insert 1 (Finset.univ.image ρf)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT, ?_, fun i => T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))⟩
  rw [gt_iff_lt, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact one_pos
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact h i

/-- **A common base point.** Finitely many series with the conclusion of Lemma mg(1) lie in one
ring `CR τ S ρ`, with `S` finite, algebraic, containing `0`, and the segment `(0, τ]` avoiding
`S`. -/
theorem common_CR {ι : Type*} [Finite ι] (F : ι → ℂ⟦X⟧) (hF : ∀ i, MgGood (F i)) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ), 0 < τ ∧ (∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S) ∧
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      ∃ (ρ : ℝ) (hρ : ‖(τ : ℂ)‖ < ρ), ∀ i, F i ∈ CR (τ : ℂ) hS ρ hρ := by
  choose Sf hSf ρf h0f hSaf hρf hNf using hF
  set S : Set ℂ := insert 0 (⋃ i, Sf i) with hSdef
  have hS : S.Finite := (Set.finite_iUnion hSf).insert 0
  have hsub : ∀ i, Sf i ⊆ S := fun i => (Set.subset_iUnion Sf i).trans (Set.subset_insert _ _)
  obtain ⟨m, hm0, hm⟩ := exists_pos_le ρf hρf
  have hcl : IsClosed (S \ {0}) := (hS.subset Set.sdiff_subset).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 (by simp)
  set μ := min m r with hμ
  have hμ0 : 0 < μ := lt_min hm0 hr
  set τ := μ / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S := by
    intro s hs hsτ hmem
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    apply hball _ ⟨hmem, hs0⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have : μ ≤ r := min_le_right _ _
    linarith
  have hρ : ‖(τ : ℂ)‖ < 3 * μ / 4 := by rw [hτn, hτ]; linarith
  refine ⟨S, hS, τ, hτ0, hray, Set.mem_insert _ _, ?_, 3 * μ / 4, hρ, fun i => ?_⟩
  · rintro p hp
    rcases Set.mem_insert_iff.1 hp with rfl | hp
    · exact isAlgebraic_zero
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp; exact hSaf i p hi
  · have hτρ : ‖(τ : ℂ)‖ < ρf i := by
      have : μ ≤ m := min_le_left _ _
      have := hm i
      rw [hτn, hτ]; linarith
    have hne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ0.ne'
    have h1 := (hNf i _ hne hτρ).2 (3 * μ / 4) hρ (by
      have : μ ≤ m := min_le_left _ _
      have := hm i
      linarith)
    exact CR_mono (hSf i) hS (hsub i) hρ h1

/-- **The field `ser'` of `ModelInput`** (Lemma mg(1) for the moment series of Theorem E), with
a common base point and punctures. -/
theorem ser'_input {Param : Type} {c : Param → ℂ} (hc : ∀ p, IsAlgebraic ℚ (c p))
    {ι' : Type} [Finite ι'] (s' : ι' → MSym Param) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ), 0 < τ ∧ (∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S) ∧
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      ∃ (ρ : ℝ) (hρ : ‖(τ : ℂ)‖ < ρ), ∀ i, (s' i).series c ∈ CR (τ : ℂ) hS ρ hρ :=
  common_CR _ fun i => msym_mem_CR hc (s' i)

end SemialgMoments.MG
