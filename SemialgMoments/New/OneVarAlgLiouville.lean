module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Algebraic + holomorphic off a finite set ⟹ rational

`exists_rational_of_algebraic_off_finite`: a function holomorphic on the complement of a finite
set `S ⊆ ℂ` satisfying a nontrivial polynomial equation `P(z, f z) = 0` off `S` is rational.

Helper results: `algLiou_root_bound` (Cauchy root bound for monic equations),
`algLiou_removable` (removable singularities at a finite set under a continuous majorant),
`algLiou_polynomial_of_growth` (Liouville's theorem with polynomial growth).
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace SemialgMoments.OneVar

/-- Cauchy's root bound for a monic polynomial equation. -/
theorem algLiou_root_bound {d : ℕ} {b : ℕ → ℂ} {y : ℂ}
    (h : y ^ (d + 1) + ∑ j ∈ Finset.range (d + 1), b j * y ^ j = 0) :
    ‖y‖ ≤ 1 + ∑ j ∈ Finset.range (d + 1), ‖b j‖ := by
  have hB : 0 ≤ ∑ j ∈ Finset.range (d + 1), ‖b j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · linarith
  · have h2 : ‖y‖ ^ (d + 1) ≤ (∑ j ∈ Finset.range (d + 1), ‖b j‖) * ‖y‖ ^ d := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow]
      gcongr
      · exact h1.le
      · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h3 : 0 < ‖y‖ ^ d := by positivity
    rw [pow_succ'] at h2
    linarith [le_of_mul_le_mul_right h2 h3]

/-- Removable singularities at a finite set: a function differentiable off a finite set `S` and
dominated there by a continuous function extends to an entire function with the same bound. -/
theorem algLiou_removable {S : Set ℂ} (hS : S.Finite) {h : ℂ → ℂ} {g : ℂ → ℝ}
    (hg : Continuous g) (hd : ∀ z, z ∉ S → DifferentiableAt ℂ h z)
    (hb : ∀ z, z ∉ S → ‖h z‖ ≤ g z) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, z ∉ S → H z = h z) ∧ ∀ z, ‖H z‖ ≤ g z := by
  classical
  let H : ℂ → ℂ := fun z => if z ∈ S then limUnder (𝓝[≠] z) h else h z
  have hHoff : ∀ z, z ∉ S → H z = h z := fun z hz => by simp [H, hz]
  have hU1 : ∀ c : ℂ, ∀ᶠ z in 𝓝 c, z ∉ S \ {c} := fun c =>
    (hS.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have hHd : Differentiable ℂ H := by
    intro c
    have hU2 : ∀ᶠ z in 𝓝 c, g z < g c + 1 :=
      hg.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨U, hUsub, hUo, hcU⟩ := mem_nhds_iff.1 ((hU1 c).and hU2)
    have hUS : ∀ z ∈ U, z ≠ c → z ∉ S := fun z hz hzc hzS => (hUsub hz).1 ⟨hzS, hzc⟩
    by_cases hc : c ∈ S
    · have key : DifferentiableOn ℂ (Function.update h c (limUnder (𝓝[≠] c) h)) U := by
        refine Complex.differentiableOn_update_limUnder_of_bddAbove (hUo.mem_nhds hcU)
          (fun z hz => (hd z (hUS z hz.1 hz.2)).differentiableWithinAt) ?_
        refine ⟨g c + 1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (hb z (hUS z hz.1 hz.2)).trans (hUsub hz.1).2.le
      refine (key.differentiableAt (hUo.mem_nhds hcU)).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hcU] with z hz
      by_cases hzc : z = c
      · subst hzc; simp [H, hc]
      · simp [H, hUS z hz hzc, Function.update_of_ne hzc]
    · refine (hd c hc).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hcU] with z hz
      by_cases hzc : z = c
      · subst hzc; exact hHoff _ hc
      · exact hHoff _ (hUS z hz hzc)
  refine ⟨H, hHd, hHoff, fun c => ?_⟩
  by_cases hc : c ∈ S
  · have h1 : Tendsto (fun z => ‖H z‖) (𝓝[≠] c) (𝓝 ‖H c‖) :=
      ((hHd c).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[≠] c) (𝓝 (g c)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU1 c), self_mem_nhdsWithin]
      with z hz hzc
    have hzS : z ∉ S := fun hzS => hz ⟨hzS, hzc⟩
    rw [hHoff z hzS]; exact hb z hzS
  · rw [hHoff c hc]; exact hb c hc

/-- **Liouville's theorem with polynomial growth**: an entire function bounded by
`C * (1 + ‖z‖) ^ N` is a polynomial. -/
theorem algLiou_polynomial_of_growth (N : ℕ) : ∀ (H : ℂ → ℂ) (C : ℝ), Differentiable ℂ H →
    (∀ z, ‖H z‖ ≤ C * (1 + ‖z‖) ^ N) → ∃ A : ℂ[X], ∀ z, H z = A.eval z := by
  induction N with
  | zero =>
    intro H C hH hb
    refine ⟨Polynomial.C (H 0), fun z => ?_⟩
    rw [eval_C]
    refine hH.apply_eq_apply_of_bounded ?_ z 0
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    simpa using hb w
  | succ N ih =>
    intro H C hH hb
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hb 0)
      simpa using this
    have hGd : Differentiable ℂ (dslope H 0) := by
      have := (Complex.differentiableOn_dslope (f := H) (s := Set.univ) (c := 0) Filter.univ_mem).2
        hH.differentiableOn
      exact fun z => this.differentiableAt Filter.univ_mem
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hGd.continuous.continuousOn
    obtain ⟨A, hA⟩ := ih (dslope H 0) (2 * C + ‖H 0‖ + |M|) hGd (by
      intro z
      have hone : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · have h1 : ‖dslope H 0 z‖ ≤ M := hM z (by simpa using hz)
        have h2 : M ≤ |M| := le_abs_self M
        have h3 : |M| * 1 ≤ |M| * (1 + ‖z‖) ^ N := by gcongr
        have h4 : 0 ≤ (2 * C + ‖H 0‖) * (1 + ‖z‖) ^ N := by positivity
        nlinarith
      · have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
        have hzpos : 0 < ‖z‖ := by linarith
        rw [dslope_of_ne _ hz0, slope_def_field, norm_div, sub_zero, div_le_iff₀ hzpos]
        have h1 : ‖H z - H 0‖ ≤ C * (1 + ‖z‖) ^ (N + 1) + ‖H 0‖ :=
          (norm_sub_le _ _).trans (by linarith [hb z])
        have h2 : C * (1 + ‖z‖) ^ (N + 1) ≤ 2 * C * (1 + ‖z‖) ^ N * ‖z‖ := by
          have : C * (1 + ‖z‖) ^ N * (1 + ‖z‖) ≤ C * (1 + ‖z‖) ^ N * (2 * ‖z‖) := by
            gcongr; linarith
          rw [pow_succ]; linarith
        have h3 : ‖H 0‖ ≤ ‖H 0‖ * (1 + ‖z‖) ^ N * ‖z‖ := by
          have : ‖H 0‖ * 1 * 1 ≤ ‖H 0‖ * (1 + ‖z‖) ^ N * ‖z‖ := by gcongr
          linarith
        have h4 : 0 ≤ |M| * (1 + ‖z‖) ^ N * ‖z‖ := by positivity
        nlinarith)
    refine ⟨Polynomial.C (H 0) + X * A, fun z => ?_⟩
    have := sub_smul_dslope H 0 z
    rw [eval_add, eval_C, eval_mul, eval_X, ← hA z]
    rw [sub_zero, smul_eq_mul] at this
    linear_combination -this

/-- A polynomial has polynomial growth. -/
theorem algLiou_poly_growth (p : ℂ[X]) :
    ∀ z : ℂ, ‖p.eval z‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) *
      (1 + ‖z‖) ^ p.natDegree := by
  intro z
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := by gcongr; linarith
  have h2 : (1 + ‖z‖) ^ i ≤ (1 + ‖z‖) ^ p.natDegree :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi'
  gcongr
  exact h1.trans h2

/-- A finite sum of norms of polynomials has polynomial growth. -/
theorem algLiou_sum_growth (c : ℕ → ℂ[X]) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, 1 + ∑ j ∈ Finset.range n, ‖(c j).eval z‖ ≤ C * (1 + ‖z‖) ^ N := by
  induction n with
  | zero => exact ⟨1, 0, fun z => by simp⟩
  | succ n ih =>
    obtain ⟨C, N, h⟩ := ih
    set C₂ := ∑ i ∈ Finset.range ((c n).natDegree + 1), ‖(c n).coeff i‖ with hC₂
    have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨|C| + C₂, N + (c n).natDegree, fun z => ?_⟩
    rw [Finset.sum_range_succ, ← add_assoc]
    have hb : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have h1 := h z
    have h2 := algLiou_poly_growth (c n) z
    have h3 : C * (1 + ‖z‖) ^ N ≤ |C| * (1 + ‖z‖) ^ (N + (c n).natDegree) := by
      have : (1 + ‖z‖) ^ N ≤ (1 + ‖z‖) ^ (N + (c n).natDegree) :=
        pow_le_pow_right₀ hb (Nat.le_add_right _ _)
      calc C * (1 + ‖z‖) ^ N ≤ |C| * (1 + ‖z‖) ^ N := by gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
    have h4 : C₂ * (1 + ‖z‖) ^ (c n).natDegree ≤ C₂ * (1 + ‖z‖) ^ (N + (c n).natDegree) := by
      have : (1 + ‖z‖) ^ (c n).natDegree ≤ (1 + ‖z‖) ^ (N + (c n).natDegree) :=
        pow_le_pow_right₀ hb (Nat.le_add_left _ _)
      gcongr
    rw [add_mul]
    linarith

/-- A function holomorphic off a finite set and algebraic over `ℂ[z]` is rational. -/
theorem exists_rational_of_algebraic_off_finite {S : Set ℂ} (hS : S.Finite) {f : ℂ → ℂ}
    (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z) {P : ℂ[X][X]} (hP : P ≠ 0)
    (hroot : ∀ z, z ∉ S → (P.map (Polynomial.evalRingHom z)).eval (f z) = 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ z, z ∉ S → B.eval z * f z = A.eval z := by
  have hrel : ∀ z, z ∉ S →
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval z * f z ^ j = 0 := by
    intro z hz
    have := hroot z hz
    rwa [eval_map, eval₂_eq_sum_range] at this
  have ha : P.coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
  · refine ⟨0, P.coeff P.natDegree, ha, fun z hz => ?_⟩
    have := hrel z hz
    rw [hd0] at this ⊢
    simp at this
    simp [this]
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [hd] at hrel ha
  set a : ℂ[X] := P.coeff (d + 1) with ha_def
  let c : ℕ → ℂ[X] := fun j => P.coeff j * a ^ (d - j)
  let g : ℂ → ℝ := fun z => 1 + ∑ j ∈ Finset.range (d + 1), ‖(c j).eval z‖
  have hg : Continuous g := by
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    exact (Polynomial.continuous _).norm
  have hbound : ∀ z, z ∉ S → ‖a.eval z * f z‖ ≤ g z := by
    intro z hz
    refine algLiou_root_bound ?_
    have h1 := hrel z hz
    rw [Finset.sum_range_succ] at h1
    have h2 : ∑ j ∈ Finset.range (d + 1), (c j).eval z * (a.eval z * f z) ^ j =
        a.eval z ^ d * ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval z * f z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have : a.eval z ^ d = a.eval z ^ (d - j) * a.eval z ^ j := by
        rw [← pow_add]; congr 1; omega
      simp only [c, eval_mul, eval_pow]
      rw [this, mul_pow]; ring
    rw [h2, mul_pow]
    linear_combination a.eval z ^ d * h1
  obtain ⟨H, hHd, hHoff, hHb⟩ := algLiou_removable hS hg
    (fun z hz => (a.differentiable.differentiableAt).mul (hf z hz).differentiableAt) hbound
  obtain ⟨C, N, hCN⟩ := algLiou_sum_growth c (d + 1)
  obtain ⟨A, hA⟩ := algLiou_polynomial_of_growth N H C hHd fun z => (hHb z).trans (hCN z)
  exact ⟨A, a, ha, fun z hz => by rw [← hA z, hHoff z hz]; rfl⟩

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_rational_of_algebraic_off_finite
