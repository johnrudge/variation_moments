module

public import SemialgMoments.New.OneVarStructureDefs

/-!
# Sequences that are finite sums of point masses and arc moments

`ArcMoments M`: the sequence `M` is `Σ_j c_j α_j^m + Σ_k ∫_{a_k}^{b_k} φ_k^m ρ_k` with analytic arc
data `(φ_k, ρ_k, a_k, b_k, p_k)` whose curves `p_k` have `ℚ̄` coefficients and cofinite regular
locus.  The class is closed under finite sums, and every such sequence has an `ArcDecompQ`
(`ArcMoments.exists_arcDecompQ`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- `M` is a finite sum of point-mass sequences `c α^m` and moment sequences of analytic arcs. -/
def ArcMoments (M : ℕ → ℂ) : Prop :=
  ∃ (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (p : Fin K → ℂ[X][X])
    (J : ℕ) (c α : Fin J → ℂ),
    (∀ k, ArcData (φ k) (ρ k) (a k) (b k) (p k)) ∧ (∀ k, (Regular (p k))ᶜ.Finite) ∧
    (∀ k, {x : ℝ | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0}.Finite) ∧
    (∀ k, QPoly2 (p k)) ∧
    ∀ m, M m = ∑ j, c j * α j ^ m + ∑ k, ∫ x in (a k)..(b k), φ k (x : ℂ) ^ m * ρ k (x : ℂ)

theorem ArcMoments.zero : ArcMoments (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
    fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun m => by simp⟩

theorem ArcMoments.congr {M M' : ℕ → ℂ} (h : ArcMoments M) (e : ∀ m, M' m = M m) :
    ArcMoments M' := by
  have : M' = M := funext e
  rw [this]; exact h

theorem ArcMoments.point (c α : ℂ) : ArcMoments (fun m => c * α ^ m) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 1, fun _ => c, fun _ => α,
    fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun m => by simp⟩

theorem ArcMoments.arc {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} (H : ArcData φ ρ a b p)
    (hreg : (Regular p)ᶜ.Finite)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) (hq : QPoly2 p) :
    ArcMoments (fun m => ∫ x in a..b, φ (x : ℂ) ^ m * ρ (x : ℂ)) :=
  ⟨1, fun _ => φ, fun _ => ρ, fun _ => a, fun _ => b, fun _ => p, 0, Fin.elim0, Fin.elim0,
    fun _ => H, fun _ => hreg, fun _ => hcrit, fun _ => hq, fun m => by simp⟩

theorem ArcMoments.add {M₁ M₂ : ℕ → ℂ} (h₁ : ArcMoments M₁) (h₂ : ArcMoments M₂) :
    ArcMoments (fun m => M₁ m + M₂ m) := by
  obtain ⟨K₁, φ₁, ρ₁, a₁, b₁, p₁, J₁, c₁, α₁, hA₁, hR₁, hC₁, hQ₁, hM₁⟩ := h₁
  obtain ⟨K₂, φ₂, ρ₂, a₂, b₂, p₂, J₂, c₂, α₂, hA₂, hR₂, hC₂, hQ₂, hM₂⟩ := h₂
  refine ⟨K₁ + K₂, Fin.append φ₁ φ₂, Fin.append ρ₁ ρ₂, Fin.append a₁ a₂, Fin.append b₁ b₂,
    Fin.append p₁ p₂, J₁ + J₂, Fin.append c₁ c₂, Fin.append α₁ α₂, fun k => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_, fun m => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Fin.append_left] using hA₁ i
    · simpa only [Fin.append_right] using hA₂ i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Fin.append_left] using hR₁ i
    · simpa only [Fin.append_right] using hR₂ i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Fin.append_left] using hC₁ i
    · simpa only [Fin.append_right] using hC₂ i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Fin.append_left] using hQ₁ i
    · simpa only [Fin.append_right] using hQ₂ i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hM₁ m, hM₂ m]
    ring

theorem ArcMoments.sum {ι : Type*} (s : Finset ι) {M : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, ArcMoments (M i)) : ArcMoments (fun m => ∑ i ∈ s, M i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ArcMoments.zero
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact this.congr fun m => by rw [Finset.sum_insert hi]

/-- **From arc moments to an arc decomposition** with `ℚ̄` curves and rational `R`. -/
theorem ArcMoments.exists_arcDecompQ {M : ℕ → ℂ} (h : ArcMoments M) :
    ∃ (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (p : Fin K → ℂ[X][X])
      (R : ℂ → ℂ) (S₀ : Set ℂ), ArcDecompQ M r φ ρ a b p R S₀ := by
  classical
  obtain ⟨K, φ, ρ, a, b, p, J, c, α, hA, hR, hC, hQ, hM⟩ := h
  -- bounds on the arcs
  have hbd : ∀ k, ∃ B : ℝ, ∀ x ∈ Icc (a k) (b k), ‖φ k (x : ℂ)‖ ≤ B := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn ((hA k).continuousOn_φ le_rfl le_rfl)
  choose B hB using hbd
  set T : ℝ := 1 + ∑ k, |B k| + ∑ j, ‖α j‖ with hT
  have hT1 : 1 ≤ T := by
    have h1 : 0 ≤ ∑ k, |B k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hBT : ∀ k, B k < T := fun k => by
    have h1 : |B k| ≤ ∑ k, |B k| :=
      Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ j, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [le_abs_self (B k)]
  have hαT : ∀ j, ‖α j‖ < T := fun j => by
    have h1 : ‖α j‖ ≤ ∑ j, ‖α j‖ :=
      Finset.single_le_sum (f := fun j => ‖α j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ k, |B k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hsmall : ∀ {t : ℂ}, ‖t‖ < T⁻¹ → ∀ {x : ℝ}, x < T → ‖t‖ * x < 1 := by
    intro t ht x hx
    by_cases hx0 : x ≤ 0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hx0) one_pos
    · push Not at hx0
      calc ‖t‖ * x < T⁻¹ * T := mul_lt_mul ht hx.le hx0 (inv_nonneg.2 hTpos.le)
        _ = 1 := inv_mul_cancel₀ hTpos.ne'
  have hne : ∀ {t : ℂ}, ‖t‖ < T⁻¹ → ∀ j, 1 - t * α j ≠ 0 := by
    intro t ht j h0
    have h1 : ‖t * α j‖ < 1 := by rw [norm_mul]; exact hsmall ht (hαT j)
    have h2 : t * α j = 1 := (sub_eq_zero.1 h0).symm
    rw [h2, norm_one] at h1
    exact lt_irrefl _ h1
  set R : ℂ → ℂ := fun t => ∑ j, c j * (1 - t * α j)⁻¹ with hRdef
  set S₀ : Set ℂ := {t | ∃ j, 1 - t * α j = 0} with hS₀
  have hS₀fin : S₀.Finite := by
    refine (Set.finite_range fun j => (α j)⁻¹).subset ?_
    rintro t ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h2 : t * α j = 1 := (sub_eq_zero.1 hj).symm
    exact (eq_inv_of_mul_eq_one_left h2).symm
  have hsumP : ∀ t : ℂ, ‖t‖ < T⁻¹ → HasSum (fun m => M m * t ^ m)
      (R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t) := by
    intro t ht
    have h1 : ∀ j, HasSum (fun m : ℕ => c j * α j ^ m * t ^ m) (c j * (1 - t * α j)⁻¹) := by
      intro j
      have hn : ‖t * α j‖ < 1 := by rw [norm_mul]; exact hsmall ht (hαT j)
      have := (hasSum_geometric_of_norm_lt_one hn).mul_left (c j)
      refine this.congr_fun fun m => ?_
      rw [mul_pow]; ring
    have h2 : ∀ k, HasSum (fun m : ℕ => (∫ x in (a k)..(b k), φ k (x : ℂ) ^ m * ρ k (x : ℂ))
        * t ^ m) (momGen (φ k) (ρ k) (a k) (b k) t) := by
      intro k
      have := hasSum_momGen (hA k).le ((hA k).continuousOn_φ le_rfl le_rfl)
        (fun x hx => ((hA k).analytic_ρ x hx).continuousAt.comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt) (hB k) (hsmall ht (hBT k))
      exact this.congr_fun fun m => mul_comm _ _
    have h3 := (hasSum_sum fun j (_ : j ∈ Finset.univ) => h1 j).add
      (hasSum_sum fun k (_ : k ∈ Finset.univ) => h2 k)
    refine h3.congr_fun fun m => ?_
    rw [hM m, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine ⟨T⁻¹, K, φ, ρ, a, b, p, R, S₀, ⟨inv_pos.2 hTpos, hA, hR, hC, hS₀fin, ?_, ?_,
    fun t ht => (hsumP t ht).summable, fun t ht => (hsumP t ht).tsum_eq⟩, fun k => hQ k, ?_⟩
  · intro t ht
    have hj : ∀ j, 1 - t * α j ≠ 0 := fun j h0 => ht ⟨j, h0⟩
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact analyticAt_const.mul
      ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).inv (hj j))
  · rintro k t ht ht0 ⟨x, hx, hxt⟩
    have h1 : ‖t⁻¹‖ ≤ B k := hxt ▸ hB k x hx
    rw [norm_inv] at h1
    have h2 : ‖t‖ * ‖t‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 ht0)
    have h3 := hsmall ht (lt_of_le_of_lt h1 (hBT k))
    rw [h2] at h3
    exact lt_irrefl _ h3
  · refine ⟨∑ j, C (c j) * ∏ i ∈ Finset.univ.erase j, (1 - X * C (α i)),
      ∏ i, (1 - X * C (α i)), ?_, fun t ht => ?_⟩
    · refine Finset.prod_ne_zero_iff.2 fun i _ h0 => ?_
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · have hj : ∀ j, 1 - t * α j ≠ 0 := fun j h0 => ht ⟨j, h0⟩
      simp only [hRdef, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 - t * α i) (Finset.mem_univ j)]
      field_simp [hj j]

end SemialgMoments.OneVar
