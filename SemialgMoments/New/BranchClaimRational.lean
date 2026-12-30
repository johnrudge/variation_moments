module

public import SemialgMoments.New.BranchClaimOneVar
public import SemialgMoments.AlgThm

/-!
# The branch space claim for rational moment series

If the moment series `Σ M_m t^m` is (the germ of) a nonzero rational function, or more generally
of a function holomorphic off a finite set, then every continuation along a loop avoiding the
poles returns the germ itself; so `V = ℂ Y`, `W = 0`, and the claim holds trivially.

* `claimAt_of_analyticOff` — a nonzero germ of a function holomorphic off `S` satisfies
  `ClaimAt S`; `branchSpace_of_analyticOff` (`V = ℂ Y`), `diffSpace_of_analyticOff` (`W = 0`).
* `claimForDisc_of_eqOn` — `ClaimForDisc M` if the sum agrees on its disc (off `S`) with a
  function holomorphic off the finite set `S`.
* `claimForDisc_of_rational` — the sum satisfies `G(t) q(t) = p(t)` on the disc, `q ≠ 0`.
* `claimForDisc_of_formal_rational` — the formal version: `(Σ M_m t^m) · q = p` in `ℂ⟦t⟧` with
  `q(0) ≠ 0`; convergence is proved, not assumed (`exists_bound_of_mul_eq`).
* `claimForDisc_expSum` — `M_m = Σ_a c_a a^m` (finite sum).
* `claimFor_pair_of_algebraic` — **every semialgebraic pair with algebraic moments, not all zero,
  whose generating function is algebraic over `ℂ(t)` satisfies `ClaimFor`** (by Theorem 1.10 (i)
  the generating function is then rational).
* `branchSpaceClaim_iff_transcendental` — `BranchSpaceClaim` is equivalent to its restriction to
  pairs with transcendental generating function.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace

variable {S : Set ℂ} {t₀ : ℂ} {f : ℂ → ℂ}

/-- A function holomorphic off `S` continues to itself along every loop avoiding `S`. -/
theorem cont_of_analyticOff (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z) (γ : Loop S t₀) :
    Cont γ.1 (f : GermAt t₀) (f : GermAt t₀) :=
  Cont.of_analytic γ.1 fun t => hf _ (γ.2 t)

theorem branches_of_analyticOff (h0 : t₀ ∉ S) (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z) :
    branches S t₀ (f : GermAt t₀) = {(f : GermAt t₀)} := by
  ext b
  constructor
  · rintro ⟨γ, hγ⟩
    exact hγ.unique (cont_of_analyticOff hf γ)
  · intro hb
    rw [Set.mem_singleton_iff.1 hb]
    exact ⟨constLoop h0, cont_of_analyticOff hf _⟩

/-- `V = ℂ Y` for a function holomorphic off `S`. -/
theorem branchSpace_of_analyticOff (h0 : t₀ ∉ S) (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z) :
    branchSpace S t₀ (f : GermAt t₀) = span ℂ {(f : GermAt t₀)} := by
  rw [branchSpace, branches_of_analyticOff h0 hf]

/-- `W = 0` for a function holomorphic off `S`. -/
theorem diffSpace_of_analyticOff (h0 : t₀ ∉ S) (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z) :
    diffSpace S t₀ (f : GermAt t₀) = ⊥ := by
  rw [diffSpace, span_eq_bot]
  rintro d ⟨h, hh, rfl⟩
  rw [branches_of_analyticOff h0 hf] at hh
  rw [Set.mem_singleton_iff.1 hh, sub_self]

/-- **The branch space claim for a nonzero germ of a function holomorphic off `S`.** -/
theorem claimAt_of_analyticOff (h0 : t₀ ∉ S) (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z)
    (hne : (f : GermAt t₀) ≠ 0) : ClaimAt S t₀ (f : GermAt t₀) := by
  have hc : Continuable S t₀ (f : GermAt t₀) := fun γ => ⟨_, cont_of_analyticOff hf γ⟩
  have : Module.Finite ℂ (branchSpace S t₀ (f : GermAt t₀)) := by
    rw [branchSpace_of_analyticOff h0 hf]
    exact Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
  refine claimAt_of_fixedDiff h0 hc hne fun b hb γ => ?_
  rw [branches_of_analyticOff h0 hf] at hb
  rw [Set.mem_singleton_iff.1 hb, sub_self]
  exact Cont.zero _

/-- If the sum of the series agrees on its disc, off the finite set `S`, with a function
holomorphic off `S`, then `ClaimForDisc` holds with singular set `S`. -/
theorem claimForDisc_of_eqOn {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (hne : ∃ m, M m ≠ 0)
    {f : ℂ → ℂ} {S : Set ℂ} (hS : S.Finite) (hf : ∀ z, z ∉ S → AnalyticAt ℂ f z)
    (heq : ∀ t : ℂ, ‖t‖ < r → t ∉ S → seriesSum M t = f t) : ClaimForDisc M := by
  refine ⟨r, hr, hs, S, hS, fun t₀ ht h0 => ?_⟩
  have hev : seriesSum M =ᶠ[𝓝 t₀] f := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖t‖ < r := continuous_norm.continuousAt.eventually (gt_mem_nhds ht)
    have h2 : ∀ᶠ t in 𝓝 t₀, t ∉ S := hS.isClosed.isOpen_compl.mem_nhds h0
    filter_upwards [h1, h2] with t a b using heq t a b
  have hg : ((seriesSum M : ℂ → ℂ) : GermAt t₀) = (f : GermAt t₀) := Germ.coe_eq.2 hev
  have hne' := germ_seriesSum_ne_zero hr hs hne ht
  rw [hg] at hne' ⊢
  exact claimAt_of_analyticOff h0 hf hne'

/-- **The branch space claim for a rational moment series**: the sum `G` satisfies `G q = p` on its
disc with polynomials `p`, `q ≠ 0`.  The singular set is the set of zeros of `q`. -/
theorem claimForDisc_of_rational {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (hne : ∃ m, M m ≠ 0)
    (p q : Polynomial ℂ) (hq : q ≠ 0)
    (heq : ∀ t : ℂ, ‖t‖ < r → seriesSum M t * q.eval t = p.eval t) : ClaimForDisc M := by
  refine claimForDisc_of_eqOn hr hs hne (S := {z | q.eval z = 0})
    (f := fun z => p.eval z / q.eval z) ?_ (fun z hz => ?_) (fun t ht hz => ?_)
  · exact q.roots.toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_roots hq] using hz
  · exact ((Polynomial.differentiable p).analyticAt z).div
      ((Polynomial.differentiable q).analyticAt z) hz
  · have hz' : q.eval t ≠ 0 := hz
    rw [eq_div_iff hz']
    exact heq t ht

/-! ### The formal version -/

/-- Coefficients of a formal quotient `p / q`, `q(0) ≠ 0`, grow at most geometrically. -/
theorem exists_bound_of_mul_eq {M : ℕ → ℂ} {p q : Polynomial ℂ} (hq0 : q.coeff 0 ≠ 0)
    (h : PowerSeries.mk M * (q : PowerSeries ℂ) = (p : PowerSeries ℂ)) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ n, ‖M n‖ ≤ C * K ^ n := by
  set a : ℝ := ‖q.coeff 0‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hq0
  set Qs : ℝ := ∑ j ∈ q.support, ‖q.coeff j‖ with hQs
  set Ps : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖ with hPs
  have hQ0 : 0 ≤ Qs := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP0 : 0 ≤ Ps := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQj : ∀ j, ‖q.coeff j‖ ≤ Qs := fun j => by
    by_cases hj : j ∈ q.support
    · exact Finset.single_le_sum (f := fun j => ‖q.coeff j‖) (fun _ _ => norm_nonneg _) hj
    · rw [Polynomial.notMem_support_iff.1 hj, norm_zero]; exact hQ0
  have hPj : ∀ j, ‖p.coeff j‖ ≤ Ps := fun j => by
    by_cases hj : j ∈ p.support
    · exact Finset.single_le_sum (f := fun j => ‖p.coeff j‖) (fun _ _ => norm_nonneg _) hj
    · rw [Polynomial.notMem_support_iff.1 hj, norm_zero]; exact hP0
  set T : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, ‖M k‖ with hT
  have hT0 : ∀ n, 0 ≤ T n := fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the recursion
  have hrec : ∀ n, ‖M n‖ * a ≤ Ps + Qs * T n := by
    intro n
    have hc := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at hc
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, Nat.sub_self] at hc
    have hM : M n * q.coeff 0 = p.coeff n - ∑ k ∈ Finset.range n, M k * q.coeff (n - k) := by
      rw [← hc]; ring
    calc ‖M n‖ * a = ‖M n * q.coeff 0‖ := by rw [norm_mul]
      _ = ‖p.coeff n - ∑ k ∈ Finset.range n, M k * q.coeff (n - k)‖ := by rw [hM]
      _ ≤ ‖p.coeff n‖ + ‖∑ k ∈ Finset.range n, M k * q.coeff (n - k)‖ := norm_sub_le _ _
      _ ≤ Ps + ∑ k ∈ Finset.range n, ‖M k‖ * Qs := by
          refine add_le_add (hPj n) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hQj _) (norm_nonneg _)
      _ = Ps + Qs * T n := by rw [← Finset.sum_mul, mul_comm]
  set B : ℝ := Ps / a with hB
  set K : ℝ := 1 + Qs / a with hK
  have hB0 : 0 ≤ B := div_nonneg hP0 ha0.le
  have hK1 : 1 ≤ K := by have : 0 ≤ Qs / a := div_nonneg hQ0 ha0.le; linarith
  have hMn : ∀ n, ‖M n‖ ≤ B + Qs / a * T n := by
    intro n
    have := hrec n
    rw [show B + Qs / a * T n = (Ps + Qs * T n) / a by rw [hB]; ring, le_div_iff₀ ha0]
    exact this
  have hTn : ∀ n, T n + B ≤ B * (K + 1) ^ n := by
    intro n
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have h1 : T (n + 1) = T n + ‖M n‖ := Finset.sum_range_succ _ _
      have h2 := hMn n
      have h3 : T (n + 1) + B ≤ (K + 1) * (T n + B) := by
        rw [h1]
        have : (K + 1) * (T n + B) = T n + B + (B + Qs / a * T n) + (T n + Qs / a * B) := by
          rw [hK]; ring
        have h4 : 0 ≤ T n + Qs / a * B := by
          have := hT0 n
          have : 0 ≤ Qs / a * B := mul_nonneg (div_nonneg hQ0 ha0.le) hB0
          linarith
        linarith
      calc T (n + 1) + B ≤ (K + 1) * (T n + B) := h3
        _ ≤ (K + 1) * (B * (K + 1) ^ n) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = B * (K + 1) ^ (n + 1) := by ring
  refine ⟨B * (K + 1), K + 1, mul_nonneg hB0 (by linarith), by linarith, fun n => ?_⟩
  have h1 : T (n + 1) = T n + ‖M n‖ := Finset.sum_range_succ _ _
  have h2 := hTn (n + 1)
  have h3 := hT0 n
  calc ‖M n‖ ≤ T (n + 1) + B := by linarith
    _ ≤ B * (K + 1) ^ (n + 1) := h2
    _ = B * (K + 1) * (K + 1) ^ n := by ring

/-- Geometrically bounded coefficients give a positive radius of convergence. -/
theorem summable_of_geom_bound {M : ℕ → ℂ} {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, ‖M n‖ ≤ C * K ^ n) {t : ℂ} (ht : ‖t‖ < 1 / (K + 1)) :
    Summable fun m => M m * t ^ m := by
  have hx0 : 0 ≤ K * ‖t‖ := mul_nonneg hK (norm_nonneg _)
  have hx1 : K * ‖t‖ < 1 := by
    rw [lt_div_iff₀ (by linarith)] at ht
    nlinarith [norm_nonneg t]
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hx0 hx1).mul_left C)
    fun m => ?_
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb m) (pow_nonneg (norm_nonneg _) _)

/-- **The branch space claim for a formally rational moment series**: `(Σ M_m t^m) · q = p` in
`ℂ⟦t⟧` with `q(0) ≠ 0`.  Convergence is a consequence. -/
theorem claimForDisc_of_formal_rational {M : ℕ → ℂ} (hne : ∃ m, M m ≠ 0) {p q : Polynomial ℂ}
    (hq0 : q.coeff 0 ≠ 0)
    (h : PowerSeries.mk M * (q : PowerSeries ℂ) = (p : PowerSeries ℂ)) : ClaimForDisc M := by
  obtain ⟨C, K, hC, hK, hb⟩ := exists_bound_of_mul_eq hq0 h
  have hr : (0 : ℝ) < 1 / (K + 1) := by positivity
  have hs : ∀ t : ℂ, ‖t‖ < 1 / (K + 1) → Summable fun m => M m * t ^ m := fun t ht =>
    summable_of_geom_bound hK.le hb ht
  have hq : q ≠ 0 := fun h0 => hq0 (by rw [h0, Polynomial.coeff_zero])
  refine claimForDisc_of_rational hr hs hne p q hq fun t ht => ?_
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between ht
  have hρ0 : 0 ≤ ρ := (norm_nonneg t).trans hρ1.le
  have hconv : PSEval.AbsConv (PowerSeries.mk M) ρ := by
    have := (hs (ρ : ℂ) (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0])).norm
    refine this.congr fun n => ?_
    simp [PowerSeries.coeff_mk, abs_of_nonneg hρ0]
  have h1 := PSEval.eval_mul hρ0 hconv (PSEval.AbsConv.polynomial hρ0 q) hρ1.le
  rw [h, PSEval.eval_polynomial hρ0 p hρ1.le, PSEval.eval_polynomial hρ0 q hρ1.le] at h1
  rw [h1]
  simp [PSEval.eval, seriesSum, PowerSeries.coeff_mk]

/-! ### Exponential sums and semialgebraic pairs with algebraic generating function -/

/-- **The branch space claim for exponential sums** `M_m = Σ_a c_a a^m`: the series is the rational
function `Σ_a c_a / (1 - a t)`. -/
theorem claimForDisc_expSum {M : ℕ → ℂ} (A : Finset ℂ) (c : ℂ → ℂ)
    (hM : ∀ m, M m = ∑ a ∈ A, c a * a ^ m) (hne : ∃ m, M m ≠ 0) : ClaimForDisc M := by
  set N : ℝ := ∑ a ∈ A, ‖a‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlt : ∀ t : ℂ, ‖t‖ < 1 / (1 + N) → ∀ a ∈ A, ‖a * t‖ < 1 := by
    intro t ht a ha
    have h1 : ‖a‖ ≤ N := Finset.single_le_sum (f := fun a => ‖a‖) (fun _ _ => norm_nonneg _) ha
    rw [lt_div_iff₀ (by linarith)] at ht
    rw [norm_mul]
    nlinarith [norm_nonneg t, norm_nonneg a]
  have hsum : ∀ t : ℂ, ‖t‖ < 1 / (1 + N) →
      HasSum (fun m => M m * t ^ m) (∑ a ∈ A, c a * (1 - a * t)⁻¹) := by
    intro t ht
    have := hasSum_sum (f := fun a m => c a * (a * t) ^ m) (s := A) fun a ha =>
      (hasSum_geometric_of_norm_lt_one (hlt t ht a ha)).mul_left (c a)
    refine this.congr_fun fun m => ?_
    rw [hM, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine claimForDisc_of_eqOn (r := 1 / (1 + N)) (by positivity) (fun t ht => (hsum t ht).summable)
    hne (S := {t | ∃ a ∈ A, 1 - a * t = 0}) (f := fun t => ∑ a ∈ A, c a * (1 - a * t)⁻¹)
    ?_ (fun z hz => ?_) (fun t ht _ => (hsum t ht).tsum_eq)
  · refine (A.image fun a => a⁻¹).finite_toSet.subset ?_
    rintro t ⟨a, ha, hat⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha, ?_⟩)
    have : a * t = 1 := (sub_eq_zero.1 hat).symm
    exact (eq_inv_of_mul_eq_one_right this).symm
  · refine Finset.analyticAt_fun_sum _ fun a ha => ?_
    refine analyticAt_const.mul (AnalyticAt.inv ?_ fun h => hz ⟨a, ha, h⟩)
    exact analyticAt_const.sub (analyticAt_const.mul analyticAt_id)

end BranchClaim

open BranchClaim Problem26

/-- **The branch space claim for semialgebraic pairs with algebraic generating function.**  If the
moments are algebraic numbers, not all zero, and `Σ M_m t^m` is algebraic over `ℂ(t)`, then by
Theorem 1.10 (i) the moments are an exponential sum, the series is rational, and the claim holds
with `V = ℂ Y`, `W = 0`. -/
theorem claimForDisc_pair_of_algebraic (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) (hne : ∃ m, P.moment m ≠ 0) :
    ClaimForDisc P.moment := by
  obtain ⟨A, c, -, -, h⟩ := theorem_alg_i P hm halg
  exact claimForDisc_expSum A c h hne

theorem claimFor_pair_of_algebraic (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)) (hne : ∃ m, P.moment m ≠ 0) :
    ClaimFor P.moment :=
  (claimForDisc_pair_of_algebraic P hm halg hne).claimFor

/-- `BranchSpaceClaim` is equivalent to its restriction to pairs whose generating function is
transcendental over `ℂ(t)`. -/
theorem branchSpaceClaim_iff_transcendental :
    BranchSpaceClaim ↔ ∀ P : SemialgPair, (∀ m, P.moment m ∈ KZ.Qbar) → (∃ m, P.moment m ≠ 0) →
      ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment) → ClaimFor P.moment := by
  refine ⟨fun H P hm hne _ => H P hm hne, fun H P hm hne => ?_⟩
  by_cases halg : IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)
  · exact claimFor_pair_of_algebraic P hm halg hne
  · exact H P hm hne halg

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.claimForDisc_of_formal_rational
#print axioms SemialgMoments.claimFor_pair_of_algebraic
#print axioms SemialgMoments.branchSpaceClaim_iff_transcendental
