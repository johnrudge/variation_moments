module

public import SemialgMoments.New.BranchClaimRational
public import SemialgMoments.PairThms
public import SemialgMoments.Pieces

/-!
# The moment series of a semialgebraic pair converges

The "convergence" clause of `BranchClaim.ClaimFor`, for every semialgebraic pair, and the relation
of the sum `G(t) = Σ M_m t^m` to the Cauchy transform `Φ(s) = ∫ g / (s - f)` and to the pieces of
`pieceDecomp`.

Conventions: `Φ(s) = Σ M_m s^{-m-1}` for `|s| > R` (`hasSum_Phi`), hence
`G(t) = t⁻¹ Φ(t⁻¹) = ∫ g / (1 - t f)` for `R |t| < 1`.

* `hasSum_nice` — for a nice pair `(f, g)` with `|f| ≤ R` and `R |t| < 1`:
  `Σ mom_m t^m = ∫ (1 - t f)⁻¹ g`.
* `seriesSum_nice_eq_Phi` — `G(t) = t⁻¹ Φ(t⁻¹)` for `t ≠ 0`, `R |t| < 1`.
* `pair_exists_transform` — every semialgebraic pair has the moments of a nice pair `(f, g)`,
  and `Σ M_m t^m = ∫ (1 - t f)⁻¹ g = t⁻¹ Φ(t⁻¹)` for `R |t| < 1`.
* `pair_exists_radius` — **for every semialgebraic pair there is `r > 0` such that `Σ M_m t^m`
  is summable for `|t| < r`, with analytic sum on the disc.**
* `pair_exists_pieces` — the decomposition into pieces: `M_m = Σ_i ∫ w^m dν_i` and
  `G(t) = Σ_i ∫ (1 - t w)⁻¹ dν_i(w)` (kernel truncated to `|w| ≤ R`), `ν_i` the value
  distributions of the pieces of `pieceDecomp`.
* `claimFor_pair_iff` — for a pair, `ClaimFor` with the convergence clause discharged.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace SemialgMoments

namespace BranchClaim

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- For a nice pair, `Σ mom_m t^m = ∫ (1 - t f)⁻¹ g` on the disc `R |t| < 1`. -/
theorem hasSum_nice (hn : Nice f g R) {t : ℂ} (ht : R * ‖t‖ < 1) :
    HasSum (fun m => mom f g m * t ^ m) (∫ x, (1 - t * f x)⁻¹ * g x) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have h : HasSum (fun m : ℕ => mom f g m * (0 : ℂ) ^ m) (mom f g 0 * (0 : ℂ) ^ 0) :=
      hasSum_single 0 fun m hm => by simp [hm]
    simpa [mom] using h
  · have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have hs : R < ‖t⁻¹‖ := by
      rw [norm_inv, ← one_div, lt_div_iff₀ hpos]
      exact ht
    have h := (hasSum_Phi hn.meas_f hn.bd hn.int_g hs).mul_left t⁻¹
    have e : t⁻¹ * Phi volume f g t⁻¹ = ∫ x, (1 - t * f x)⁻¹ * g x := by
      rw [Phi, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have : 1 - t * f x = t * (t⁻¹ - f x) := by field_simp
      simp only [this, mul_inv]
      ring
    rw [e] at h
    refine h.congr_fun fun m => ?_
    simp only [mom, inv_inv, pow_succ]
    field_simp

/-- `G(t) = t⁻¹ Φ(t⁻¹)`: the moment series is the Cauchy transform at `s = 1/t`. -/
theorem seriesSum_nice_eq_Phi (hn : Nice f g R) {t : ℂ} (ht0 : t ≠ 0) (ht : R * ‖t‖ < 1) :
    seriesSum (mom f g) t = t⁻¹ * Phi volume f g t⁻¹ := by
  have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hs : R < ‖t⁻¹‖ := by
    rw [norm_inv, ← one_div, lt_div_iff₀ hpos]
    exact ht
  have h := (hasSum_Phi hn.meas_f hn.bd hn.int_g hs).mul_left t⁻¹
  refine (HasSum.tsum_eq (h.congr_fun fun m => ?_))
  simp only [mom, inv_inv, pow_succ]
  field_simp

theorem seriesSum_nice (hn : Nice f g R) {t : ℂ} (ht : R * ‖t‖ < 1) :
    seriesSum (mom f g) t = ∫ x, (1 - t * f x)⁻¹ * g x :=
  (hasSum_nice hn ht).tsum_eq

/-- **Every semialgebraic pair has the moments of a nice pair, and its moment series is the
transform `∫ (1 - t f)⁻¹ g = t⁻¹ Φ(t⁻¹)` of that pair** on the disc `R |t| < 1`. -/
theorem pair_exists_transform (P : SemialgPair) :
    ∃ (N : ℕ) (f g : (Fin N → ℝ) → ℂ) (R : ℝ), Nice f g R ∧ (∀ m, mom f g m = P.moment m) ∧
      (∀ B : Set ℂ, MeasurableSet B → ∫ x in f ⁻¹' B, g x = P.mass B) ∧
      (∀ t : ℂ, R * ‖t‖ < 1 →
        HasSum (fun m => P.moment m * t ^ m) (∫ x, (1 - t * f x)⁻¹ * g x)) ∧
      ∀ t : ℂ, t ≠ 0 → R * ‖t‖ < 1 → seriesSum P.moment t = t⁻¹ * Phi volume f g t⁻¹ := by
  obtain ⟨N, f, g, R, hn, hm, hB⟩ := P.exists_nice
  have e : mom f g = P.moment := funext hm
  refine ⟨N, f, g, R, hn, hm, hB, fun t ht => ?_, fun t ht0 ht => ?_⟩
  · rw [← e]; exact hasSum_nice hn ht
  · rw [← e]; exact seriesSum_nice_eq_Phi hn ht0 ht

/-- **The moment series of a semialgebraic pair has a positive radius of convergence, and its
sum is analytic on the disc.**  This is the convergence clause of `ClaimFor`. -/
theorem pair_exists_radius (P : SemialgPair) :
    ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => P.moment m * t ^ m) ∧
      AnalyticOnNhd ℂ (seriesSum P.moment) (Metric.ball 0 r) := by
  obtain ⟨N, f, g, R, hn, -, -, hs, -⟩ := pair_exists_transform P
  have hR := hn.nonneg
  have hr : (0 : ℝ) < 1 / (R + 1) := by positivity
  have hsum : ∀ t : ℂ, ‖t‖ < 1 / (R + 1) → Summable fun m => P.moment m * t ^ m := by
    intro t ht
    refine (hs t ?_).summable
    rw [lt_div_iff₀ (by linarith)] at ht
    nlinarith [norm_nonneg t]
  exact ⟨_, hr, hsum, analyticOnNhd_seriesSum_disc hr hsum⟩

/-- The kernel `w ↦ (1 - t w)⁻¹`, truncated to `|w| ≤ R`. -/
def truncKernel (R : ℝ) (t : ℂ) (w : ℂ) : ℂ := if ‖w‖ ≤ R then (1 - t * w)⁻¹ else 0

theorem measurable_truncKernel (R : ℝ) (t : ℂ) : Measurable (truncKernel R t) := by
  unfold truncKernel
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (by fun_prop) measurable_const

theorem norm_truncKernel_le {R : ℝ} {t : ℂ} (ht : R * ‖t‖ < 1) (w : ℂ) :
    ‖truncKernel R t w‖ ≤ (1 - R * ‖t‖)⁻¹ := by
  have hpos : 0 < 1 - R * ‖t‖ := by linarith
  unfold truncKernel
  split_ifs with h
  · rw [norm_inv]
    refine inv_anti₀ hpos ?_
    have h1 : ‖t * w‖ ≤ R * ‖t‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    have h2 := norm_sub_norm_le (1 : ℂ) (t * w)
    rw [norm_one] at h2
    linarith
  · rw [norm_zero]; exact (inv_pos.2 hpos).le

/-- **The moment series through the pieces.**  For every semialgebraic pair there are finitely
many pieces (`pieceDecomp`) such that the moments are the sums of the moments of the value
distributions of the pieces, and the moment series is the sum of their transforms. -/
theorem pair_exists_pieces (P : SemialgPair) :
    ∃ (r : ℕ) (p : Fin r → Piece) (R : ℝ), 0 ≤ R ∧
      (∀ m, P.moment m = ∑ i, (p i).int fun w => w ^ m) ∧
      ∀ t : ℂ, R * ‖t‖ < 1 →
        HasSum (fun m => P.moment m * t ^ m) (∑ i, (p i).int (truncKernel R t)) := by
  obtain ⟨N, f, g, R, hn, hm, -⟩ := P.exists_nice
  obtain ⟨r, p, hp⟩ := pieceDecomp N f g hn.sa_f hn.sa_g
    (integrable_pow_mul hn.meas_f hn.bd hn.int_g)
  refine ⟨r, p, R, hn.nonneg, fun m => ?_, fun t ht => ?_⟩
  · rw [← hm m, mom]
    refine (hp (fun w => w ^ m) (by fun_prop) fun R' => ⟨|R'| ^ m, fun s hs => ?_⟩).2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.trans (le_abs_self _)) m
  · have h1 := (hp (truncKernel R t) (measurable_truncKernel R t) fun _ =>
      ⟨_, fun s _ => norm_truncKernel_le ht s⟩).2
    rw [← h1]
    have e : (fun x => truncKernel R t (f x) * g x) = fun x => (1 - t * f x)⁻¹ * g x := by
      funext x
      simp [truncKernel, hn.bd x]
    rw [e, ← funext hm]
    exact hasSum_nice hn ht

end BranchClaim

open BranchClaim in
/-- For a semialgebraic pair the convergence clause of `ClaimFor` always holds, so `ClaimFor` is
the existence of *some* radius and finite set with `ClaimAt` at the real base points. -/
theorem claimFor_pair_iff (P : SemialgPair) :
    ClaimFor P.moment ↔ ∃ r : ℝ, 0 < r ∧
      (∀ t : ℂ, ‖t‖ < r → Summable fun m => P.moment m * t ^ m) ∧
      AnalyticOnNhd ℂ (seriesSum P.moment) (Metric.ball 0 r) ∧
      ∃ S : Set ℂ, S.Finite ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ < r → (t₀ : ℂ) ∉ S →
        ClaimAt S (t₀ : ℂ) ((seriesSum P.moment : ℂ → ℂ) : GermAt (t₀ : ℂ)) :=
  ⟨fun ⟨r, hr, hs, H⟩ => ⟨r, hr, hs, analyticOnNhd_seriesSum_disc hr hs, H⟩,
    fun ⟨r, hr, hs, _, H⟩ => ⟨r, hr, hs, H⟩⟩

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.pair_exists_radius
#print axioms SemialgMoments.BranchClaim.pair_exists_transform
#print axioms SemialgMoments.BranchClaim.pair_exists_pieces
