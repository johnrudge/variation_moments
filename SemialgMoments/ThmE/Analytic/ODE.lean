module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Order.CompletePartialOrder

/-!
# Holomorphic linear differential equations: local theory

For `A : ℂ → (E →L[ℂ] E)` holomorphic and bounded by `M` on a disc `B(z, r)` with `M r ≤ 1/2`,
and any `u₀ : E`, the Picard iteration with the primitive operator of the disc converges to a
holomorphic solution of `u' = A u` on the disc with `u(z) = u₀` (`exists_sol`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex

namespace SemialgMoments.ThmE.Analytic.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### The primitive operator of a disc -/

open Classical in
/-- The primitive on `B(z, r)` vanishing at `z`. -/
def prim (z : ℂ) (r : ℝ) (g : ℂ → E) : ℂ → E :=
  if h : DifferentiableOn ℂ g (ball z r) then Classical.choose (h.isExactOn_ball.with_val_at z 0)
  else 0

variable {z : ℂ} {r : ℝ}

theorem prim_spec {g : ℂ → E} (hg : DifferentiableOn ℂ g (ball z r)) :
    prim z r g z = 0 ∧ ∀ w ∈ ball z r, HasDerivAt (prim z r g) (g w) w := by
  rw [prim, dite_eq_left hg]
  exact Classical.choose_spec (hg.isExactOn_ball.with_val_at z 0)

theorem eq_of_deriv_zero {G : ℂ → E} (hG : ∀ w ∈ ball z r, HasDerivAt G 0 w) {w : ℂ}
    (hw : w ∈ ball z r) (hz : z ∈ ball z r) : G w = G z := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx => (hG x hx).hasDerivWithinAt) (fun x _ => by simp) (convex_ball z r) hz hw
  simpa [sub_eq_zero] using this

/-- Uniqueness of the normalised primitive. -/
theorem prim_unique {g G : ℂ → E} (hg : DifferentiableOn ℂ g (ball z r)) (hG0 : G z = 0)
    (hG : ∀ w ∈ ball z r, HasDerivAt G (g w) w) {w : ℂ} (hw : w ∈ ball z r) :
    G w = prim z r g w := by
  have hr : z ∈ ball z r := mem_ball_self (pos_of_mem_ball hw)
  have h := eq_of_deriv_zero (G := fun v => G v - prim z r g v)
    (fun v hv => by
      have := (hG v hv).sub ((prim_spec hg).2 v hv)
      rw [sub_self] at this; exact this) hw hr
  simp only [hG0, (prim_spec hg).1, sub_zero] at h
  exact sub_eq_zero.1 h

theorem prim_sub {g h : ℂ → E} (hg : DifferentiableOn ℂ g (ball z r))
    (hh : DifferentiableOn ℂ h (ball z r)) {w : ℂ} (hw : w ∈ ball z r) :
    prim z r (fun v => g v - h v) w = prim z r g w - prim z r h w := by
  refine (prim_unique (hg.sub hh) (by simp [(prim_spec hg).1, (prim_spec hh).1])
    (fun v hv => ((prim_spec hg).2 v hv).sub ((prim_spec hh).2 v hv)) hw).symm

theorem prim_add {g h : ℂ → E} (hg : DifferentiableOn ℂ g (ball z r))
    (hh : DifferentiableOn ℂ h (ball z r)) {w : ℂ} (hw : w ∈ ball z r) :
    prim z r (fun v => g v + h v) w = prim z r g w + prim z r h w := by
  refine (prim_unique (hg.add hh) (by simp [(prim_spec hg).1, (prim_spec hh).1])
    (fun v hv => ((prim_spec hg).2 v hv).add ((prim_spec hh).2 v hv)) hw).symm

theorem norm_prim_le {g : ℂ → E} (hg : DifferentiableOn ℂ g (ball z r)) {C : ℝ}
    (hC : ∀ w ∈ ball z r, ‖g w‖ ≤ C) {w : ℂ} (hw : w ∈ ball z r) : ‖prim z r g w‖ ≤ C * r := by
  have hz : z ∈ ball z r := mem_ball_self (pos_of_mem_ball hw)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => ((prim_spec hg).2 x hx).hasDerivWithinAt) hC (convex_ball z r) hz hw
  rw [(prim_spec hg).1, sub_zero] at h
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC z hz)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← dist_eq_norm]; exact (mem_ball.1 hw).le

/-! ### Picard iteration -/

variable (z r) (A : ℂ → E →L[ℂ] E) (u₀ : E)

/-- The Picard iterates. -/
def picard : ℕ → ℂ → E
  | 0 => fun _ => u₀
  | n + 1 => fun w => u₀ + prim z r (fun v => A v (picard n v)) w

variable {z r A u₀} {M : ℝ} (hA : DifferentiableOn ℂ A (ball z r))
  (hM : ∀ w ∈ ball z r, ‖A w‖ ≤ M) (hMr : M * r ≤ 1 / 2)

include hA in
theorem picard_diff (n : ℕ) : DifferentiableOn ℂ (picard z r A u₀ n) (ball z r) := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have hg : DifferentiableOn ℂ (fun v => A v (picard z r A u₀ n v)) (ball z r) := hA.clm_apply ih
    exact (differentiableOn_const _).add fun w hw =>
      ((prim_spec hg).2 w hw).differentiableAt.differentiableWithinAt

include hA in
theorem picard_zero_pt (n : ℕ) : picard z r A u₀ n z = u₀ := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [picard]
    rw [(prim_spec (hA.clm_apply (picard_diff hA n))).1, add_zero]

include hA hM hMr in
theorem norm_picard_sub (n : ℕ) {w : ℂ} (hw : w ∈ ball z r) :
    ‖picard z r A u₀ (n + 1) w - picard z r A u₀ n w‖ ≤ ‖u₀‖ * (1 / 2) ^ (n + 1) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM w hw)
  induction n generalizing w with
  | zero =>
    simp only [picard, add_sub_cancel_left, zero_add, pow_one]
    have hg : DifferentiableOn ℂ (fun v => A v u₀) (ball z r) := hA.clm_apply (differentiableOn_const _)
    refine (norm_prim_le hg (C := M * ‖u₀‖) (fun v hv => (A v).le_of_opNorm_le (hM v hv) u₀) hw).trans ?_
    nlinarith [norm_nonneg u₀]
  | succ n ih =>
    have e : picard z r A u₀ (n + 2) w - picard z r A u₀ (n + 1) w =
        prim z r (fun v => A v (picard z r A u₀ (n + 1) v) - A v (picard z r A u₀ n v)) w := by
      show (u₀ + prim z r (fun v => A v (picard z r A u₀ (n + 1) v)) w) -
        (u₀ + prim z r (fun v => A v (picard z r A u₀ n v)) w) = _
      rw [prim_sub (hA.clm_apply (picard_diff hA (n + 1))) (hA.clm_apply (picard_diff hA n)) hw]
      abel
    rw [e]
    have hg : DifferentiableOn ℂ
        (fun v => A v (picard z r A u₀ (n + 1) v) - A v (picard z r A u₀ n v)) (ball z r) :=
      (hA.clm_apply (picard_diff hA (n + 1))).sub (hA.clm_apply (picard_diff hA n))
    refine (norm_prim_le hg (C := M * (‖u₀‖ * (1 / 2) ^ (n + 1))) (fun v hv => ?_) hw).trans ?_
    · rw [← map_sub]
      exact ((A v).le_of_opNorm_le (hM v hv) _).trans
        (mul_le_mul_of_nonneg_left (ih hv) hM0)
    · have : (0 : ℝ) ≤ ‖u₀‖ * (1 / 2) ^ (n + 1) := by positivity
      calc M * (‖u₀‖ * (1 / 2) ^ (n + 1)) * r = (M * r) * (‖u₀‖ * (1 / 2) ^ (n + 1)) := by ring
        _ ≤ 1 / 2 * (‖u₀‖ * (1 / 2) ^ (n + 1)) := mul_le_mul_of_nonneg_right hMr this
        _ = ‖u₀‖ * (1 / 2) ^ (n + 1 + 1) := by ring

variable (z r A u₀) in
/-- The solution: the limit of the Picard iterates. -/
def sol (w : ℂ) : E := u₀ + ∑' n, (picard z r A u₀ (n + 1) w - picard z r A u₀ n w)

include hA hM hMr in
theorem summable_diff {w : ℂ} (hw : w ∈ ball z r) :
    Summable fun n => picard z r A u₀ (n + 1) w - picard z r A u₀ n w :=
  Summable.of_norm_bounded ((summable_geometric_two.mul_left ‖u₀‖).mul_right (1 / 2))
    fun n => (norm_picard_sub hA hM hMr n hw).trans_eq (by ring)

include hA hM hMr in
theorem norm_sol_sub_picard (N : ℕ) {w : ℂ} (hw : w ∈ ball z r) :
    ‖sol z r A u₀ w - picard z r A u₀ N w‖ ≤ ‖u₀‖ * (1 / 2) ^ N := by
  have hs := summable_diff hA hM hMr (u₀ := u₀) hw
  have htel : picard z r A u₀ N w =
      u₀ + ∑ n ∈ Finset.range N, (picard z r A u₀ (n + 1) w - picard z r A u₀ n w) := by
    rw [Finset.sum_range_sub (fun n => picard z r A u₀ n w)]; simp [picard]
  have hsplit := (hs.sum_add_tsum_nat_add N).symm
  have e : sol z r A u₀ w - picard z r A u₀ N w =
      ∑' n, (picard z r A u₀ (n + N + 1) w - picard z r A u₀ (n + N) w) := by
    rw [sol, htel, hsplit]; abel
  rw [e]
  have hb : ∀ n, ‖picard z r A u₀ (n + N + 1) w - picard z r A u₀ (n + N) w‖ ≤
      ‖u₀‖ * (1 / 2) ^ N * ((1 / 2) * (1 / 2) ^ n) := fun n =>
    (norm_picard_sub hA hM hMr (n + N) hw).trans_eq (by ring)
  have hsum : Summable fun n : ℕ => ‖u₀‖ * (1 / 2) ^ N * ((1 / 2) * (1 / 2) ^ n) :=
    (summable_geometric_two.mul_left (1 / 2)).mul_left _
  refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb)).trans
    ((Summable.tsum_le_tsum hb (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb) hsum).trans ?_)
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]; norm_num

include hA hM hMr in
theorem sol_diff : DifferentiableOn ℂ (sol z r A u₀) (ball z r) := by
  refine (differentiableOn_const u₀).add ?_
  refine differentiableOn_tsum_of_summable_norm (u := fun n => ‖u₀‖ * (1 / 2) ^ (n + 1)) ?_
    (fun n => (picard_diff hA (n + 1)).sub (picard_diff hA n)) isOpen_ball
    (fun n w hw => norm_picard_sub hA hM hMr n hw)
  exact ((summable_geometric_two.mul_left ‖u₀‖).mul_right (1 / 2)).congr fun n => by ring

include hA hM hMr in
theorem sol_fixed {w : ℂ} (hw : w ∈ ball z r) :
    sol z r A u₀ w = u₀ + prim z r (fun v => A v (sol z r A u₀ v)) w := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM w hw)
  have hsd := sol_diff hA hM hMr (u₀ := u₀)
  set x := sol z r A u₀ w - (u₀ + prim z r (fun v => A v (sol z r A u₀ v)) w)
  have hx : ∀ N : ℕ, ‖x‖ ≤ ‖u₀‖ * (1 / 2) ^ N := by
    intro N
    have e : x = (sol z r A u₀ w - picard z r A u₀ (N + 1) w) +
        prim z r (fun v => A v (picard z r A u₀ N v) - A v (sol z r A u₀ v)) w := by
      rw [prim_sub (hA.clm_apply (picard_diff hA N)) (hA.clm_apply hsd) hw]
      show _ = (sol z r A u₀ w - (u₀ + prim z r (fun v => A v (picard z r A u₀ N v)) w)) + _
      simp only [x]; abel
    have hg : DifferentiableOn ℂ (fun v => A v (picard z r A u₀ N v) - A v (sol z r A u₀ v))
        (ball z r) := (hA.clm_apply (picard_diff hA N)).sub (hA.clm_apply hsd)
    have h2 := norm_prim_le hg (C := M * (‖u₀‖ * (1 / 2) ^ N)) (fun v hv => by
      rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
      exact ((A v).le_of_opNorm_le (hM v hv) _).trans
        (mul_le_mul_of_nonneg_left (norm_sol_sub_picard hA hM hMr N hv) hM0)) hw
    have h1 := norm_sol_sub_picard hA hM hMr (u₀ := u₀) (N + 1) hw
    have h3 : (0 : ℝ) ≤ ‖u₀‖ * (1 / 2) ^ N := by positivity
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc ‖u₀‖ * (1 / 2) ^ (N + 1) + M * (‖u₀‖ * (1 / 2) ^ N) * r
        = (1 / 2 + M * r) * (‖u₀‖ * (1 / 2) ^ N) := by ring
      _ ≤ 1 * (‖u₀‖ * (1 / 2) ^ N) := mul_le_mul_of_nonneg_right (by linarith) h3
      _ = _ := one_mul _
  have ht : Tendsto (fun N : ℕ => ‖u₀‖ * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖u₀‖
  have h0 : ‖x‖ ≤ 0 := ge_of_tendsto' ht hx
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

include hA hM hMr in
theorem sol_hasDerivAt {w : ℂ} (hw : w ∈ ball z r) :
    HasDerivAt (sol z r A u₀) (A w (sol z r A u₀ w)) w := by
  have hg : DifferentiableOn ℂ (fun v => A v (sol z r A u₀ v)) (ball z r) :=
    hA.clm_apply (sol_diff hA hM hMr)
  have h := ((prim_spec hg).2 w hw).const_add u₀
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  exact sol_fixed hA hM hMr hv

include hA hM hMr in
theorem sol_center (hr : 0 < r) : sol z r A u₀ z = u₀ := by
  have := norm_sol_sub_picard hA hM hMr (u₀ := u₀) 0 (mem_ball_self hr)
  simp only [picard, pow_zero, mul_one] at this
  rw [sol]
  have h0 : ∀ n, picard z r A u₀ (n + 1) z - picard z r A u₀ n z = 0 := fun n => by
    rw [picard_zero_pt hA, picard_zero_pt hA, sub_self]
  simp [h0]

include hA hM hMr in
theorem norm_sol_le {w : ℂ} (hw : w ∈ ball z r) : ‖sol z r A u₀ w‖ ≤ 2 * ‖u₀‖ := by
  have := norm_sol_sub_picard hA hM hMr (u₀ := u₀) 0 hw
  simp only [picard, pow_zero, mul_one] at this
  calc ‖sol z r A u₀ w‖ = ‖(sol z r A u₀ w - u₀) + u₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖u₀‖ + ‖u₀‖ := (norm_add_le _ _).trans (add_le_add this le_rfl)
    _ = 2 * ‖u₀‖ := by ring

/-! ### Dependence on the data -/

omit [CompleteSpace E] in
theorem le_of_forall_halves {x b C : ℝ} (h : ∀ k : ℕ, x ≤ b + C * (1 / 2) ^ k) : x ≤ b := by
  have ht : Tendsto (fun k : ℕ => b + C * (1 / 2 : ℝ) ^ k) atTop (𝓝 b) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C).const_add b
  exact ge_of_tendsto' ht h

variable {B : ℂ → E →L[ℂ] E} {v₀ : E} (hB : DifferentiableOn ℂ B (ball z r))
  (hM' : ∀ w ∈ ball z r, ‖B w‖ ≤ M)

include hA hM hMr hB hM' in
/-- **Continuous dependence** on the coefficients and the initial value. -/
theorem norm_sol_sub_sol {ε : ℝ} (hε : ∀ w ∈ ball z r, ‖A w - B w‖ ≤ ε) {w : ℂ}
    (hw : w ∈ ball z r) :
    ‖sol z r A u₀ w - sol z r B v₀ w‖ ≤ 2 * (‖u₀ - v₀‖ + 2 * r * ε * ‖v₀‖) := by
  have hr : 0 < r := pos_of_mem_ball hw
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM w hw)
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hε w hw)
  set b := 2 * (‖u₀ - v₀‖ + 2 * r * ε * ‖v₀‖)
  set C := 2 * ‖u₀‖ + 2 * ‖v₀‖
  have hu := sol_diff hA hM hMr (u₀ := u₀)
  have hv := sol_diff hB hM' hMr (u₀ := v₀)
  suffices h : ∀ k : ℕ, ∀ w ∈ ball z r, ‖sol z r A u₀ w - sol z r B v₀ w‖ ≤ b + C * (1 / 2) ^ k by
    exact le_of_forall_halves fun k => h k w hw
  intro k
  induction k with
  | zero =>
    intro w hw
    simp only [pow_zero, mul_one]
    have : 0 ≤ b := by positivity
    calc ‖sol z r A u₀ w - sol z r B v₀ w‖ ≤ ‖sol z r A u₀ w‖ + ‖sol z r B v₀ w‖ := norm_sub_le _ _
      _ ≤ 2 * ‖u₀‖ + 2 * ‖v₀‖ := add_le_add (norm_sol_le hA hM hMr hw) (norm_sol_le hB hM' hMr hw)
      _ ≤ b + C := by linarith
  | succ k ih =>
    intro w hw
    have hg1 : DifferentiableOn ℂ (fun v => A v (sol z r A u₀ v - sol z r B v₀ v)) (ball z r) :=
      hA.clm_apply (hu.sub hv)
    have hg2 : DifferentiableOn ℂ (fun v => (A v - B v) (sol z r B v₀ v)) (ball z r) :=
      (hA.sub hB).clm_apply hv
    have hAu : DifferentiableOn ℂ (fun v => A v (sol z r A u₀ v)) (ball z r) := hA.clm_apply hu
    have hBv : DifferentiableOn ℂ (fun v => B v (sol z r B v₀ v)) (ball z r) := hB.clm_apply hv
    have e : sol z r A u₀ w - sol z r B v₀ w = (u₀ - v₀) +
        (prim z r (fun v => A v (sol z r A u₀ v - sol z r B v₀ v)) w +
          prim z r (fun v => (A v - B v) (sol z r B v₀ v)) w) := by
      rw [sol_fixed hA hM hMr hw, sol_fixed hB hM' hMr hw, ← prim_add hg1 hg2 hw]
      have hf : (fun v => A v (sol z r A u₀ v - sol z r B v₀ v) + (A v - B v) (sol z r B v₀ v)) =
          fun v => A v (sol z r A u₀ v) - B v (sol z r B v₀ v) := by
        funext v; simp only [map_sub, sub_apply]; abel
      rw [hf, prim_sub hAu hBv hw]; abel
    rw [e]
    have b1 := norm_prim_le hg1 (C := M * (b + C * (1 / 2) ^ k)) (fun v hv =>
      ((A v).le_of_opNorm_le (hM v hv) _).trans (mul_le_mul_of_nonneg_left (ih v hv) hM0)) hw
    have b2 := norm_prim_le hg2 (C := ε * (2 * ‖v₀‖)) (fun v hv =>
      ((A v - B v).le_of_opNorm_le (hε v hv) _).trans
        (mul_le_mul_of_nonneg_left (norm_sol_le hB hM' hMr hv) hε0)) hw
    have hbk : 0 ≤ b + C * (1 / 2) ^ k := by positivity
    calc ‖(u₀ - v₀) + (prim z r (fun v => A v (sol z r A u₀ v - sol z r B v₀ v)) w +
          prim z r (fun v => (A v - B v) (sol z r B v₀ v)) w)‖
        ≤ ‖u₀ - v₀‖ + (M * (b + C * (1 / 2) ^ k) * r + ε * (2 * ‖v₀‖) * r) :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add b1 b2)))
      _ ≤ ‖u₀ - v₀‖ + (1 / 2 * (b + C * (1 / 2) ^ k) + ε * (2 * ‖v₀‖) * r) := by
          have := mul_le_mul_of_nonneg_right hMr hbk
          nlinarith
      _ = b + C * (1 / 2) ^ (k + 1) := by simp only [b]; ring

/-! ### Uniqueness -/

omit [CompleteSpace E] in
/-- A disc on which the coefficients are bounded by `M` with `M r ≤ 1/2`. -/
theorem exists_good_ball {U : Set ℂ} (hU : IsOpen U) {A : ℂ → E →L[ℂ] E}
    (hA : ContinuousOn A U) {z : ℂ} (hz : z ∈ U) :
    ∃ r > 0, ∃ M, closedBall z r ⊆ U ∧ (∀ w ∈ closedBall z r, ‖A w‖ ≤ M) ∧ M * r ≤ 1 / 2 := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU z hz
  have hc : ∀ᶠ w in 𝓝 z, ‖A w‖ < ‖A z‖ + 1 :=
    ((hA z hz).continuousAt (hU.mem_nhds hz)).norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hc
  set M := ‖A z‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min (min δ ε / 2) (1 / (2 * M)), by positivity, M, ?_, ?_, ?_⟩
  · intro w hw
    apply hδU
    rw [mem_closedBall] at hw; rw [mem_ball]
    have := min_le_left (min δ ε / 2) (1 / (2 * M))
    have := min_le_left δ ε
    linarith
  · intro w hw
    rw [mem_closedBall] at hw
    refine (hεb ?_).le
    have := min_le_left (min δ ε / 2) (1 / (2 * M))
    have := min_le_right δ ε
    linarith
  · have := min_le_right (min δ ε / 2) (1 / (2 * M))
    calc M * min (min δ ε / 2) (1 / (2 * M)) ≤ M * (1 / (2 * M)) :=
          mul_le_mul_of_nonneg_left this hM.le
      _ = 1 / 2 := by field_simp

/-- **Uniqueness** of solutions on a connected open set. -/
theorem eqOn_of_sol {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {A : ℂ → E →L[ℂ] E}
    (hA : DifferentiableOn ℂ A U) {u v : ℂ → E} (hu : ∀ w ∈ U, HasDerivAt u (A w (u w)) w)
    (hv : ∀ w ∈ U, HasDerivAt v (A w (v w)) w) {z : ℂ} (hz : z ∈ U) (h0 : u z = v z) :
    EqOn u v U := by
  obtain ⟨r, hr, M, hrU, hM, hMr⟩ := exists_good_ball hU hA.continuousOn hz
  have hbU : ball z r ⊆ U := ball_subset_closedBall.trans hrU
  set d := fun w => u w - v w
  have hd : ∀ w ∈ U, HasDerivAt d (A w (d w)) w := fun w hw => by
    have := (hu w hw).sub (hv w hw)
    rw [← map_sub] at this; exact this
  have hdd : DifferentiableOn ℂ d U := fun w hw => (hd w hw).differentiableAt.differentiableWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (hdd.continuousOn.mono hrU)
  have hg : DifferentiableOn ℂ (fun w => A w (d w)) (ball z r) :=
    (hA.mono hbU).clm_apply (hdd.mono hbU)
  have hfix : ∀ w ∈ ball z r, d w = prim z r (fun w => A w (d w)) w := fun w hw =>
    prim_unique hg (by simp [d, h0]) (fun v hv => hd v (hbU hv)) hw
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM z (mem_closedBall_self hr.le))
  have hk : ∀ k : ℕ, ∀ w ∈ ball z r, ‖d w‖ ≤ 0 + C * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro w hw; simpa using hC w (ball_subset_closedBall hw)
    | succ k ih =>
      intro w hw
      rw [hfix w hw]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC z (mem_closedBall_self hr.le))
      refine (norm_prim_le hg (C := M * (C * (1 / 2) ^ k)) (fun v hv => ?_) hw).trans ?_
      · exact ((A v).le_of_opNorm_le (hM v (ball_subset_closedBall hv)) _).trans
          (mul_le_mul_of_nonneg_left (by simpa using ih v hv) hM0)
      · have h3 : 0 ≤ C * (1 / 2) ^ k := by positivity
        have := mul_le_mul_of_nonneg_right hMr h3
        calc M * (C * (1 / 2) ^ k) * r = M * r * (C * (1 / 2) ^ k) := by ring
          _ ≤ 1 / 2 * (C * (1 / 2) ^ k) := this
          _ = 0 + C * (1 / 2) ^ (k + 1) := by ring
  have hloc : u =ᶠ[𝓝 z] v := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    have := le_of_forall_halves fun k => hk k w hw
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hua : AnalyticOnNhd ℂ u U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt) hU
  have hva : AnalyticOnNhd ℂ v U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hv w hw).differentiableAt.differentiableWithinAt) hU
  exact hua.eqOn_of_preconnected_of_eventuallyEq hva hUc hz hloc

end SemialgMoments.ThmE.Analytic.ODE
