module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Single valued functions with moderate growth are meromorphic

`meromorphicAt_of_bound`: a function holomorphic on a punctured disc about `0` and bounded there
by `C |z|^{-L}` is meromorphic at `0`. `meromorphicAt_of_log`: a function `v` of the logarithmic
coordinate, periodic under `w ↦ w + 2πi` and bounded by `C e^{-L Re w}` on the strip
`|Im w| ≤ π`, descends to `V(z) = v(log z)`, which is meromorphic at `0` and satisfies
`V(e^w) = v(w)`. This is Lemma mg(2).
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Metric Set
open scoped Real

namespace SemialgMoments.ThmE.Analytic

theorem meromorphicAt_of_bound {V : ℂ → ℂ} {ρ C L : ℝ} (hρ : 0 < ρ)
    (hV : DifferentiableOn ℂ V (ball 0 ρ \ {0}))
    (hb : ∀ z ∈ ball (0 : ℂ) ρ \ {0}, ‖V z‖ ≤ C * ‖z‖ ^ (-L)) : MeromorphicAt V 0 := by
  set n : ℕ := ⌈L⌉₊ + 1
  have hn : L < n := by
    have := Nat.le_ceil L
    simp only [n]; push_cast; linarith
  set g : ℂ → ℂ := fun z => (z - 0) ^ n • V z
  refine ⟨n, ?_⟩
  have hgd : DifferentiableOn ℂ g (ball 0 ρ \ {0}) := by
    intro z hz
    exact ((differentiableAt_id.sub_const 0).pow n).differentiableWithinAt.smul (hV z hz)
  have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : n ≠ 0)]
  have hgc : ContinuousAt g 0 := by
    rw [ContinuousAt, hg0]
    have hlim : Tendsto (fun z : ℂ => |C| * ‖z‖ ^ ((n : ℝ) - L)) (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun x : ℝ => x ^ ((n : ℝ) - L)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith))
      have h2 : Tendsto (fun z : ℂ => ‖z‖ ^ ((n : ℝ) - L)) (𝓝 0) (𝓝 0) := by
        have := h1.tendsto.comp (by simpa using (continuous_norm.tendsto (0 : ℂ)) :
          Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0))
        simpa [Real.zero_rpow (show (n : ℝ) - L ≠ 0 by linarith), Function.comp_def] using this
      simpa using h2.const_mul |C|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hg0, norm_zero]; positivity
    · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have := hb z ⟨hz, hz0⟩
      simp only [g, sub_zero, smul_eq_mul, norm_mul, norm_pow]
      calc ‖z‖ ^ n * ‖V z‖ ≤ ‖z‖ ^ n * (C * ‖z‖ ^ (-L)) := by gcongr
        _ ≤ ‖z‖ ^ n * (|C| * ‖z‖ ^ (-L)) := by gcongr; exact le_abs_self C
        _ = |C| * ‖z‖ ^ ((n : ℝ) - L) := by
          rw [Real.rpow_sub hpos, Real.rpow_natCast, Real.rpow_neg hpos.le]; field_simp
  have hgD : DifferentiableOn ℂ g (ball 0 ρ) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hρ)).1
      ⟨hgd, hgc⟩
  exact hgD.analyticAt (ball_mem_nhds 0 hρ)

/-- Periodicity under all integer multiples of `2πi`. -/
theorem periodic_int {v : ℂ → ℂ} {c : ℝ}
    (hper : ∀ w : ℂ, w.re < c → v (w + 2 * π * I) = v w) (w : ℂ) (hw : w.re < c) (k : ℤ) :
    v (w + k * (2 * π * I)) = v w := by
  have hre : ∀ k : ℤ, (w + k * (2 * π * I)).re < c := fun k => by simpa using hw
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := hper (w + (k : ℤ) * (2 * π * I)) (hre k)
    rw [← ih, ← this]; congr 1; push_cast; ring
  | pred k ih =>
    have := hper (w + (-(k : ℤ) - 1 : ℤ) * (2 * π * I)) (hre _)
    rw [← ih, ← this]; congr 1; push_cast; ring

theorem eq_of_exp {v : ℂ → ℂ} {c : ℝ}
    (hper : ∀ w : ℂ, w.re < c → v (w + 2 * π * I) = v w) {w w' : ℂ} (hw : w.re < c)
    (h : cexp w' = cexp w) : v w' = v w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  rw [hk]; exact periodic_int hper w hw k

/-- **Lemma mg(2)** in the logarithmic coordinate. -/
theorem meromorphicAt_of_log {v : ℂ → ℂ} {c : ℝ} (hv : DifferentiableOn ℂ v {w | w.re < c})
    (hper : ∀ w : ℂ, w.re < c → v (w + 2 * π * I) = v w) {C L : ℝ}
    (hbd : ∀ w : ℂ, w.re < c → |w.im| ≤ π → ‖v w‖ ≤ C * Real.exp (-L * w.re)) :
    MeromorphicAt (fun z => v (log z)) 0 ∧ ∀ w : ℂ, w.re < c → v (log (cexp w)) = v w := by
  have hexp : ∀ w : ℂ, w.re < c → v (log (cexp w)) = v w := fun w hw =>
    eq_of_exp hper hw (Complex.exp_log (Complex.exp_ne_zero w))
  refine ⟨?_, hexp⟩
  set ρ := Real.exp c
  have hρ : 0 < ρ := Real.exp_pos c
  have hlogre : ∀ z ∈ ball (0 : ℂ) ρ \ {0}, (log z).re < c := by
    rintro z ⟨hz, hz0⟩
    rw [Complex.log_re]
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [mem_ball_zero_iff] at hz
    calc Real.log ‖z‖ < Real.log ρ := Real.log_lt_log hpos hz
      _ = c := Real.log_exp c
  refine meromorphicAt_of_bound (L := L) (C := C) hρ ?_ ?_
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    by_cases hs : z ∈ slitPlane
    · exact ((hv _ (hlogre z hz)).differentiableAt
        ((isOpen_lt continuous_re continuous_const).mem_nhds (hlogre z hz))).comp z
        (Complex.differentiableAt_log hs) |>.differentiableWithinAt
    · -- on the negative axis use the branch `log (-z) + πi`
      have hs' : -z ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        push Not at hs
        left
        have : z.re ≠ 0 := fun h => hz0 (Complex.ext h hs.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
      set ℓ : ℂ → ℂ := fun x => log (-x) + π * I
      have hℓre : ∀ x, x ≠ 0 → (ℓ x).re = (log x).re := fun x hx => by
        simp [ℓ, Complex.log_re]
      have hexpℓ : ∀ x, x ≠ 0 → cexp (ℓ x) = x := fun x hx => by
        simp only [ℓ, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hx)]
        rw [Complex.exp_pi_mul_I]; ring
      have hloc : ∀ᶠ x in 𝓝 z, v (log x) = v (ℓ x) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz0,
          (isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with x hx hxb
        have hx0 : x ≠ 0 := hx
        exact eq_of_exp hper (by rw [hℓre x hx0]; exact hlogre x hxb)
          ((Complex.exp_log hx0).trans (hexpℓ x hx0).symm)
      have hd : DifferentiableAt ℂ (fun x => v (ℓ x)) z := by
        have hre : (ℓ z).re < c := by rw [hℓre z hz0]; exact hlogre z hz
        exact ((hv _ hre).differentiableAt
          ((isOpen_lt continuous_re continuous_const).mem_nhds hre)).comp z
          (((Complex.differentiableAt_log hs').comp z differentiableAt_id.neg).add_const _)
      exact (hd.congr_of_eventuallyEq hloc).differentiableWithinAt
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h := hbd (log z) (hlogre z hz)
      (abs_le.2 ⟨(Complex.neg_pi_lt_log_im z).le, Complex.log_im_le_pi z⟩)
    rw [Complex.log_re] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hpos]
    ring_nf

end SemialgMoments.ThmE.Analytic
