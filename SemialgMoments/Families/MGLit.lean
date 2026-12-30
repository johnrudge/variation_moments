module

public import SemialgMoments.ThmE.Analytic.Mero
public import SemialgMoments.ThmE.Analytic.NilssonBound

/-!
# Lemma mg (2) and (3), as stated

In the logarithmic coordinate `w = log z` about `p`, an element of `𝒩_p` is a function `u`
holomorphic on a half plane `Re w < c` with a Nilsson representation (`Nils u`). It is single
valued when `u (w + 2πi) = u w`.

(2) A single valued element of `𝒩_p` is meromorphic at `p`.
(3) If `f, g ∈ 𝒩_p`, `f ≠ 0`, the local monodromy multiplies `f` by a constant and `g/f` is single
valued, then `g/f` is meromorphic at `p` and the zeros of `f` do not accumulate at `p`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric
open scoped Real

namespace SemialgMoments.ThmE.Analytic

/-- **Lemma mg(2).** -/
theorem mg_two {u : ℂ → ℂ} (hu : Nils u) {c : ℝ} (hd : DifferentiableOn ℂ u {w | w.re < c})
    (hper : ∀ w : ℂ, w.re < c → u (w + 2 * π * I) = u w) :
    MeromorphicAt (fun z => u (Complex.log z)) 0 := by
  obtain ⟨R⟩ := hu
  obtain ⟨C, L, c', -, hbd⟩ := R.upper π
  set c'' := min c c'
  exact (meromorphicAt_of_log (c := c'') (hd.mono fun w (hw : w.re < c'') =>
      (show w.re < c from lt_of_lt_of_le hw (min_le_left _ _)))
    (fun w hw => hper w (lt_of_lt_of_le hw (min_le_left _ _)))
    (fun w hw him => hbd w (lt_of_lt_of_le hw (min_le_right _ _)) him)).1

theorem shift_nat {f : ℂ → ℂ} {c : ℝ} {κ : ℂ}
    (hκ : ∀ w : ℂ, w.re < c → f (w + 2 * π * I) = κ * f w) :
    ∀ (n : ℕ) (w : ℂ), w.re < c → f (w + n * (2 * π * I)) = κ ^ n * f w := by
  intro n
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have := hκ (w + n * (2 * π * I)) (by simpa using hw)
    rw [show w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I by
      push_cast; ring, this, ih w hw, pow_succ]
    ring

theorem shift_zpow {f : ℂ → ℂ} {c : ℝ} {κ : ℂ}
    (hκ : ∀ w : ℂ, w.re < c → f (w + 2 * π * I) = κ * f w) (hκ0 : κ ≠ 0) :
    ∀ (k : ℤ) (w : ℂ), w.re < c → f (w + k * (2 * π * I)) = κ ^ k * f w := by
  intro k w hw
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using shift_nat hκ n w hw
  · have h := shift_nat hκ n (w + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I)) (by simpa using hw)
    rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) + n * (2 * π * I) = w by push_cast; ring] at h
    rw [zpow_neg, zpow_natCast, h]
    field_simp

/-- **Lemma mg(3).** -/
theorem mg_three {f g : ℂ → ℂ} (hf : Nils f) (hg : Nils g) {c : ℝ}
    (hfd : DifferentiableOn ℂ f {w | w.re < c}) (hgd : DifferentiableOn ℂ g {w | w.re < c})
    (hne : ¬ ∃ c' : ℝ, ∀ w : ℂ, w.re < c' → f w = 0) {κ : ℂ}
    (hκ : ∀ w : ℂ, w.re < c → f (w + 2 * π * I) = κ * f w)
    (hsv : ∀ w : ℂ, w.re < c → g (w + 2 * π * I) * f w = g w * f (w + 2 * π * I)) :
    (∃ c' : ℝ, ∀ w : ℂ, w.re < c' → f w ≠ 0) ∧
      MeromorphicAt (fun z => g (Complex.log z) / f (Complex.log z)) 0 := by
  obtain ⟨Rf⟩ := hf
  obtain ⟨Rg⟩ := hg
  obtain ⟨κ₀, hκ₀, L, c1, hlow⟩ := Rf.lower hne π
  obtain ⟨C, Lg, c3, hC, hup⟩ := Rg.upper π
  set c2 := min c c1 with hc2
  have hre : ∀ (w : ℂ) (k : ℤ), (w + k * (2 * π * I)).re = w.re := fun w k => by simp
  have hstrip : ∀ w : ℂ, w.re < c1 → |w.im| ≤ π → f w ≠ 0 := fun w hw him h0 => by
    have := hlow w hw him
    rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (mul_pos hκ₀ (Real.exp_pos _)))
  -- `κ ≠ 0`
  have hκ0 : κ ≠ 0 := by
    intro h0
    set w : ℂ := ((c2 - 1 : ℝ) : ℂ) - 2 * π * I
    have hw : w.re < c := by
      simp only [w, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; simp
      linarith [min_le_left c c1]
    have h1 := hκ w hw
    rw [h0, zero_mul] at h1
    refine hstrip (w + 2 * π * I) ?_ ?_ h1
    · simp only [w, sub_add_cancel, ofReal_re]; linarith [min_le_right c c1]
    · simp only [w, sub_add_cancel, ofReal_im, abs_zero]; positivity
  have hnz : ∀ w : ℂ, w.re < c2 → f w ≠ 0 := by
    intro w hw
    set k : ℤ := ⌊(w.im + π) / (2 * π)⌋
    set w' := w + ((-k : ℤ) : ℂ) * (2 * π * I)
    have hw' : w'.re < c2 := by simpa [w'] using hw
    have hπ : 0 < 2 * π := by positivity
    have him : |w'.im| ≤ π := by
      have e : w'.im = w.im - k * (2 * π) := by simp [w']; ring
      have h1 := Int.floor_le ((w.im + π) / (2 * π))
      have h2 := Int.lt_floor_add_one ((w.im + π) / (2 * π))
      rw [le_div_iff₀ hπ] at h1
      rw [div_lt_iff₀ hπ] at h2
      rw [e, abs_le]
      constructor <;> nlinarith
    have hf' := hstrip w' (lt_of_lt_of_le hw' (min_le_right _ _)) him
    have hwk : w = w' + (k : ℂ) * (2 * π * I) := by simp [w']
    rw [hwk, shift_zpow hκ hκ0 k w' (lt_of_lt_of_le hw' (min_le_left _ _))]
    exact mul_ne_zero (zpow_ne_zero _ hκ0) hf'
  refine ⟨⟨c2, hnz⟩, ?_⟩
  set c4 := min c2 c3
  have h4 : ∀ w : ℂ, w.re < c4 → w.re < c2 := fun w hw => lt_of_lt_of_le hw (min_le_left _ _)
  have h4c : ∀ w : ℂ, w.re < c4 → w.re < c := fun w hw =>
    lt_of_lt_of_le (h4 w hw) (min_le_left _ _)
  refine (meromorphicAt_of_log (v := fun w => g w / f w) (c := c4) (C := C / κ₀) (L := Lg + L)
    (fun w (hw : w.re < c4) => ((hgd w (h4c w hw)).div (hfd w (h4c w hw)) (hnz w (h4 w hw))).mono
      fun z (hz : z.re < c4) => h4c z hz) ?_ ?_).1
  · intro w hw
    have hw2 : (w + 2 * π * I).re < c2 := by simpa using h4 w hw
    have e1 := hsv w (h4c w hw)
    have n1 := hnz w (h4 w hw)
    have n2 := hnz _ hw2
    field_simp
    linear_combination e1
  · intro w hw him
    have hl := hlow w (lt_of_lt_of_le (h4 w hw) (min_le_right _ _)) him
    have hu := hup w (lt_of_lt_of_le hw (min_le_right _ _)) him
    have hfpos : 0 < ‖f w‖ := norm_pos_iff.2 (hnz w (h4 w hw))
    rw [norm_div, div_le_iff₀ hfpos]
    calc ‖g w‖ ≤ C * Real.exp (-Lg * w.re) := hu
      _ = C / κ₀ * Real.exp (-(Lg + L) * w.re) * (κ₀ * Real.exp (L * w.re)) := by
        rw [show -(Lg + L) * w.re = -Lg * w.re + -(L * w.re) by ring, Real.exp_add,
          Real.exp_neg]
        field_simp
      _ ≤ C / κ₀ * Real.exp (-(Lg + L) * w.re) * ‖f w‖ := by
        gcongr

end SemialgMoments.ThmE.Analytic

end
