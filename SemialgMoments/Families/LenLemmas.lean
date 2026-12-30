module

public import SemialgMoments.Families.SANQ
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# One-variable lemmas for the KOS length argument

* `long_gap`: `N` points cut `(a, b)` into pieces, one of length `≥ (b - a)/(N + 1)`.
* `arsinh_speed`: `d/dc arsinh(s(c)/m) = s'(c)/√(m² + s(c)²)`, the antiderivative that controls
  the logarithmically divergent length near a face.
* `abs_sub_le_of_deriv_le`: a derivative comparison `|F'| ≤ G'` integrates to
  `|F v - F u| ≤ G v - G u`.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

/-- **Long gap.** A finite set with at most `n` points leaves a gap of length `≥ (b - a)/(n + 1)`
in `(a, b)`. -/
theorem long_gap : ∀ (n : ℕ) (F : Finset ℝ), F.card ≤ n → ∀ a b : ℝ, a < b →
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ b - a ≤ (n + 1) * (v - u) ∧ ∀ x ∈ F, x ∉ Ioo u v := by
  intro n
  induction n with
  | zero =>
    intro F hF a b hab
    have : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
    exact ⟨a, b, le_rfl, hab, le_rfl, by simp, by simp [this]⟩
  | succ n ih =>
    intro F hF a b hab
    classical
    set G := F.filter (· ∈ Ioo a b)
    by_cases hG : G.Nonempty
    · set m := G.min' hG
      have hmG : m ∈ G := G.min'_mem hG
      have hmF : m ∈ F := (Finset.mem_filter.1 hmG).1
      have hmI : m ∈ Ioo a b := (Finset.mem_filter.1 hmG).2
      have hmin : ∀ x ∈ F, x ∈ Ioo a b → m ≤ x := fun x hx hxI =>
        G.min'_le x (Finset.mem_filter.2 ⟨hx, hxI⟩)
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      by_cases hlong : (b - a) / ((n : ℝ) + 2) ≤ m - a
      · refine ⟨a, m, le_rfl, hmI.1, hmI.2.le, ?_, fun x hx hxI => ?_⟩
        · push_cast
          have := (div_le_iff₀ hn2).1 hlong
          linarith
        · have := hmin x hx ⟨hxI.1, hxI.2.trans hmI.2⟩
          exact absurd hxI.2 (not_lt.2 this)
      · push Not at hlong
        have hcard : (F.erase m).card ≤ n := by
          rw [Finset.card_erase_of_mem hmF]; omega
        obtain ⟨u, v, hu, huv, hv, hlen, hfree⟩ := ih (F.erase m) hcard m b hmI.2
        refine ⟨u, v, hmI.1.le.trans hu, huv, hv, ?_, fun x hx => ?_⟩
        · push_cast
          have h1 := (lt_div_iff₀ hn2).1 hlong
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          nlinarith
        · by_cases hxm : x = m
          · subst hxm; exact fun h => absurd h.1 (not_lt.2 hu)
          · exact hfree x (Finset.mem_erase.2 ⟨hxm, hx⟩)
    · refine ⟨a, b, le_rfl, hab, le_rfl, ?_, fun x hx hxI => hG ⟨x, ?_⟩⟩
      · push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      · exact Finset.mem_filter.2 ⟨hx, hxI⟩

/-- **The face antiderivative.** -/
theorem arsinh_speed {s : ℝ → ℝ} {c s' m : ℝ} (hm : 0 < m) (hs : HasDerivAt s s' c) :
    HasDerivAt (fun t => Real.arsinh (s t / m)) (s' / Real.sqrt (m ^ 2 + s c ^ 2)) c := by
  have h := (Real.hasDerivAt_arsinh (s c / m)).comp c (hs.div_const m)
  refine h.congr_deriv ?_
  have hm2 : Real.sqrt (m ^ 2 + s c ^ 2) = m * Real.sqrt (1 + (s c / m) ^ 2) := by
    rw [show m ^ 2 + s c ^ 2 = m ^ 2 * (1 + (s c / m) ^ 2) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hm.le]
  rw [hm2]; field_simp

/-- **Derivative comparison.** If `|F'| ≤ G'` on `(u, v)`, with `F`, `G` continuous on
`[u, v]`, then `|F v - F u| ≤ G v - G u`. -/
theorem abs_sub_le_of_deriv_le {F G F' G' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hG : ContinuousOn G (Icc u v))
    (hF' : ∀ c ∈ Ioo u v, HasDerivAt F (F' c) c) (hG' : ∀ c ∈ Ioo u v, HasDerivAt G (G' c) c)
    (hle : ∀ c ∈ Ioo u v, |F' c| ≤ G' c) : |F v - F u| ≤ G v - G u := by
  have h1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (F v - F u) ≤ G v - G u := by
    intro σ hσ
    -- `G - σ F` is monotone
    have hmono : MonotoneOn (fun t => G t - σ * F t) (Icc u v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
        (hG.sub (continuousOn_const.mul hF)) ?_ ?_
      · intro c hc
        rw [interior_Icc] at hc
        exact ((hG' c hc).sub ((hF' c hc).const_mul σ)).differentiableAt.differentiableWithinAt
      · intro c hc
        rw [interior_Icc] at hc
        have hd : HasDerivAt (fun t => G t - σ * F t) (G' c - σ * F' c) c :=
          (hG' c hc).sub ((hF' c hc).const_mul σ)
        rw [hd.deriv]
        have := hle c hc
        rcases hσ with rfl | rfl
        · linarith [le_abs_self (F' c)]
        · linarith [neg_abs_le (F' c)]
    have := hmono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    simp only at this; linarith
  rcases le_or_gt 0 (F v - F u) with h | h
  · rw [abs_of_nonneg h]; simpa using h1 1 (Or.inl rfl)
  · rw [abs_of_neg h]; have := h1 (-1) (Or.inr rfl); linarith

end SemialgMoments.Families.OMin
