module

public import SemialgMoments.Families.RootLimit

/-!
# Piecewise linear interpolation

For strictly increasing `p₀ < … < p_{m-1}` and `q₀ < … < q_{m-1}`, `pl m p q` is the increasing
piecewise linear map with `pl m p q pⱼ = qⱼ`, of slope `1` outside `[p₀, p_{m-1}]`:

`pl m p q y = q₀ + min (y - p₀) 0 + ∑ᵢ sᵢ (clamp y pᵢ p_{i+1} - pᵢ) + max (y - p_{m-1}) 0`,

with slopes `sᵢ = (q_{i+1} - qᵢ) / (p_{i+1} - pᵢ)`.

* `pl_affine`, `pl_le`, `pl_ge`: it is affine on each piece.
* `pl_strictMono`, `pl_pl`: it is strictly increasing, with inverse `pl m q p`.
* `pl_at`: it maps `pⱼ` to `qⱼ`.

Its joint continuity in the data is evident from the formula.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

/-- `y` clamped to `[a, b]`, minus `a`. -/
def clampd (y a b : ℝ) : ℝ := min (max y a) b - a

/-- Piecewise linear interpolation. -/
def pl (m : ℕ) (p q : ℕ → ℝ) (y : ℝ) : ℝ :=
  if m = 0 then y else
    q 0 + min (y - p 0) 0 +
      ∑ i ∈ Finset.range (m - 1), (q (i + 1) - q i) / (p (i + 1) - p i) * clampd y (p i) (p (i + 1)) +
      max (y - p (m - 1)) 0

variable {m : ℕ} {p q : ℕ → ℝ}

/-- Strictly increasing on the first `m` indices. -/
def SIncr (m : ℕ) (p : ℕ → ℝ) : Prop := ∀ i j, i < j → j < m → p i < p j

theorem SIncr.le {m : ℕ} {p : ℕ → ℝ} (h : SIncr m p) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    p i ≤ p j := by
  rcases hij.lt_or_eq with h' | rfl
  · exact (h i j h' hj).le
  · exact le_rfl

theorem clampd_of_le {y a b : ℝ} (hab : a ≤ b) (hy : y ≤ a) : clampd y a b = 0 := by
  simp [clampd, max_eq_right hy, min_eq_left hab]

theorem clampd_of_ge {y a b : ℝ} (hab : a ≤ b) (hy : b ≤ y) : clampd y a b = b - a := by
  simp [clampd, max_eq_left (hab.trans hy), min_eq_right hy]

theorem clampd_of_mem {y a b : ℝ} (hy : a ≤ y) (hy' : y ≤ b) : clampd y a b = y - a := by
  simp [clampd, max_eq_left hy, min_eq_left hy']

/-- The sum of the clamped terms when `pⱼ ≤ y ≤ p_{j+1}`. -/
theorem sum_clamp (hp : SIncr m p) {j : ℕ} (hj : j + 1 < m) {y : ℝ} (h1 : p j ≤ y)
    (h2 : y ≤ p (j + 1)) :
    ∑ i ∈ Finset.range (m - 1), (q (i + 1) - q i) / (p (i + 1) - p i) * clampd y (p i) (p (i + 1)) =
      (q j - q 0) + (q (j + 1) - q j) / (p (j + 1) - p j) * (y - p j) := by
  have hsplit : Finset.range (m - 1) = Finset.range j ∪ {j} ∪ Finset.Ico (j + 1) (m - 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · have hA : ∑ i ∈ Finset.range j, (q (i + 1) - q i) / (p (i + 1) - p i) *
        clampd y (p i) (p (i + 1)) = q j - q 0 := by
      rw [← Finset.sum_range_sub (f := q)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt := hp i (i + 1) (by omega) (by omega)
      rw [clampd_of_ge hlt.le ((hp.le (show i + 1 ≤ j by omega) (by omega)).trans h1)]
      field_simp [sub_ne_zero.2 hlt.ne']
    have hC : ∑ i ∈ Finset.Ico (j + 1) (m - 1), (q (i + 1) - q i) / (p (i + 1) - p i) *
        clampd y (p i) (p (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hlt := hp i (i + 1) (by omega) (by omega)
      rw [clampd_of_le hlt.le (h2.trans (hp.le (show j + 1 ≤ i by omega) (by omega))), mul_zero]
    rw [hA, hC, clampd_of_mem h1 h2]; ring
  · exact Finset.disjoint_singleton_right.2 (by simp)
  · rw [Finset.disjoint_left]; intro i hi hi'
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hi
    rw [Finset.mem_Ico] at hi'; omega

theorem pl_affine (hp : SIncr m p) {j : ℕ} (hj : j + 1 < m) {y : ℝ} (h1 : p j ≤ y)
    (h2 : y ≤ p (j + 1)) :
    pl m p q y = q j + (q (j + 1) - q j) / (p (j + 1) - p j) * (y - p j) := by
  have hm : m ≠ 0 := by omega
  have h0 : p 0 ≤ y := (hp.le (Nat.zero_le j) (by omega)).trans h1
  have hl : y ≤ p (m - 1) := h2.trans (hp.le (show j + 1 ≤ m - 1 by omega) (by omega))
  rw [pl, ite_eq_right hm, sum_clamp hp hj h1 h2, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem pl_le (hm : m ≠ 0) (hp : SIncr m p) {y : ℝ} (hy : y ≤ p 0) :
    pl m p q y = q 0 + (y - p 0) := by
  rw [pl, ite_eq_right hm, min_eq_left (by linarith),
    max_eq_right (by linarith [hp.le (Nat.zero_le (m - 1)) (by omega)])]
  rw [Finset.sum_eq_zero fun i hi => by
    rw [Finset.mem_range] at hi
    rw [clampd_of_le (hp i (i + 1) (by omega) (by omega)).le
      (hy.trans (hp.le (Nat.zero_le i) (by omega))), mul_zero]]
  ring

theorem pl_ge (hm : m ≠ 0) (hp : SIncr m p) {y : ℝ} (hy : p (m - 1) ≤ y) :
    pl m p q y = q (m - 1) + (y - p (m - 1)) := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · simp only [pl, one_ne_zero, ite_false, Nat.sub_self, Finset.range_zero, Finset.sum_empty]
    rw [min_eq_right (by simpa using hy), max_eq_left (by simpa using hy)]; ring
  · have := pl_affine (q := q) hp (j := m - 2) (by omega) (y := p (m - 1))
      (hp.le (by omega) (by omega)) (by rw [show m - 2 + 1 = m - 1 by omega])
    rw [pl, ite_eq_right hm] at this ⊢
    have hsum := sum_clamp (q := q) hp (j := m - 2) (by omega) (y := p (m - 1))
      (hp.le (by omega) (by omega)) (by rw [show m - 2 + 1 = m - 1 by omega])
    have hsum' := sum_clamp (q := q) hp (j := m - 2) (by omega) (y := p (m - 1))
      (hp.le (by omega) (by omega)) (by rw [show m - 2 + 1 = m - 1 by omega])
    -- the clamped terms are saturated for `y ≥ p_{m-1}`
    have hsat : ∀ i ∈ Finset.range (m - 1), clampd y (p i) (p (i + 1)) =
        clampd (p (m - 1)) (p i) (p (i + 1)) := fun i hi => by
      rw [Finset.mem_range] at hi
      have hlt := hp i (i + 1) (by omega) (by omega)
      have hle : p (i + 1) ≤ p (m - 1) := hp.le (by omega) (by omega)
      rw [clampd_of_ge hlt.le (hle.trans hy), clampd_of_ge hlt.le hle]
    rw [Finset.sum_congr rfl fun i hi => by rw [hsat i hi], hsum,
      min_eq_right (by linarith [hp.le (Nat.zero_le (m - 1)) (show m - 1 < m by omega)]),
      max_eq_left (by linarith)]
    rw [show m - 2 + 1 = m - 1 by omega]
    have hne : p (m - 1) - p (m - 2) ≠ 0 :=
      sub_ne_zero.2 (hp (m - 2) (m - 1) (by omega) (by omega)).ne'
    field_simp
    ring

theorem pl_at (hp : SIncr m p) {j : ℕ} (hj : j < m) : pl m p q (p j) = q j := by
  have hm : m ≠ 0 := by omega
  rcases (show j + 1 < m ∨ j = m - 1 by omega) with h | rfl
  · rw [pl_affine hp h le_rfl (hp (j) (j + 1) (by omega) h).le]; ring
  · rw [pl_ge hm hp le_rfl]; ring

/-- Every point lies in one of the pieces. -/
theorem locate_pl (hm : m ≠ 0) (hp : SIncr m p) (y : ℝ) :
    y ≤ p 0 ∨ p (m - 1) ≤ y ∨ ∃ j, j + 1 < m ∧ p j ≤ y ∧ y ≤ p (j + 1) := by
  classical
  by_cases h0 : y ≤ p 0
  · exact Or.inl h0
  by_cases hl : p (m - 1) ≤ y
  · exact Or.inr (Or.inl hl)
  push Not at h0 hl
  -- the last index with `p j ≤ y`
  have hex : ∃ j, j < m ∧ y < p j := ⟨m - 1, by omega, hl⟩
  obtain ⟨hj₁m, hj₁⟩ := Nat.find_spec hex
  set j₁ := Nat.find hex with hj₁def
  have hj₁0 : j₁ ≠ 0 := by intro h; rw [h] at hj₁; linarith
  have hprev := Nat.find_min hex (show j₁ - 1 < j₁ by omega)
  push Not at hprev
  refine Or.inr (Or.inr ⟨j₁ - 1, by omega, hprev (by omega), ?_⟩)
  rw [show j₁ - 1 + 1 = j₁ by omega]; exact hj₁.le

theorem slope_pos (hp : SIncr m p) (hq : SIncr m q) {j : ℕ} (hj : j + 1 < m) :
    0 < (q (j + 1) - q j) / (p (j + 1) - p j) :=
  div_pos (sub_pos.2 (hq j (j + 1) (by omega) hj)) (sub_pos.2 (hp j (j + 1) (by omega) hj))

/-- `pl m p q` maps each piece into the corresponding piece. -/
theorem pl_mem (hp : SIncr m p) (hq : SIncr m q) {j : ℕ} (hj : j + 1 < m) {y : ℝ}
    (h1 : p j ≤ y) (h2 : y ≤ p (j + 1)) :
    q j ≤ pl m p q y ∧ pl m p q y ≤ q (j + 1) := by
  rw [pl_affine hp hj h1 h2]
  have hs := slope_pos hp hq hj
  have hd : 0 < p (j + 1) - p j := sub_pos.2 (hp j (j + 1) (by omega) hj)
  constructor
  · nlinarith
  · have : (q (j + 1) - q j) / (p (j + 1) - p j) * (y - p j) ≤ q (j + 1) - q j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith [hq j (j + 1) (by omega) hj]
    linarith

/-- **The inverse.** -/
theorem pl_pl (hp : SIncr m p) (hq : SIncr m q) (y : ℝ) : pl m q p (pl m p q y) = y := by
  by_cases hm : m = 0
  · simp [pl, hm]
  rcases locate_pl hm hp y with h | h | ⟨j, hj, h1, h2⟩
  · rw [pl_le hm hp h, pl_le hm hq (by linarith)]; ring
  · rw [pl_ge hm hp h, pl_ge hm hq (by linarith)]; ring
  · obtain ⟨k1, k2⟩ := pl_mem (q := q) hp hq hj h1 h2
    rw [pl_affine hq hj k1 k2, pl_affine hp hj h1 h2]
    have hs := slope_pos hp hq hj
    have hd : p (j + 1) - p j ≠ 0 := sub_ne_zero.2 (hp j (j + 1) (by omega) hj).ne'
    have hd' : q (j + 1) - q j ≠ 0 := sub_ne_zero.2 (hq j (j + 1) (by omega) hj).ne'
    field_simp
    ring

theorem pl_strictMono (hp : SIncr m p) (hq : SIncr m q) : StrictMono (pl m p q) := by
  by_cases hm : m = 0
  · intro a b h; simpa [pl, hm] using h
  -- `pl` is monotone on each piece, hence monotone; injective since it has an inverse
  have hmono : Monotone (pl m p q) := by
    intro a b hab
    -- the formula is a sum of monotone terms
    simp only [pl, ite_eq_right hm]
    have hsum : ∑ i ∈ Finset.range (m - 1), (q (i + 1) - q i) / (p (i + 1) - p i) *
        clampd a (p i) (p (i + 1)) ≤ ∑ i ∈ Finset.range (m - 1),
        (q (i + 1) - q i) / (p (i + 1) - p i) * clampd b (p i) (p (i + 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_left ?_ (slope_pos hp hq (by omega)).le
      simp only [clampd]
      gcongr
    have h1 : min (a - p 0) 0 ≤ min (b - p 0) 0 := min_le_min_right _ (by linarith)
    have h2 : max (a - p (m - 1)) 0 ≤ max (b - p (m - 1)) 0 := max_le_max_right _ (by linarith)
    linarith
  exact hmono.strictMono_of_injective fun a b h => by
    rw [← pl_pl hp hq a, h, pl_pl hp hq b]

end SemialgMoments.Families.OMin
