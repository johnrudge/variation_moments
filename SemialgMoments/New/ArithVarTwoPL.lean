module

public import SemialgMoments.New.ArithVarTwoPoly

/-!
# Piecewise affine maps along polygonal paths

* `lipschitz_polyPath`: polygonal paths are Lipschitz;
* `differentiableAt_comp_polyPath`: if `g : ℂ → ℂ` is real-affine on every segment whose end
  points have no node of the finite set `Nd` strictly between the real parts of `λ p`, `λ q`, then
  `τ ↦ g (polyPath N v τ)` is differentiable on `(0, 1)` off a finite set.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace SemialgMoments.ArithVar.Two

theorem abs_clampI_sub_le (x y : ℝ) : |clampI x - clampI y| ≤ |x - y| := by
  unfold clampI
  have h1 : |min x 1 - min y 1| ≤ |x - y| := by
    have := abs_min_sub_min_le_max x 1 y 1; simpa using this
  have h2 : |max 0 (min x 1) - max 0 (min y 1)| ≤ |min x 1 - min y 1| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  exact h2.trans h1

theorem lipschitz_polyPath (N : ℕ) (v : ℕ → ℂ) : ∃ L : NNReal, LipschitzWith L (polyPath N v) := by
  set C : ℝ := ∑ i ∈ Finset.range N, ‖v (i + 1) - v i‖ * N with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨⟨C, hC0⟩, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  change dist _ _ ≤ C * dist a b
  simp only [polyPath, dist_eq_norm]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hC, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_clampI_sub_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [show (N : ℝ) * a - i - (N * b - i) = N * (a - b) by ring, abs_mul, Nat.abs_cast,
    Real.norm_eq_abs]

/-- Real part of `λ · polyPath` on segment `i`: `α_i + β_i (N τ - i)`. -/
def segα (lam : ℂ) (v : ℕ → ℂ) (i : ℕ) : ℝ := (lam * v i).re
def segβ (lam : ℂ) (v : ℕ → ℂ) (i : ℕ) : ℝ := (lam * (v (i + 1) - v i)).re

open Classical in
/-- The exceptional times: the vertices and the crossings of the nodes. -/
def plExc (N : ℕ) (v : ℕ → ℂ) (lam : ℂ) (Nd : Finset ℝ) : Finset ℝ :=
  (Finset.range (N + 1)).image (fun j : ℕ => (j : ℝ) / N) ∪
    (Finset.range N).biUnion fun i => if segβ lam v i = 0 then ∅ else
      Nd.image fun ν => ((i : ℝ) + (ν - segα lam v i) / segβ lam v i) / N

theorem differentiableAt_comp_polyPath {g : ℂ → ℂ} {lam : ℂ} {Nd : Finset ℝ}
    (hg : ∀ p q : ℂ,
      (∀ ν ∈ Nd, ¬ (min (lam * p).re (lam * q).re < ν ∧ ν < max (lam * p).re (lam * q).re)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g (p + t * (q - p)) = g p + t * (g q - g p))
    {N : ℕ} (hN : 0 < N) (v : ℕ → ℂ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hF : τ ∉ plExc N v lam Nd) : DifferentiableAt ℝ (fun σ => g (polyPath N v σ)) τ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- the segment containing `τ`
  set i := ⌊(N : ℝ) * τ⌋₊ with hi
  have hNτ : 0 ≤ (N : ℝ) * τ := by nlinarith [hτ.1]
  have hi0 : (i : ℝ) ≤ N * τ := Nat.floor_le hNτ
  have hi1 : (N : ℝ) * τ < i + 1 := Nat.lt_floor_add_one _
  have hiN : i < N := by
    have : (N : ℝ) * τ < N := by nlinarith [hτ.2]
    have := lt_of_le_of_lt hi0 this
    exact_mod_cast this
  have hne : (i : ℝ) ≠ N * τ := by
    intro e
    apply hF
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩)
    rw [e]; field_simp
  have hi0' : (i : ℝ) < N * τ := lt_of_le_of_ne hi0 hne
  -- affine description of the segment
  set φ : ℝ → ℝ := fun σ => segα lam v i + segβ lam v i * (N * σ - i) with hφ
  have hpoly : ∀ σ, (i : ℝ) ≤ N * σ → (N : ℝ) * σ ≤ i + 1 →
      polyPath N v σ = v i + ((N * σ - i : ℝ) : ℂ) * (v (i + 1) - v i) :=
    fun σ h0 h1 => polyPath_eq_on_segment N v hiN h0 h1
  have hre : ∀ σ, (i : ℝ) ≤ N * σ → (N : ℝ) * σ ≤ i + 1 → (lam * polyPath N v σ).re = φ σ := by
    intro σ h0 h1
    rw [hpoly σ h0 h1, mul_add, Complex.add_re, mul_left_comm, Complex.re_ofReal_mul]
    simp only [hφ, segα, segβ]; ring
  -- a node-free neighbourhood
  have hgood : ∃ δ > 0, (i : ℝ) < N * (τ - δ) ∧ (N : ℝ) * (τ + δ) < i + 1 ∧
      ∀ ν ∈ Nd, ¬ (min (φ (τ - δ)) (φ (τ + δ)) < ν ∧ ν < max (φ (τ - δ)) (φ (τ + δ))) := by
    by_cases hβ : segβ lam v i = 0
    · have hc : ∀ σ, φ σ = segα lam v i := fun σ => by simp [hφ, hβ]
      refine ⟨min ((N * τ - i) / (2 * N)) ((i + 1 - N * τ) / (2 * N)), by
        apply lt_min <;> apply div_pos <;> linarith, ?_, ?_, fun ν _ h => ?_⟩
      · have := min_le_left ((N * τ - i) / (2 * N)) ((i + 1 - N * τ) / (2 * N))
        have e : (N : ℝ) * ((N * τ - i) / (2 * N)) = (N * τ - i) / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left this hNr.le]
      · have := min_le_right ((N * τ - i) / (2 * N)) ((i + 1 - N * τ) / (2 * N))
        have e : (N : ℝ) * ((i + 1 - N * τ) / (2 * N)) = (i + 1 - N * τ) / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left this hNr.le]
      · rw [hc, hc, min_self, max_self] at h; linarith [h.1, h.2]
    · -- `φ τ` is not a node
      have hφτ : ∀ ν ∈ Nd, φ τ ≠ ν := by
        intro ν hν e
        apply hF
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hiN, ?_⟩)
        rw [ite_eq_right hβ]
        refine Finset.mem_image.2 ⟨ν, hν, ?_⟩
        rw [← e]; simp only [hφ]; field_simp; ring
      obtain ⟨η, hη, hην⟩ : ∃ η > 0, ∀ ν ∈ Nd, η ≤ |φ τ - ν| := by
        refine ⟨(insert 1 (Nd.image fun ν => |φ τ - ν|)).min' (Finset.insert_nonempty _ _),
          ?_, fun ν hν => Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨ν, hν, rfl⟩))⟩
        rw [gt_iff_lt, Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact one_pos
        · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hy
          exact abs_pos.2 (sub_ne_zero.2 (hφτ ν hν))
      set δ := min (min ((N * τ - i) / (2 * N)) ((i + 1 - N * τ) / (2 * N)))
        (η / (2 * (|segβ lam v i| * N + 1))) with hδ
      have hδ0 : 0 < δ := by
        refine lt_min (lt_min ?_ ?_) ?_ <;> apply div_pos <;> nlinarith [abs_nonneg (segβ lam v i)]
      refine ⟨δ, hδ0, ?_, ?_, fun ν hν h => ?_⟩
      · have e : (N : ℝ) * ((N * τ - i) / (2 * N)) = (N * τ - i) / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left (hδ ▸ (min_le_left _ _).trans
          (min_le_left _ _) : δ ≤ (N * τ - i) / (2 * N)) hNr.le]
      · have e : (N : ℝ) * ((i + 1 - N * τ) / (2 * N)) = (i + 1 - N * τ) / 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left (hδ ▸ (min_le_left _ _).trans
          (min_le_right _ _) : δ ≤ (i + 1 - N * τ) / (2 * N)) hNr.le]
      · have hd : δ ≤ η / (2 * (|segβ lam v i| * N + 1)) := min_le_right _ _
        have hpos : 0 < 2 * (|segβ lam v i| * N + 1) := by positivity
        have hbd : ∀ s : ℝ, |s| ≤ δ → |φ (τ + s) - φ τ| < η := by
          intro s hs
          have : φ (τ + s) - φ τ = segβ lam v i * N * s := by simp only [hφ]; ring
          rw [this, abs_mul, abs_mul, Nat.abs_cast]
          have h1 : |s| * (2 * (|segβ lam v i| * N + 1)) ≤ η := by
            rw [le_div_iff₀ hpos] at hd; nlinarith
          nlinarith [abs_nonneg s, abs_nonneg (segβ lam v i)]
        have hm := hbd (-δ) (by rw [abs_neg, abs_of_pos hδ0])
        have hp := hbd δ (by rw [abs_of_pos hδ0])
        rw [← sub_eq_add_neg] at hm
        have := hην ν hν
        rcases le_total (φ (τ - δ)) (φ (τ + δ)) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at h
          rw [abs_lt] at hm hp
          rcases le_total (φ τ) ν with h2 | h2
          · rw [abs_of_nonpos (by linarith)] at this; linarith
          · rw [abs_of_nonneg (by linarith)] at this; linarith
        · rw [min_eq_right hle, max_eq_left hle] at h
          rw [abs_lt] at hm hp
          rcases le_total (φ τ) ν with h2 | h2
          · rw [abs_of_nonpos (by linarith)] at this; linarith
          · rw [abs_of_nonneg (by linarith)] at this; linarith
  obtain ⟨δ, hδ, hl, hr, hnode⟩ := hgood
  set p := polyPath N v (τ - δ)
  set q := polyPath N v (τ + δ)
  have hl' : (i : ℝ) ≤ N * (τ - δ) := hl.le
  have hr' : (N : ℝ) * (τ + δ) ≤ i + 1 := hr.le
  have hpq : ∀ ν ∈ Nd, ¬ (min (lam * p).re (lam * q).re < ν ∧ ν < max (lam * p).re (lam * q).re) := by
    rw [hre _ hl' (by nlinarith), hre _ (by nlinarith) hr']
    exact hnode
  -- `g ∘ polyPath` is affine near `τ`
  have hloc : (fun σ => g (polyPath N v σ)) =ᶠ[𝓝 τ]
      fun σ => g p + (((σ - (τ - δ)) / (2 * δ) : ℝ) : ℂ) * (g q - g p) := by
    filter_upwards [Ioo_mem_nhds (show τ - δ < τ by linarith) (show τ < τ + δ by linarith)]
      with σ hσ
    have ht0 : 0 ≤ (σ - (τ - δ)) / (2 * δ) := div_nonneg (by linarith [hσ.1]) (by linarith)
    have ht1 : (σ - (τ - δ)) / (2 * δ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [hσ.2]
    have hs0 : (i : ℝ) ≤ N * σ := by nlinarith [hσ.1]
    have hs1 : (N : ℝ) * σ ≤ i + 1 := by nlinarith [hσ.2]
    have e : polyPath N v σ = p + (((σ - (τ - δ)) / (2 * δ) : ℝ) : ℂ) * (q - p) := by
      simp only [p, q]
      rw [hpoly σ hs0 hs1, hpoly _ hl' (by nlinarith), hpoly _ (by nlinarith) hr']
      have hδ' : (2 * δ : ℝ) ≠ 0 := by positivity
      have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      push_cast
      field_simp
      ring
    rw [e, hg p q hpq _ ht0 ht1]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc
  fun_prop

end SemialgMoments.ArithVar.Two
