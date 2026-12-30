module

public import SemialgMoments.Families.G1Piece
public import SemialgMoments.Families.G1Fat

/-!
# One straightened region

`region_eCont`: on a region `R` where `∂_jφ > 0`, the fibre integral
`r ↦ ∫_{(r,x) ∈ Σ(R)} K(r,x) dx` is continuous at every small `r` outside a finite set, provided
the integrand `F = |det DΣ| · K∘Σ` is bounded and `∂_jφ` is bounded below on `{φ ≥ r₁}`, for
every `r₁ > 0`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence Geo

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

theorem sa_region (lo hi : Fin (M + 1) → ℝ) :
    SA univ fun y : Fin (M + 1) → ℝ => y ∈ region lo hi := by
  have : ∀ y : Fin (M + 1) → ℝ, y ∈ region lo hi ↔ ∀ i, lo i < y i ∧ y i < hi i := fun y => by
    simp [region, Set.mem_pi]
  simp only [this]
  have hlo : ∀ i, SA.Const univ (lo i) := fun i => SA.of_mem (mem_univ _)
  have hhi : ∀ i, SA.Const univ (hi i) := fun i => SA.of_mem (mem_univ _)
  sadef

theorem sa_straight_image {j : Fin (M + 1)} {φ : (Fin (M + 1) → ℝ) → ℝ} (hφ : SA univ φ)
    (lo hi : Fin (M + 1) → ℝ) :
    SA univ fun b : Fin (M + 1) → ℝ => b ∈ straight j φ '' region lo hi := by
  have hR := sa_region lo hi
  have : ∀ b : Fin (M + 1) → ℝ, b ∈ straight j φ '' region lo hi ↔
      ∃ y : Fin (M + 1) → ℝ, y ∈ region lo hi ∧ b 0 = φ y ∧ ∀ k, b k.succ = y (j.succAbove k) := by
    intro b
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl, fun k => rfl⟩
    · rintro ⟨y, hy, h0, hk⟩
      refine ⟨y, hy, ?_⟩
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact h0.symm
      · exact (hk k).symm
  simp only [this]
  sadef

theorem sa_frontier {N : ℕ} {U : Set (Fin N → ℝ)} (hU : SA univ fun b => b ∈ U) (hUo : IsOpen U) :
    SA univ fun b => b ∈ frontier U := by
  have : ∀ b, b ∈ frontier U ↔ (∀ ε : ℝ, 0 < ε → ∃ b' : Fin N → ℝ, b' ∈ U ∧
      ∀ i, |b' i - b i| < ε) ∧ b ∉ U := by
    intro b
    rw [frontier, hUo.interior_eq, Set.mem_sdiff, Metric.mem_closure_iff]
    refine and_congr (forall₂_congr fun ε hε => exists_congr fun b' => and_congr_right fun _ => ?_)
      Iff.rfl
    rw [dist_comm, dist_pi_lt_iff hε]
    simp only [Real.dist_eq]
  simp only [this]
  sadef

theorem volume_frontier {N : ℕ} {U : Set (Fin N → ℝ)} (hU : SA univ fun b => b ∈ U)
    (hUo : IsOpen U) : volume (frontier U) = 0 := by
  refine SemialgMoments.VolTame.volume_zero_of_sa (sa_frontier hU hUo) ?_
  rw [← frontier_compl]
  exact interior_frontier hUo.isClosed_compl

section

variable {j : Fin (M + 1)} {φ : (Fin (M + 1) → ℝ) → ℝ} {lo hi : Fin (M + 1) → ℝ}

/-- **One region.** -/
theorem region_eCont (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) (hφsa : SA univ φ)
    {Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)} (hSi : InjOn Sg (region lo hi))
    (hSd : ∀ y ∈ region lo hi, DifferentiableAt ℝ Sg y) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hSφ : ∀ y ∈ region lo hi, (Sg y 0 ∈ Ioo 0 ε₀ ∨ φ y ∈ Ioo 0 ε₀) → Sg y 0 = φ y)
    (K : (Fin (M + 1) → ℝ) → ℂ)
    (hF : ContinuousOn (fun y => ((|(fderiv ℝ Sg y).det| : ℝ) : ℂ) * K (Sg y)) (region lo hi))
    (hφ' : ContinuousOn (fun y => fderiv ℝ φ y (Pi.single j 1)) (region lo hi))
    (hbd : ∀ r₁ > 0, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y ∈ region lo hi, r₁ ≤ φ y →
      ‖((|(fderiv ℝ Sg y).det| : ℝ) : ℂ) * K (Sg y)‖ ≤ C ∧ c ≤ fderiv ℝ φ y (Pi.single j 1)) :
    ECont fun r => ∫ x in {x | Fin.cons r x ∈ Sg '' region lo hi}, K (Fin.cons r x) := by
  set U := straight j φ '' region lo hi
  have hUo : IsOpen U := (straight_props hφ hpos).2.1
  have hUsa := sa_straight_image (j := j) hφsa lo hi
  have hfat := fat_finite (sa_frontier hUsa hUo) (volume_frontier hUsa hUo)
  refine ⟨ε₀, hε₀, _, hfat, fun r₀ hr₀ hr₀E => ?_⟩
  have hfr : volume {y' : Fin M → ℝ | Fin.cons r₀ y' ∈ frontier U} = 0 := by
    by_contra h
    exact hr₀E h
  obtain ⟨C, c, hC0, hc, hb⟩ := hbd (r₀ / 2) (by linarith [hr₀.1])
  have hcont := piece_continuousAt hφ hpos hF hφ' (r₁ := r₀ / 2) (r₂ := ε₀) hC0 hc
    (fun y hy hφy => hb y hy hφy.1) ⟨by linarith [hr₀.1], hr₀.2⟩ hfr
  refine hcont.congr ?_
  filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
  exact (fibre_piece_eq hφ hpos hSi hSd isOpen_Ioo hSφ hr K).symm

end

end SemialgMoments.Growth1Gen

end
