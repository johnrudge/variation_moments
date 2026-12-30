module

public import SemialgMoments.New.OneVarGrowthSeg

/-!
# Moderate growth of arc integrals, II: a holomorphic comparison function on a sector

`Comp p s₀ e κ J`: near `s₀`, on the sector of the directions making an angle at least
`arccos κ` with the direction `e`, there is a holomorphic function `Hf` which is `O(1/|s - s₀|)`
and which differs from `J`, near every point off a null set, by an element of `AlgZ p 2πi`
(`2πi` times an integer combination of branches of the algebraic function `p`).

* `ArcData.comp`: **the Cauchy transform `cau φ ρ a b` of an analytic arc has such a comparison
  function at every point `s₀` and for every sector.**

Construction.  Away from the preimages of `s₀` nothing is to be done.  At a preimage `x` the two
half-arcs starting at `x` are rotated in the parameter plane: `[x, x + δ]` is replaced by the
segment from `x` in a direction `ω` such that `φ` maps it into a thin cone around the excluded
direction `e` (`DiscData.core`; `φ - s₀ = (· - x)^k G`), followed by two chords returning to
`x + δ`.  On the sector the rotated ray contributes `O(1/|s - s₀|)` and the chords are holomorphic
at `s₀`.  The difference with the original integral is the Cauchy transform of a closed polygon,
which is in `AlgZ` off a null set by `DiscData.polygon_algZ` (continuation from infinity).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- A comparison function for `J` at `s₀` on the sector away from the direction `e`. -/
def Comp (p : ℂ[X][X]) (s₀ e : ℂ) (κ : ℝ) (J : ℂ → ℂ) : Prop :=
  ∃ (ε : ℝ) (Hf : ℂ → ℂ) (C : ℝ) (N : Set ℂ), 0 < ε ∧ volume N = 0 ∧
    (∀ s, 0 < ‖s - s₀‖ → ‖s - s₀‖ < ε → ((s - s₀) * (starRingEnd ℂ) e).re ≤ κ * ‖s - s₀‖ →
      AnalyticAt ℂ Hf s ∧ ‖Hf s‖ ≤ C / ‖s - s₀‖) ∧
    ∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hf =ᶠ[𝓝 s] fun z => J z + g z

variable {p : ℂ[X][X]} {s₀ e : ℂ} {κ : ℝ}

theorem Comp.add {J₁ J₂ : ℂ → ℂ} (h₁ : Comp p s₀ e κ J₁) (h₂ : Comp p s₀ e κ J₂) :
    Comp p s₀ e κ fun z => J₁ z + J₂ z := by
  obtain ⟨ε₁, H₁, C₁, N₁, hε₁, hN₁, hb₁, hr₁⟩ := h₁
  obtain ⟨ε₂, H₂, C₂, N₂, hε₂, hN₂, hb₂, hr₂⟩ := h₂
  refine ⟨min ε₁ ε₂, fun s => H₁ s + H₂ s, C₁ + C₂, N₁ ∪ N₂, lt_min hε₁ hε₂,
    measure_union_null hN₁ hN₂, fun s h0 h1 h2 => ?_, fun s hs => ?_⟩
  · obtain ⟨a1, b1⟩ := hb₁ s h0 (h1.trans_le (min_le_left _ _)) h2
    obtain ⟨a2, b2⟩ := hb₂ s h0 (h1.trans_le (min_le_right _ _)) h2
    exact ⟨a1.add a2, (norm_add_le _ _).trans (by rw [add_div]; exact add_le_add b1 b2)⟩
  · obtain ⟨g₁, hg₁, e₁⟩ := hr₁ s fun h => hs (Or.inl h)
    obtain ⟨g₂, hg₂, e₂⟩ := hr₂ s fun h => hs (Or.inr h)
    refine ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, ?_⟩
    filter_upwards [e₁, e₂] with z a b
    simp only [a, b]
    ring

theorem Comp.neg {J : ℂ → ℂ} (h : Comp p s₀ e κ J) : Comp p s₀ e κ fun z => -J z := by
  obtain ⟨ε, H, C, N, hε, hN, hb, hr⟩ := h
  refine ⟨ε, fun s => -H s, C, N, hε, hN, fun s h0 h1 h2 => ?_, fun s hs => ?_⟩
  · obtain ⟨a1, b1⟩ := hb s h0 h1 h2
    exact ⟨a1.neg, by rwa [norm_neg]⟩
  · obtain ⟨g, hg, e₁⟩ := hr s hs
    refine ⟨fun z => -g z, hg.neg, ?_⟩
    filter_upwards [e₁] with z a
    simp only [a]
    ring

theorem Comp.congr {J J' : ℂ → ℂ} (h : Comp p s₀ e κ J) {N' : Set ℂ} (hN' : volume N' = 0)
    (he : ∀ s, s ∉ N' → J =ᶠ[𝓝 s] J') : Comp p s₀ e κ J' := by
  obtain ⟨ε, H, C, N, hε, hN, hb, hr⟩ := h
  refine ⟨ε, H, C, N ∪ N', hε, measure_union_null hN hN', hb, fun s hs => ?_⟩
  obtain ⟨g, hg, e₁⟩ := hr s fun h => hs (Or.inl h)
  refine ⟨g, hg, ?_⟩
  filter_upwards [e₁, he s fun h => hs (Or.inr h)] with z a b
  rw [a, b]

/-- A function holomorphic at `s₀` is bounded and holomorphic on a small disc. -/
theorem exists_ball_bound {J : ℂ → ℂ} {s₀ : ℂ} (hJ : AnalyticAt ℂ J s₀) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ s, ‖s - s₀‖ < ε → AnalyticAt ℂ J s ∧ ‖J s‖ ≤ C := by
  have h1 := hJ.eventually_analyticAt
  have h2 : ∀ᶠ s in 𝓝 s₀, ‖J s‖ ≤ ‖J s₀‖ + 1 :=
    (hJ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ‖J s₀‖ + 1, by positivity, fun s hs => ?_⟩
  exact hb s (mem_ball.2 (by rw [dist_eq_norm]; exact hs.trans_le (min_le_left _ _)))

theorem Comp.of_analyticAt {J : ℂ → ℂ} (hJ : AnalyticAt ℂ J s₀) : Comp p s₀ e κ J := by
  obtain ⟨ε, hε, hε1, C, hC, hb⟩ := exists_ball_bound hJ
  refine ⟨ε, J, C, ∅, hε, measure_empty, fun s h0 h1 _ => ⟨(hb s h1).1, (hb s h1).2.trans ?_⟩,
    fun s _ => ⟨fun _ => 0, AlgZ.zero, Eventually.of_forall fun z => by simp⟩⟩
  rw [le_div_iff₀ h0]
  nlinarith

/-- A point outside a cone stays away from the axis of the cone. -/
theorem cone_bound {e w : ℂ} (he : ‖e‖ = 1) {κ l : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hl : 0 ≤ l)
    (hw : (w * (starRingEnd ℂ) e).re ≤ κ * ‖w‖) :
    (1 - κ) * ‖w‖ ≤ ‖w - l * e‖ ∧ (1 - κ) * l ≤ ‖w - l * e‖ := by
  have hsq : ‖w - l * e‖ ^ 2 = ‖w‖ ^ 2 + l ^ 2 - 2 * (l * (w * (starRingEnd ℂ) e).re) := by
    have h1 : Complex.normSq ((l : ℂ) * e) = l ^ 2 := by
      rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, he]; ring
    have h2 : (w * (starRingEnd ℂ) ((l : ℂ) * e)).re = l * (w * (starRingEnd ℂ) e).re := by
      rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]
    rw [Complex.sq_norm, Complex.normSq_sub, h1, h2, Complex.sq_norm]
  set R := (w * (starRingEnd ℂ) e).re
  set n := ‖w‖
  have hn : 0 ≤ n := norm_nonneg _
  have t1 : 0 ≤ l * (κ * n - R) := mul_nonneg hl (sub_nonneg.2 hw)
  have t2 : 0 ≤ κ * (1 - κ) := mul_nonneg hκ0 (sub_nonneg.2 hκ.le)
  have hX : 0 ≤ ‖w - l * e‖ := norm_nonneg _
  constructor
  · by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hX two_ne_zero
    have e1 : ‖w - l * e‖ ^ 2 - ((1 - κ) * n) ^ 2 =
        (l - κ * n) ^ 2 + 2 * (l * (κ * n - R)) + 2 * (κ * (1 - κ) * n ^ 2) := by
      rw [hsq]; ring
    nlinarith [sq_nonneg (l - κ * n), mul_nonneg t2 (sq_nonneg n)]
  · by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hX two_ne_zero
    have e1 : ‖w - l * e‖ ^ 2 - ((1 - κ) * l) ^ 2 =
        (n - κ * l) ^ 2 + 2 * (l * (κ * n - R)) + 2 * (κ * (1 - κ) * l ^ 2) := by
      rw [hsq]; ring
    nlinarith [sq_nonneg (n - κ * l), mul_nonneg t2 (sq_nonneg l)]

/-- The segment between two unit vectors which are not opposite avoids the origin. -/
theorem seg_ne_zero {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : u + (x : ℂ) * (v - u) ≠ 0 := by
  intro h
  have h1 : ((1 - x : ℝ) : ℂ) * u = -((x : ℂ) * v) := by push_cast; linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, norm_mul, hu, hv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg hx.1]
    at h2
  have hx2 : x = 1 / 2 := by linarith
  subst hx2
  apply huv
  push_cast at h1
  linear_combination 2 * h1

/-- **The rotated half-arc.**  For a half-arc `[P, P + δ u]` starting at the centre of the disc
there is a comparison function on every sector at `φ P`. -/
theorem DiscData.core {φ ρ : ℂ → ℂ} {P : ℂ} {r : ℝ} (D : DiscData φ ρ p P r)
    (hreg : (Regular p)ᶜ.Finite) (he : ‖e‖ = 1) (hκ0 : 0 ≤ κ) (hκ : κ < 1) :
    ∃ δ₁ > 0, δ₁ ≤ r ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∀ u : ℂ, ‖u‖ = 1 →
      Comp p (φ P) e κ (segC φ ρ P (P + δ * u)) := by
  have hr := D.pos
  have hP : P ∈ ball P r := mem_ball_self D.pos
  -- the local form of `φ`
  have hfa : AnalyticAt ℂ (fun x => φ x - φ P) P := (D.anφ P hP).sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 P, φ z - φ P = 0 := by
    intro h
    have h1 : ∀ᶠ z in 𝓝[≠] P, φ z - φ P = 0 := h.filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ z in 𝓝[≠] P, z ∈ ball P r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hP)
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((h1.and h2).and eventually_mem_nhdsWithin).exists
    exact D.ne z hz2 hz3 (sub_eq_zero.1 hz1)
  obtain ⟨k, G, hG, hG0, hev⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hk : k ≠ 0 := by
    rintro rfl
    have := hev.self_of_nhds
    simp only [sub_self, pow_zero, one_smul] at this
    exact hG0 this.symm
  set c := G P with hc
  set μ := 1 - κ with hμdef
  have hμ : 0 < μ := sub_pos.2 hκ
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hG0
  have hGc : ∀ᶠ z in 𝓝 P, ‖G z - c‖ ≤ μ / 2 * ‖c‖ := by
    have := hG.continuousAt.eventually (closedBall_mem_nhds c (show 0 < μ / 2 * ‖c‖ by positivity))
    exact this.mono fun z hz => by rwa [dist_eq_norm] at hz
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hGc)
  -- the direction of the rotated ray
  set q : ℂ := ‖c‖ * e / c with hq
  have hqn : ‖q‖ = 1 := by
    rw [hq, norm_div, norm_mul, Complex.norm_real, norm_norm, he, mul_one, div_self hcn.ne']
  set ω : ℂ := q ^ ((k : ℂ)⁻¹) with hωdef
  have hωk : ω ^ k = q := Complex.cpow_nat_inv_pow q hk
  have hω : ‖ω‖ = 1 := by
    have : ‖ω‖ ^ k = 1 := by rw [← norm_pow, hωk, hqn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).1 this
  have hωc : ω ^ k * c = ‖c‖ * e := by
    rw [hωk, hq, div_mul_cancel₀ _ hG0]
  obtain ⟨Mρ, hMρ⟩ := (isCompact_closedBall P (r / 2)).exists_bound_of_continuousOn
    (D.anρ.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hMρ0 : 0 ≤ Mρ := (norm_nonneg _).trans (hMρ P (mem_closedBall_self (by linarith)))
  refine ⟨min δ₀ (r / 2), lt_min hδ₀ (by linarith), (min_le_right _ _).trans (by linarith),
    fun δ hδ hδ1 u hu => ?_⟩
  have hδ0 : δ < δ₀ := hδ1.trans_le (min_le_left _ _)
  have hδr : δ < r / 2 := hδ1.trans_le (min_le_right _ _)
  set ω' : ℂ := if ω = -(Complex.I * u) then -(Complex.I * u) else Complex.I * u with hω'def
  have hIu : ‖Complex.I * u‖ = 1 := by rw [norm_mul, Complex.norm_I, hu, mul_one]
  have hω' : ‖ω'‖ = 1 := by
    rw [hω'def]; split_ifs
    · rw [norm_neg, hIu]
    · exact hIu
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hIu0 : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu0
  have hωω' : ω ≠ -ω' := by
    rw [hω'def]; split_ifs with h
    · rw [neg_neg, h]
      intro h'
      have : (2 : ℂ) * (Complex.I * u) = 0 := by linear_combination -h'
      exact hIu0 (by simpa using this)
    · exact h
  have hω'u : ω' ≠ -u := by
    have hI1 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
    have hI2 : Complex.I ≠ -1 := fun h => by simpa using congrArg Complex.re h
    rw [hω'def]; split_ifs
    · intro h'
      have : (Complex.I - 1) * u = 0 := by linear_combination -h'
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hI1 (sub_eq_zero.1 h1)
      · exact hu0 h1
    · intro h'
      have : (Complex.I + 1) * u = 0 := by linear_combination h'
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hI2 (eq_neg_of_add_eq_zero_left h1)
      · exact hu0 h1
  have hpt : ∀ v : ℂ, ‖v‖ ≤ 1 → P + δ * v ∈ ball P (r / 2) := fun v hv => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ]
    nlinarith [norm_nonneg v]
  have hsub : ball P (r / 2) ⊆ ball P r := ball_subset_ball (by linarith)
  -- chords are holomorphic at `φ P`
  have hchord : ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → v ≠ -w →
      AnalyticAt ℂ (segC φ ρ (P + δ * v) (P + δ * w)) (φ P) := by
    intro v w hv hw hvw
    have hA := hsub (hpt v hv.le)
    have hB := hsub (hpt w hw.le)
    have hAD := D.arcData hA hB
    refine analyticAt_pathK zero_le_one (hAD.continuousOn_φ le_rfl le_rfl)
      (hAD.continuousOn_ρ le_rfl le_rfl) fun x hx => ?_
    have hmem := DiscData.seg_mem hA hB hx
    refine D.ne _ hmem fun h => ?_
    have h0 : (δ : ℂ) * (v + (x : ℂ) * (w - v)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hδ.ne' (by exact_mod_cast h1)
    · exact seg_ne_zero hv hw hvw hx h1
  -- the ray estimate
  have hray : ∀ s, ((s - φ P) * (starRingEnd ℂ) e).re ≤ κ * ‖s - φ P‖ → ∀ x ∈ Icc (0 : ℝ) 1,
      μ / 2 * ‖s - φ P‖ ≤ ‖s - φ (P + (x : ℂ) * (P + δ * ω - P))‖ := by
    intro s hs x hx
    set z := P + (x : ℂ) * (P + δ * ω - P) with hz
    have hzP : z - P = ((x * δ : ℝ) : ℂ) * ω := by rw [hz]; push_cast; ring
    have hxδ : 0 ≤ x * δ := mul_nonneg hx.1 hδ.le
    have hzb : z ∈ ball P δ₀ := by
      rw [mem_ball, dist_eq_norm, hzP, norm_mul, hω, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hxδ]
      nlinarith [hx.2]
    obtain ⟨e1, e2⟩ := hball z hzb
    set l : ℝ := (x * δ) ^ k * ‖c‖ with hl
    have hl0 : 0 ≤ l := by positivity
    have hform : φ z - φ P = l * e + ((x * δ : ℝ) : ℂ) ^ k * ω ^ k * (G z - c) := by
      rw [e1, smul_eq_mul, hzP, mul_pow, hl]
      push_cast
      linear_combination ((x : ℂ) * δ) ^ k * hωc
    obtain ⟨b1, b2⟩ := cone_bound (l := l) he hκ0 hκ hl0 hs
    have herr : ‖((x * δ : ℝ) : ℂ) ^ k * ω ^ k * (G z - c)‖ ≤ μ / 2 * l := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hω, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hxδ, hl]
      calc (x * δ) ^ k * ‖G z - c‖ ≤ (x * δ) ^ k * (μ / 2 * ‖c‖) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = μ / 2 * ((x * δ) ^ k * ‖c‖) := by ring
    have hdecomp : s - φ z = (s - φ P - l * e) - ((x * δ : ℝ) : ℂ) ^ k * ω ^ k * (G z - c) := by
      linear_combination -hform
    have h3 := norm_sub_norm_le (s - φ P - l * e) (((x * δ : ℝ) : ℂ) ^ k * ω ^ k * (G z - c))
    rw [← hdecomp] at h3
    nlinarith
  -- the chords
  obtain ⟨ε, hε, hε1, C₀, hC₀, hch⟩ := exists_ball_bound
    ((hchord ω ω' hω hω' hωω').add (hchord ω' u hω' hu hω'u))
  -- the closed polygon
  obtain ⟨N, hN, hNrel⟩ := D.polygon_algZ hreg (r' := r / 2) (by linarith) (by linarith)
    ![P, P + δ * ω, P + δ * ω', P + δ * u] ![P + δ * ω, P + δ * ω', P + δ * u, P]
    (fun i => by
      fin_cases i
      · exact mem_ball_self (by linarith)
      · exact hpt ω hω.le
      · exact hpt ω' hω'.le
      · exact hpt u hu.le)
    (fun i => by
      fin_cases i
      · exact hpt ω hω.le
      · exact hpt ω' hω'.le
      · exact hpt u hu.le
      · exact mem_ball_self (by linarith))
    (fun F => by simp [Fin.sum_univ_four]; ring)
  have hAD := D.arcData hP (hsub (hpt ω hω.le))
  refine ⟨ε, fun s => segC φ ρ P (P + δ * ω) s +
      (segC φ ρ (P + δ * ω) (P + δ * ω') s + segC φ ρ (P + δ * ω') (P + δ * u) s),
    2 * (δ * Mρ) / μ + C₀, N, hε, hN, fun s h0 h1 h2 => ?_, fun s hs => ?_⟩
  · have hne : ∀ x ∈ Icc (0 : ℝ) 1, segφ φ P (P + δ * ω) (x : ℂ) ≠ s := fun x hx h => by
      have := hray s h2 x hx
      change φ (P + (x : ℂ) * (P + δ * ω - P)) = s at h
      rw [h, sub_self, norm_zero] at this
      nlinarith
    have han : AnalyticAt ℂ (segC φ ρ P (P + δ * ω)) s :=
      analyticAt_pathK zero_le_one (hAD.continuousOn_φ le_rfl le_rfl)
        (hAD.continuousOn_ρ le_rfl le_rfl) hne
    obtain ⟨hca, hcb⟩ := hch s h1
    refine ⟨han.add hca, ?_⟩
    have hbound : ‖segC φ ρ P (P + δ * ω) s‖ ≤ δ * Mρ / (μ / 2 * ‖s - φ P‖) := by
      rw [segC_apply]
      have hpos : 0 < μ / 2 * ‖s - φ P‖ := by positivity
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := δ * Mρ / (μ / 2 * ‖s - φ P‖))
        (f := fun τ : ℝ => (P + δ * ω - P) * ρ (P + (τ : ℂ) * (P + δ * ω - P)) /
          (s - φ (P + (τ : ℂ) * (P + δ * ω - P)))) (fun x hx => by
          rw [uIoc_of_le zero_le_one] at hx
          have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
          have hmem : P + (x : ℂ) * (P + δ * ω - P) ∈ closedBall P (r / 2) :=
            ball_subset_closedBall ((convex_ball P (r / 2)).add_smul_sub_mem
              (mem_ball_self (by linarith)) (hpt ω hω.le) hx' |> fun h => by
                rwa [Complex.real_smul] at h)
          rw [norm_div, norm_mul]
          have hn1 : ‖P + δ * ω - P‖ = δ := by
            rw [add_sub_cancel_left, norm_mul, hω, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hδ]
          rw [hn1]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hMρ _ hmem) hδ.le) hpos (hray s h2 x hx'))
      simpa using this
    have hC₀' : C₀ ≤ C₀ / ‖s - φ P‖ := by
      rw [le_div_iff₀ h0]; nlinarith
    calc ‖segC φ ρ P (P + δ * ω) s +
          (segC φ ρ (P + δ * ω) (P + δ * ω') s + segC φ ρ (P + δ * ω') (P + δ * u) s)‖
        ≤ δ * Mρ / (μ / 2 * ‖s - φ P‖) + C₀ / ‖s - φ P‖ :=
          (norm_add_le _ _).trans (add_le_add hbound (hcb.trans hC₀'))
      _ = (2 * (δ * Mρ) / μ + C₀) / ‖s - φ P‖ := by
          field_simp
  · obtain ⟨g, hg, hz⟩ := hNrel s hs
    refine ⟨fun z => -g z, hg.neg, ?_⟩
    filter_upwards [hz] with z hz
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz
    rw [segC_symm φ ρ (P + δ * u) P] at hz
    linear_combination hz

/-! ### The arc -/

variable {φ ρ : ℂ → ℂ} {a b : ℝ}

/-- Around every point of a non-degenerate analytic arc with finitely many critical points there
is a disc carrying `DiscData`. -/
theorem ArcData.exists_discData (H : ArcData φ ρ a b p) (hab : a < b)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ r > 0, DiscData φ ρ p (x : ℂ) r := by
  have hφ := H.analytic_φ x hx
  have hρ := H.analytic_ρ x hx
  have hd : ¬ ∀ᶠ z in 𝓝 (x : ℂ), deriv φ z = 0 := by
    intro h
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hlt : max a (x - η) < min b (x + η) :=
      max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
    refine (Set.Ioo_infinite hlt).mono (fun y hy => ?_) hcrit
    have h1 := max_lt_iff.1 hy.1
    have h2 := lt_min_iff.1 hy.2
    refine ⟨⟨h1.1.le, h2.1.le⟩, hb _ ?_⟩
    rw [mem_ball, Complex.dist_of_im_eq (by simp)]
    simp only [Complex.ofReal_re]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hd' : ∀ᶠ z in 𝓝[≠] (x : ℂ), deriv φ z ≠ 0 :=
    hφ.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left hd
  have hne : ∀ᶠ z in 𝓝[≠] (x : ℂ), φ z - φ (x : ℂ) ≠ 0 := by
    refine ((hφ.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      fun h => hd ?_
    have h' : (fun z => φ z - φ (x : ℂ)) =ᶠ[𝓝 (x : ℂ)] fun _ => 0 := h
    filter_upwards [h'.deriv] with z hz
    simpa using hz
  rw [eventually_nhdsWithin_iff] at hd' hne
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (((hφ.eventually_analyticAt.and hρ.eventually_analyticAt).and hd').and hne)
  have hanφ : AnalyticOnNhd ℂ φ (ball (x : ℂ) r) := fun z hz => (hb z hz).1.1.1
  have hanρ : AnalyticOnNhd ℂ ρ (ball (x : ℂ) r) := fun z hz => (hb z hz).1.1.2
  have hdne : ∀ z ∈ ball (x : ℂ) r, z ≠ (x : ℂ) → deriv φ z ≠ 0 := fun z hz h => (hb z hz).1.2 h
  refine ⟨r, hr, hr, hanφ, hanρ, fun z hz h => sub_ne_zero.1 ((hb z hz).2 h), hdne, ?_⟩
  -- the algebraic relation on the whole disc
  set d := p.natDegree with hddef
  set Ψ : ℂ → ℂ := fun z => ∑ n ∈ Finset.range (d + 1),
    (p.coeff n).eval (φ z) * ρ z ^ n * deriv φ z ^ (d - n) with hΨ
  have hid : ∀ z, deriv φ z ≠ 0 →
      Ψ z = deriv φ z ^ d * (spec p (φ z)).eval (ρ z / deriv φ z) := by
    intro z hz
    rw [spec_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnd : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have e1 : deriv φ z ^ d = deriv φ z ^ (d - n) * deriv φ z ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnd]
    rw [e1, div_pow]
    field_simp
  have hΨa : AnalyticOnNhd ℂ Ψ (ball (x : ℂ) r) := by
    intro z hz
    refine Finset.analyticAt_fun_sum _ fun n _ => ?_
    have h1 : AnalyticAt ℂ (fun z => (p.coeff n).eval (φ z)) z :=
      AnalyticAt.comp (g := fun y => (p.coeff n).eval y) (f := φ)
        ((p.coeff n).differentiable.analyticAt _) (hanφ z hz)
    exact (h1.mul ((hanρ z hz).pow n)).mul ((hanφ z hz).deriv.pow _)
  obtain ⟨x', hx', hx'x, hx'r⟩ : ∃ x' : ℝ, x' ∈ Icc a b ∧ x' ≠ x ∧ |x' - x| < r := by
    rcases lt_or_ge x b with hxb | hxb
    · refine ⟨min b (x + r / 2), ⟨le_min hab.le (by linarith [hx.1]), min_le_left _ _⟩,
        (lt_min hxb (by linarith)).ne', ?_⟩
      rw [abs_lt]
      constructor
      · linarith [lt_min hxb (show x < x + r / 2 by linarith)]
      · linarith [min_le_right b (x + r / 2)]
    · have hxb' : x = b := le_antisymm hx.2 hxb
      refine ⟨max a (x - r / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩,
        (max_lt (by linarith) (by linarith)).ne, ?_⟩
      rw [abs_lt]
      constructor
      · linarith [le_max_right a (x - r / 2)]
      · linarith [max_lt (show a < x by linarith) (show x - r / 2 < x by linarith)]
  have hx'b : (x' : ℂ) ∈ ball (x : ℂ) r := by
    rw [mem_ball, Complex.dist_of_im_eq (by simp)]
    simpa [Real.dist_eq] using hx'r
  have hx'ne : (x' : ℂ) ≠ (x : ℂ) := fun h => hx'x (Complex.ofReal_injective h)
  have hdx' : deriv φ (x' : ℂ) ≠ 0 := hdne _ hx'b hx'ne
  have hzero : Ψ =ᶠ[𝓝 (x' : ℂ)] 0 := by
    filter_upwards [H.alg x' hx' hdx', (hanφ _ hx'b).deriv.continuousAt.eventually_ne hdx']
      with y hy hy'
    rw [hid y hy', hy, mul_zero]
    rfl
  have hall := hΨa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hx'b hzero
  intro z hz hdz
  have := hall hz
  rw [hid z hdz] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hdz)

/-- Gluing comparison functions of adjacent pieces of the arc. -/
theorem ArcData.comp_glue (H : ArcData φ ρ a b p) {c m d : ℝ} (hc : a ≤ c) (hcm : c ≤ m)
    (hmd : m ≤ d) (hd : d ≤ b) (h₁ : Comp p s₀ e κ (cau φ ρ c m))
    (h₂ : Comp p s₀ e κ (cau φ ρ m d)) : Comp p s₀ e κ (cau φ ρ c d) := by
  refine (h₁.add h₂).congr (N' := arc φ c d)
    (measure_mono_null (image_mono (Icc_subset_Icc hc hd)) H.volume_arc) fun s hs => ?_
  filter_upwards [(H.isClosed_arc hc (hcm.trans hmd |>.trans hd |> fun _ => hd)).isOpen_compl.mem_nhds
    hs] with z hz
  exact H.cau_add hc hcm hmd hd hz

theorem cau_self (φ ρ : ℂ → ℂ) (x : ℝ) : cau φ ρ x x = fun _ => 0 := by
  funext s
  simp [cau, pathK]

/-- The local statement: small pieces of the arc near a given point have comparison functions. -/
theorem ArcData.comp_local (H : ArcData φ ρ a b p) (hab : a < b) (hreg : (Regular p)ᶜ.Finite)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) (s₀ : ℂ) (he : ‖e‖ = 1)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ δ > 0, ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → x - δ < c → d < x + δ →
      Comp p s₀ e κ (cau φ ρ c d) := by
  have hana : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → (∀ y ∈ Icc c d, φ (y : ℂ) ≠ s₀) →
      Comp p s₀ e κ (cau φ ρ c d) := fun c d hc hcd hd hne =>
    Comp.of_analyticAt
      (analyticAt_pathK hcd (H.continuousOn_φ hc hd) (H.continuousOn_ρ hc hd) hne)
  by_cases hφx : φ (x : ℂ) = s₀
  · subst hφx
    obtain ⟨r, hr, D⟩ := H.exists_discData hab hcrit hx
    obtain ⟨δ₁, hδ₁, hδ₁r, hcore⟩ := D.core hreg he hκ0 hκ
    refine ⟨δ₁, hδ₁, fun c d hc hcd hd h1 h2 => ?_⟩
    have hreal : ∀ y : ℝ, |y - x| < δ₁ → y ≠ x → φ (y : ℂ) ≠ φ (x : ℂ) := fun y hy hne =>
      D.ne _ (by
        rw [mem_ball, Complex.dist_of_im_eq (by simp)]
        simp only [Complex.ofReal_re]
        rw [Real.dist_eq]; linarith) fun h => hne (Complex.ofReal_injective h)
    rcases lt_or_ge d x with hdx | hdx
    · exact hana c d hc hcd hd fun y hy =>
        hreal y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by linarith [hy.2] : y < x).ne
    rcases lt_or_ge x c with hxc | hxc
    · exact hana c d hc hcd hd fun y hy =>
        hreal y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by linarith [hy.1] : x < y).ne'
    have hR : Comp p (φ (x : ℂ)) e κ (cau φ ρ x d) := by
      rcases eq_or_lt_of_le hdx with h | h
      · rw [← h, cau_self]
        exact Comp.of_analyticAt analyticAt_const
      · have := hcore (d - x) (by linarith) (by linarith) 1 norm_one
        have e1 : cau φ ρ x d = segC φ ρ (x : ℂ) ((x : ℂ) + ((d - x : ℝ) : ℂ) * 1) := by
          funext s
          rw [cau_eq_segC]
          congr 1
          push_cast; ring
        rw [e1]
        exact this
    have hL : Comp p (φ (x : ℂ)) e κ (cau φ ρ c x) := by
      rcases eq_or_lt_of_le hxc with h | h
      · rw [h, cau_self]
        exact Comp.of_analyticAt analyticAt_const
      · have := (hcore (x - c) (by linarith) (by linarith) (-1) (by simp)).neg
        have e1 : cau φ ρ c x =
            fun s => -segC φ ρ (x : ℂ) ((x : ℂ) + ((x - c : ℝ) : ℂ) * (-1)) s := by
          funext s
          rw [cau_eq_segC, segC_symm]
          congr 2
          push_cast; ring
        rw [e1]
        exact this
    exact H.comp_glue hc hxc hdx hd hL hR
  · have hcont : ContinuousAt (fun y : ℝ => φ (y : ℂ)) x :=
      (H.analytic_φ x hx).continuousAt.comp Complex.continuous_ofReal.continuousAt
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually_ne hφx)
    refine ⟨δ, hδ, fun c d hc hcd hd h1 h2 => hana c d hc hcd hd fun y hy => hb y ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]

/-- **A comparison function for the Cauchy transform of an analytic arc**, at every point and on
every sector. -/
theorem ArcData.comp (H : ArcData φ ρ a b p) (hreg : (Regular p)ᶜ.Finite)
    (hcrit : {x : ℝ | x ∈ Icc a b ∧ deriv φ (x : ℂ) = 0}.Finite) (s₀ : ℂ) (he : ‖e‖ = 1)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) : Comp p s₀ e κ (cau φ ρ a b) := by
  rcases H.le.eq_or_lt with hab | hab
  · subst hab
    rw [cau_self]
    exact Comp.of_analyticAt analyticAt_const
  choose! δ hδ hloc using fun (x : ℝ) (hx : x ∈ Icc a b) =>
    H.comp_local hab hreg hcrit s₀ he hκ0 hκ hx
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric (ι := Icc a b)
    (c := fun i => ball (i : ℝ) (δ i)) isCompact_Icc (fun i => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ x hx)⟩)
  have short : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → d - c < lam →
      Comp p s₀ e κ (cau φ ρ c d) := by
    intro c d hc hcd hd hlt
    obtain ⟨⟨x, hx⟩, hsub⟩ := hleb c ⟨hc, hcd.trans hd⟩
    have h1 : c ∈ ball x (δ x) := hsub (mem_ball_self hlam)
    have h2 : d ∈ ball x (δ x) := hsub (mem_ball.2 (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hlt))
    rw [mem_ball, Real.dist_eq, abs_lt] at h1 h2
    exact hloc x hx c d hc hcd hd (by linarith) (by linarith)
  have key : ∀ n : ℕ, ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → d - c ≤ n * (lam / 2) →
      Comp p s₀ e κ (cau φ ρ c d) := by
    intro n
    induction n with
    | zero =>
      intro c d hc hcd hd h
      exact short c d hc hcd hd (by simp at h; linarith)
    | succ n ih =>
      intro c d hc hcd hd h
      rcases le_or_gt (d - c) (lam / 2) with h' | h'
      · exact short c d hc hcd hd (by linarith)
      · have h1 := short c (c + lam / 2) hc (by linarith) (by linarith) (by linarith)
        have h2 := ih (c + lam / 2) d (by linarith) (by linarith) hd (by
          push_cast at h; linarith)
        exact H.comp_glue hc (by linarith) (by linarith) hd h1 h2
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (lam / 2))
  refine key n a b le_rfl H.le le_rfl ?_
  rw [div_le_iff₀ (by positivity)] at hn
  exact hn

end SemialgMoments.OneVar


end
end

#print axioms SemialgMoments.OneVar.ArcData.comp
