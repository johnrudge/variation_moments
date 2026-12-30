module

public import SemialgMoments.Families.RayTop3

/-!
# Transport on rays, IV: the homotopy between the Hardt transport and the isotopy

`homC_shift`: let `G_t` carry a continuous relative cycle `Z` into `F_{1/t} ∩ K` for `t` in an
interval `J`, continuously and preserving `D`, and let `φ` be an isotopy over `K` centred at
`s₁ = 1/r₀`. Then for `r, r₀ ∈ J`, `G_r ∘ Z ∼ φ_{1/r} ∘ G_{r₀} ∘ Z` in `(F_{1/r}, D ∩ F_{1/r})`,
by the homotopy `τ ↦ φ_{1/r - 1/t_τ + s₁} ∘ G_{t_τ}`, `t_τ = r₀ + τ (r - r₀)`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

variable {𝔇 : CubeDatum}

theorem RelCycC.supp {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : RelCycC q Z S T) :
    SuppInC Z S := by
  cases q with
  | zero => exact h
  | succ q => exact h.1

theorem bdry_prism0 {N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain 0 N) :
    bdry (prism H Z) = TrivChains.push (H 0) Z - TrivChains.push (H 1) Z := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c n =>
    rw [prism_single, bdry_single', push_single, push_single, bdryCube, Fin.sum_univ_one,
      face_zero_prismCube, face_zero_prismCube]
    simp [smul_sub, Finsupp.smul_single_one]

/-- Homotopy invariance in every degree. -/
theorem homC_homotopy' {q N : ℕ} {Z : Chain q N} {S T S' T' : Set (Fin N → ℂ)}
    (hZ : RelCycC q Z S T) (hTS : T ⊆ S) {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContinuousOn (fun p : ℝ × (Fin N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ S')
    (hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ T') :
    HomC S' T' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  cases q with
  | zero =>
    refine ⟨prism H Z, 0, suppInC_prism hZ hH hHS, suppInC_zero _, ?_⟩
    rw [bdry_prism0, add_zero]
  | succ q => exact homC_homotopy hZ.1 hZ.2 hTS hH hHS hHT

theorem homC_shift {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K) (hρ : 0 < ρ)
    {G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} {S₀ : Set (Fin 𝔇.N → ℂ)} {Z : Chain 𝔇.q 𝔇.N}
    (hZ : RelCycC 𝔇.q Z S₀ (𝔇.D ∩ S₀)) {a b r₀ r : ℝ} (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b)
    (hs₁ : s₁ = ((r₀ : ℂ))⁻¹) (hpos : ∀ t ∈ Icc a b, 0 < t)
    (hGc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2) (Icc a b ×ˢ S₀))
    (hGF : ∀ t ∈ Icc a b, ∀ y ∈ S₀, G t y ∈ 𝔇.F ((t : ℂ))⁻¹ ∧ G t y ∈ K)
    (hGD : ∀ t ∈ Icc a b, ∀ y ∈ 𝔇.D ∩ S₀, G t y ∈ 𝔇.D)
    (hball : ∀ t ∈ Icc a b, ((t : ℂ))⁻¹ ∈ ball s₁ ρ ∧
      ((r : ℂ))⁻¹ - ((t : ℂ))⁻¹ + s₁ ∈ ball s₁ ρ) :
    HomC (𝔇.F ((r : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹)
      (TrivChains.push (I.φ ((r : ℂ))⁻¹) (TrivChains.push (G r₀) Z))
      (TrivChains.push (G r) Z) := by
  set tt : ℝ → ℝ := fun τ => r₀ + τ * (r - r₀) with htt
  have htt_mem : ∀ τ ∈ Icc (0 : ℝ) 1, tt τ ∈ Icc a b := fun τ hτ => by
    have h1 := hτ.1; have h2 := hτ.2
    constructor
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.1, hr.1]
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.2, hr.2]
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun τ y => I.φ (((r : ℂ))⁻¹ - ((tt τ : ℝ) : ℂ)⁻¹ + s₁) (G (tt τ) y) with hH
  have hZ1 : SuppInC Z S₀ := hZ.supp
  -- the homotopy
  have hcont : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) := by
    have hφ : Continuous fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2 := I.smooth.continuous
    have htc : Continuous tt := continuous_const.add (continuous_id.mul continuous_const)
    have hinv : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => ((tt p.1 : ℝ) : ℂ)⁻¹)
        (Icc (0 : ℝ) 1 ×ˢ S₀) := by
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp
        (htc.comp continuous_fst)).continuousOn fun p hp => ?_
      exact Complex.ofReal_ne_zero.2 (hpos _ (htt_mem _ hp.1)).ne'
    have hG : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G (tt p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) :=
      hGc.comp ((htc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨htt_mem _ hp.1, hp.2⟩
    exact hφ.comp_continuousOn ((continuousOn_const.sub hinv).add continuousOn_const |>.prodMk hG)
  have hmapF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S₀, H τ y ∈ 𝔇.F ((r : ℂ))⁻¹ := fun τ hτ y hy => by
    obtain ⟨hF, hK⟩ := hGF _ (htt_mem τ hτ) y hy
    obtain ⟨hb1, hb2⟩ := hball _ (htt_mem τ hτ)
    have := iso_mapsF I hρ hb2 hb1 hK hF
    rwa [show ((tt τ : ℝ) : ℂ)⁻¹ + (((r : ℂ))⁻¹ - ((tt τ : ℝ) : ℂ)⁻¹ + s₁ - s₁) = ((r : ℂ))⁻¹ by
      ring] at this
  have hmapD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ S₀, H τ y ∈ 𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹ :=
    fun τ hτ y hy => ⟨I.memD _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2
      (hGD _ (htt_mem τ hτ) y hy), hmapF τ hτ y hy.2⟩
  have hh : HomC (𝔇.F ((r : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹) (TrivChains.push (H 0) Z)
      (TrivChains.push (H 1) Z) := by
    exact homC_homotopy' hZ inter_subset_right hcont hmapF hmapD
  have h0 : H 0 = I.φ ((r : ℂ))⁻¹ ∘ G r₀ := by
    funext y; simp only [hH, htt, zero_mul, add_zero, Function.comp_apply]
    rw [← hs₁, sub_add_cancel]
  have h1 : H 1 = G r := by
    funext y; simp only [hH, htt, one_mul, add_sub_cancel, sub_self, zero_add, I.init, id]
  rw [h0, h1, ← push_comp] at hh
  exact hh

end SemialgMoments.ArithVar.VarN.RayTop
