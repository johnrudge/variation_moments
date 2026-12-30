module

public import SemialgMoments.Families.FaceRetr2

/-!
# Face-preserving retractions onto the fibres, III: the smoothing clause is unconditional

**`faceRetrHyp 𝔇`**: off the finite exceptional set of face-wise local triviality, every compact
`K ⊆ F_s` has a neighbourhood with a smooth face-preserving retraction onto `F_s`:
`π(y) = χ(y) · φ_{2s - U(p y)}(p y)`, with `p` the `z`-preserving retraction onto `Y`
(`exists_retrY`), `φ` the face-wise isotopy (`locTrivHypF`), which moves `U` by `a - s`, and `χ` a
cutoff equal to `1` near `K`.

Hence the smoothing clause of `ChainCompHyp` holds (`smoothing_of_faceRetrHyp`), and
**`chainCompHyp_of_pairTri`**: `ChainCompHyp` follows from its pairing and triangulation clauses.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum LerayCalc SemialgMoments.Families
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum)

/-- **Face-preserving retractions onto the fibres exist.** -/
theorem faceRetrHyp : FaceRetrHyp 𝔇 := by
  obtain ⟨E, hE, hLT⟩ := locTrivHypF 𝔇
  refine ⟨E, hE, fun s hs K hK hKF => ?_⟩
  have hKY : K ⊆ 𝔇.Y := fun y hy => (hKF hy).1
  obtain ⟨V, hVo, hKV, p, hpd, hpY, hpz, hpid⟩ := exists_retrY 𝔇 hK hKY
  have hpc : ContinuousOn p V := fun y hy => (hpd y hy).continuousAt.continuousWithinAt
  obtain ⟨ρ, hρ, hρV⟩ := hK.exists_cthickening_subset_open hVo hKV
  have hK2 : IsCompact (cthickening ρ K) := hK.cthickening
  set K' := p '' cthickening ρ K with hK'
  have hK'c : IsCompact K' := hK2.image_of_continuousOn (hpc.mono hρV)
  have hK'Y : K' ⊆ 𝔇.Y := by rintro _ ⟨y, hy, rfl⟩; exact hpY y (hρV hy)
  obtain ⟨r, hr, hφK⟩ := hLT s hs
  obtain ⟨φ, hφd, hφ0, hφ⟩ := hφK K' hK'c hK'Y
  set Uf : (Fin 𝔇.N → ℂ) → ℂ := fun y => MvPolynomial.eval y 𝔇.U with hUf
  have hUfd : ContDiff ℝ (⊤ : ℕ∞) Uf := (contDiff_evalP 𝔇.U).restrict_scalars ℝ
  set π₀ : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun y => φ (2 * s - Uf (p y)) (p y) with hπ₀
  set W := thickening ρ K ∩ (V ∩ (fun y => Uf (p y)) ⁻¹' ball s r) with hW
  have hWo : IsOpen W := isOpen_thickening.inter
    ((hUfd.continuous.comp_continuousOn hpc).isOpen_inter_preimage hVo isOpen_ball)
  have hKW : K ⊆ W := fun y hy => ⟨self_subset_thickening hρ _ hy, hKV hy, by
    show Uf (p y) ∈ ball s r
    rw [hpid y (hKV hy) (hKY hy)]
    have : Uf y = s := (hKF hy).2
    rw [this]; exact mem_ball_self hr⟩
  -- the key properties on `W`
  have hWp : ∀ y ∈ W, p y ∈ K' := fun y hy =>
    ⟨y, thickening_subset_cthickening _ _ hy.1, rfl⟩
  have hWa : ∀ y ∈ W, 2 * s - Uf (p y) ∈ ball s r := fun y hy => by
    have h := hy.2.2
    simp only [mem_preimage, mem_ball] at h ⊢
    rw [dist_eq_norm] at h ⊢
    rw [show 2 * s - Uf (p y) - s = -(Uf (p y) - s) by ring, norm_neg]; exact h
  have hWmem : ∀ y ∈ W, π₀ y ∈ 𝔇.F s := fun y hy => by
    obtain ⟨hY, -, hfib⟩ := hφ _ (hWa y hy) _ (hWp y hy)
    refine ⟨hY, ?_⟩
    have := (hfib (Uf (p y)) hy.2.2).2 rfl
    simp only [Set.mem_ofPred_eq]
    show MvPolynomial.eval (φ (2 * s - Uf (p y)) (p y)) 𝔇.U = s
    rw [this]; ring
  have hWd : ∀ y ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) π₀ y := fun y hy => by
    have hp := hpd y hy.2.1
    have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (2 * s - Uf (p y), p y)) y :=
      (contDiffAt_const.sub (hUfd.contDiffAt.comp y hp)).prodMk hp
    exact hφd.contDiffAt.comp y hin
  -- the cutoff
  obtain ⟨ρ₂, hρ₂, hρ₂W⟩ := hK.exists_cthickening_subset_open hWo hKW
  obtain ⟨χ, hχ, -, hχs, -, hχ1⟩ := exists_cutoff_compact hK.cthickening hWo hρ₂W
  set π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun y => χ y • π₀ y with hπ
  have hπd : ContDiff ℝ (⊤ : ℕ∞) π :=
    contDiff_smul_of_tsupport hWo hχ hχs fun y hy => (hWd y hy).contDiffWithinAt
  have hV'W : thickening ρ₂ K ⊆ W := (thickening_subset_cthickening _ _).trans hρ₂W
  have hππ₀ : ∀ y ∈ thickening ρ₂ K, π y = π₀ y := fun y hy => by
    simp only [hπ, hχ1 y (thickening_subset_cthickening _ _ hy), one_smul]
  refine ⟨thickening ρ₂ K, self_subset_thickening hρ₂ _, ⟨{
    π := π
    smooth := hπd
    isOpen := isOpen_thickening
    mem := fun y hy => by rw [hππ₀ y hy]; exact hWmem y (hV'W hy)
    id := fun y hy hyF => by
      rw [hππ₀ y hy]
      have hyW := hV'W hy
      have h1 : p y = y := hpid y hyW.2.1 hyF.1
      have h2 : Uf y = s := hyF.2
      simp only [hπ₀, h1, h2, show 2 * s - s = s by ring, hφ0, id]
    face := fun y hy j ε hε hj => by
      rw [hππ₀ y hy]
      have hyW := hV'W hy
      have hz : 𝔇.z (p y) j = ε := by
        rw [z_eq_zv, hpz y hyW.2.1]; exact hj
      exact (hφ _ (hWa y hyW) _ (hWp y hyW)).2.1 j ε hε hz }⟩⟩

/-- The pairing and triangulation clauses of `ChainCompHyp`. -/
def PairTriHyp : Prop :=
  ∃ E : Set ℂ, E.Finite ∧
    (∀ s ∉ E, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' → perVc 𝔇 Z = fibPerC 𝔇 Z') ∧
    (∀ r : ℚ, 0 < r → (((r : ℝ) : ℂ))⁻¹ ∉ E → ∀ Z' : Chain 𝔇.q 𝔇.N,
      SuppIn Z' (𝔇.F (((r : ℝ) : ℂ))⁻¹) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) →
      ∃ Z : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F (((r : ℝ) : ℂ))⁻¹)
          (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) ∧ (∀ c ∈ Z.support, SA ∅ c) ∧
        BdryInFaces 𝔇 𝔇.q Z ∧ HomC (𝔇.F (((r : ℝ) : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) Z Z')

/-- **`ChainCompHyp` from pairing and triangulation**: the smoothing clause is proved. -/
theorem chainCompHyp_of_pairTri (h : PairTriHyp 𝔇) : ChainCompHyp 𝔇 := by
  obtain ⟨E, hE, hP, hT⟩ := h
  exact chainCompHyp_of_faceRetr E hE hP (faceRetrHyp 𝔇) hT

/-- **`VarInclusion` from lifting, tubes, the cited OS theorem, pairing and triangulation.** -/
theorem varInclusion_all_of_pairTri (hL : ∀ n, LiftHyp n) (hTube : ∀ 𝔇, TubeHypAt 𝔇)
    (hOS : ∀ q N, OSCubeHyp q N) (hPT : ∀ 𝔇, PairTriHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_of_comp hL hTube hOS fun 𝔇 => chainCompHyp_of_pairTri 𝔇 (hPT 𝔇)

end SemialgMoments.ArithVar.VarN.RayTop
