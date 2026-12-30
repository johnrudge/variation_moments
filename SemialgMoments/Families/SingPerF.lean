module

public import SemialgMoments.Families.SingWell0
public import SemialgMoments.Families.FormTransport
public import SemialgMoments.Families.SmoothF
public import SemialgMoments.Families.FaceRetr3

/-!
# Integrals of forms over singular classes of the fibre pair

* `perFunF`: a form `ρ` on the fibre pair `(F_s, F_s ∩ D)` (closed, zero on the faces) is a
  period functional, so it pairs with `H_q(F_s, F_s ∩ D; ℤ)` (singular homology), in every degree;
* `perFS ρ η = ∫_η ρ`;
* `perFS_SA`: on the class of a semialgebraic face-adapted relative cycle `Y` it is `∫_Y ρ`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom FormStokes FormPair FormTransport
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {𝔇 : CubeDatum}

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **A form on the fibre pair is a period functional.** -/
def perFunF {s : ℂ} {q : ℕ} {ρ : Form q 𝔇.N} (hρ : FibForm 𝔇 s ρ) :
    PerFun 𝔇 (𝔇.F s) q ℂ where
  P := fPerHom ρ
  bdry0 e he := by
    obtain ⟨W, hW, hFW, hρs, hcl, -⟩ := hρ
    exact fPer_bdry_eq_zero_closed (Pf 𝔇) ρ hW hFW (hρs.of_le (by simp)) (levelSet_F s) hcl e he
  face0 d hd := by
    obtain ⟨W, hW, hFW, hρs, -, hz⟩ := hρ
    exact fPer_eq_zero_faces (Pf 𝔇) (zc 𝔇) hW (fun y hy => hFW hy.2) hρs.continuousOn
      (levelSet_DF s) (fun y hy => hy.1.2) hz d hd
  degen0 δ _ hdg := by
    show fPer ρ δ = 0
    unfold fPer
    refine Finset.sum_eq_zero fun c hc => ?_
    show (δ c : ℂ) * ∫ x in cube q, fDens ρ c x = 0
    obtain ⟨j, hj⟩ := hdg c hc
    have h0 : ∀ x, fDens ρ c x = 0 := fun x => by
      unfold fDens
      exact (ρ (c x)).map_coord_zero j (fderiv_single_eq_zero_of_invariant hj x)
    simp [h0]
  sd Z hZ := by
    obtain ⟨W, hW, hFW, hρs, -, -⟩ := hρ
    exact fPer_Sd fun c hc => continuousOn_fDens (hZ c hc).1 hρs.continuousOn
      fun x hx => hFW ((hZ c hc).2 x hx)
  congr c c' _ _ _ h := by
    show fPer ρ _ = fPer ρ _
    rw [fPer_single, fPer_single, integral_fDens_congr_cube h]

theorem F_sub_Y (s : ℂ) : 𝔇.F s ⊆ 𝔇.Y := fun _ hy => hy.1

open Classical in
/-- **`∫_η ρ`** for a class `η ∈ H_q(F_s, F_s ∩ D; ℤ)` (singular homology) and a form `ρ` on the
fibre pair; it is defined as `0` when `ρ` is not such a form or `s` is a critical value. -/
def perFS {s : ℂ} {q : ℕ} (ρ : Form q 𝔇.N) (η : Hs (𝔇.F s) 𝔇.D q) : ℂ :=
  if h : FibForm 𝔇 s ρ ∧ RetrSupply 𝔇 (𝔇.F s) then
    pairSG (perFunF h.1) (F_sub_Y s) h.2 η
  else 0

theorem perFS_cls {s : ℂ} {q : ℕ} {ρ : Form q 𝔇.N} (hρ : FibForm 𝔇 s ρ)
    (hR : RetrSupply 𝔇 (𝔇.F s)) {z : Ch q ↥(𝔇.F s)} (hz : z ∈ ZS (𝔇.F s) 𝔇.D q)
    {W : Chain q 𝔇.N} (hW : SmoothRelD 𝔇 q W (𝔇.F s))
    (hzW : z - ΦS (𝔇.F s) W ∈ relBnd (Tsub (𝔇.F s) 𝔇.D) q) :
    perFS ρ (clsS 𝔇.D z hz) = fPer ρ W := by
  rw [perFS, dite_eq_left ⟨hρ, hR⟩, pairSG_cls _ _ _ hz hW hzW]
  rfl

theorem smoothRelD_of_relCycle {q : ℕ} {S : Set (Fin 𝔇.N → ℂ)} {W : Chain q 𝔇.N}
    (hW : SuppIn W S) (h : RelCycle q W (𝔇.D ∩ S)) : SmoothRelD 𝔇 q W S := by
  cases q with
  | zero => exact hW
  | succ p => exact ⟨hW, bdry W, 0, by simp, h, suppIn_zeroS S, by simp⟩

variable (𝔇) in
/-- **The integral over the class of a semialgebraic face-adapted relative cycle.** -/
theorem perFS_SA : ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, RetrSupply 𝔇 (𝔇.F s) ∧
    ∀ {q : ℕ} (ρ : Form q 𝔇.N), FibForm 𝔇 s ρ → ∀ Y : Chain q 𝔇.N,
      ∀ hY : RelCycC q Y (𝔇.F s) (𝔇.D ∩ 𝔇.F s), (∀ c ∈ Y.support, SA Uℝ c) →
      BdryInFaces 𝔇 q Y →
      perFS ρ (clsS 𝔇.D (ΦS (𝔇.F s) Y) (ΦS_relD (relD_of_relCycC hY))) = fPer ρ Y := by
  obtain ⟨E₁, hE₁, hP⟩ := pairingFS 𝔇
  obtain ⟨E₂, hE₂, hR⟩ := faceRetrHyp 𝔇
  obtain ⟨E₃, hE₃, hRS⟩ := retrSupply_fibre (𝔇 := 𝔇)
  refine ⟨E₁ ∪ E₂ ∪ E₃, (hE₁.union hE₂).union hE₃, fun s hs => ?_⟩
  simp only [mem_union, not_or] at hs
  refine ⟨hRS s hs.2, fun {q} ρ hρ Y hY hsa hf => ?_⟩
  have hYs : SuppInC Y (𝔇.F s) := hY.supp
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR s hs.1.2 _ (isCompact_chainImg hYs) (chainImg_sub hYs)
  obtain ⟨W', hW', hW'r, hh⟩ := smoothing_of_retrF R hY hKV hf
  have h1 := hP s hs.1.1 ρ hρ Y W' hYs hsa hf hW' hh.toHomCS
  rw [perFS_cls hρ (hRS s hs.2) _ (smoothRelD_of_relCycle hW' hW'r) (relS_of_homC hh.toHomC), h1]

end SemialgMoments.ArithVar.VarN.RayTop.Sing
