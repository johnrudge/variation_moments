module

public import SemialgMoments.Families.RayTop2

/-!
# Transport on the ray `s = t`, I: Hardt triviality

**`ray_hardt0`**: the analogue of `RayTop.ray_hardt` for the ray `s = t`, `t → 0+` (instead of
`s = 1/t`): `hardt_alg_nc` applied to `{(t, y) : y ∈ Y, U(y) = t, t > 0}` with the faces
`{z_i = 0}`, `{z_i = 1}` as preserved sets.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin CubeDatum

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- The total space of the fibres over the ray `t ↦ t`. -/
def SR0 : Set (Fin (𝔇.N + 𝔇.N + 1) → ℝ) :=
  {u | 0 < u 0 ∧ decR u ∈ 𝔇.Y ∧ MvPolynomial.eval (decR u) 𝔇.U = (u 0 : ℂ)}

theorem sa_SR0 : SA kp fun u => u ∈ SR0 𝔇 := by
  have hd := sa_decR (N := 𝔇.N) (kp := kp)
  have hU : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.U :=
    𝔇.sa_U hd
  have hh : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.h :=
    𝔇.sa_h hd
  have he : ∀ i, SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) (𝔇.eqs i) :=
    fun i => 𝔇.sa_eqs i hd
  simp only [SR0, CubeDatum.Y, Set.mem_ofPred_eq]
  sadef

theorem encR_mem_SR0 {r₀ : ℝ} (hr₀ : 0 < r₀) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.F (r₀ : ℂ)) :
    encR r₀ y ∈ SR0 𝔇 := by
  refine ⟨by rw [encR_zero]; exact hr₀, by rw [decR_encR]; exact hy.1, ?_⟩
  rw [encR_zero, decR_encR, hy.2]

/-- The extension of a trivialisation by the identity off its domain. -/
def extH0 (b : ℝ) (H : ℝ → (Fin (𝔇.N + 𝔇.N + 1) → ℝ) → (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) (t : ℝ)
    (u : Fin (𝔇.N + 𝔇.N + 1) → ℝ) : Fin (𝔇.N + 𝔇.N + 1) → ℝ :=
  open Classical in if (t, u) ∈ dTr (SR0 𝔇) 0 b then H t u else u

/-- **Hardt triviality of the fibres over the ray `s = t`.** -/
theorem ray_hardt0 : ∃ b : ℝ, 0 < b ∧ ∃ T : ℝ → ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
    SA kp (fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => T p.1.1 p.1.2 p.2) ∧
    ∀ r₀ ∈ Ioo 0 b,
      ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => T r₀ p.1 p.2)
        (Ioo 0 b ×ˢ 𝔇.F (r₀ : ℂ)) ∧
      ∀ y ∈ 𝔇.F (r₀ : ℂ), T r₀ r₀ y = y ∧
        ∀ t ∈ Ioo 0 b, T r₀ t y ∈ 𝔇.F (t : ℂ) ∧ (y ∈ 𝔇.D → T r₀ t y ∈ 𝔇.D) ∧
          ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (T r₀ t y) j = ε := by
  classical
  obtain ⟨b, hb, H, hT, hHsa⟩ := hardt_alg_nc (S := SR0 𝔇) (T := TR 𝔇) (sa_SR0 𝔇 (kp := kp)) (sa_TR 𝔇 (kp := kp))
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set R : (ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) → Prop :=
    fun p => p.1 ∈ dTr (SR0 𝔇) 0 b ∧ H p.1.1 p.1.2 = p.2 with hR
  have hRsa : SA kp R := hHsa
  have hdom : SA kp fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => z ∈ dTr (SR0 𝔇) 0 b := by
    have : (fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => z ∈ dTr (SR0 𝔇) 0 b) =
        fun z => ∃ v, R (z, v) := by
      funext z; exact propext ⟨fun h => ⟨H z.1 z.2, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [this]; sadef
  have hext : SA kp fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => extH0 𝔇 b H z.1 z.2 := by
    rw [SA.graph_iff]
    have : (fun p : (ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) =>
        extH0 𝔇 b H p.1.1 p.1.2 = p.2) =
        fun p => R p ∨ (¬ p.1 ∈ dTr (SR0 𝔇) 0 b ∧ p.1.2 = p.2) := by
      funext p
      by_cases hp : p.1 ∈ dTr (SR0 𝔇) 0 b
      · simp [extH0, hp, hR]
      · simp [extH0, hp, hR]
    rw [this]; sadef
  refine ⟨b, hb', fun r₀ t y => decR (extH0 𝔇 b H t (encR r₀ y)), ?_, fun r₀ hr₀ => ?_⟩
  · have he := sa_encR (N := 𝔇.N) (kp := kp)
    have hd := sa_decR (N := 𝔇.N) (kp := kp)
    sadef
  have hmem : ∀ y ∈ 𝔇.F (r₀ : ℂ), ∀ t ∈ Ioo 0 (b : ℝ),
      (t, encR r₀ y) ∈ dTr (SR0 𝔇) 0 b := fun y hy t ht =>
    ⟨ht.1, ht.2, encR_mem_SR0 𝔇 hr₀.1 hy, by show 0 < encR r₀ y 0; rw [encR_zero]; exact hr₀.1,
      by show encR r₀ y 0 < b; rw [encR_zero]; exact hr₀.2⟩
  refine ⟨?_, fun y hy => ?_⟩
  · have hc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => decR (H p.1 (encR r₀ p.2)))
        (Ioo 0 (b : ℝ) ×ˢ 𝔇.F (r₀ : ℂ)) := by
      refine continuous_decR.comp_continuousOn (hT.cont.comp ?_
        fun (p : ℝ × (Fin 𝔇.N → ℂ)) (hp : p ∈ Ioo 0 (b : ℝ) ×ˢ 𝔇.F (r₀ : ℂ)) =>
          hmem p.2 hp.2 p.1 hp.1)
      exact (continuous_fst.prodMk (continuous_encR.comp
        (continuous_const.prodMk continuous_snd))).continuousOn
    refine hc.congr fun p hp => ?_
    simp only [extH0, ite_eq_left (hmem p.2 hp.2 p.1 hp.1)]
  have hS := encR_mem_SR0 𝔇 hr₀.1 hy
  have h0 : encR r₀ y 0 = r₀ := encR_zero r₀ y
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [extH0, ite_eq_left (hmem y hy r₀ hr₀)]
    have := hT.self _ hS (by rw [h0]; exact hr₀.1) (by rw [h0]; exact hr₀.2)
    rw [h0] at this
    rw [this, decR_encR]
  simp only [extH0, ite_eq_left (hmem y hy t ht)]
  have hS0 : 0 < encR r₀ y 0 := by rw [h0]; exact hr₀.1
  have hSb : encR r₀ y 0 < b := by rw [h0]; exact hr₀.2
  have hmS := hT.mem _ hS hS0 hSb t ht.1 ht.2
  have hlev := hT.lev _ hS hS0 hSb t ht.1 ht.2
  have hF : decR (H t (encR r₀ y)) ∈ 𝔇.F (t : ℂ) := by
    refine ⟨hmS.2.1, ?_⟩
    have h3 := hmS.2.2
    rw [hlev] at h3
    exact h3
  have key : ∀ i, ∀ bb : Bool, 𝔇.z y i = (if bb then 1 else 0) →
      𝔇.z (decR (H t (encR r₀ y))) i = (if bb then 1 else 0) := fun i bb hbb => by
    have := (hT.pres _ hS hS0 hSb t ht.1 ht.2 (i, bb)).2
    simp only [TR, Set.mem_ofPred_eq, decR_encR] at this
    exact this hbb
  refine ⟨hF, fun hD => ?_, fun j ε hε hj => ?_⟩
  · obtain ⟨-, i, hi⟩ := hD
    refine ⟨hF.1, i, ?_⟩
    rcases hi with hi | hi
    · exact Or.inl (by simpa using key i false (by simpa using hi))
    · exact Or.inr (by simpa using key i true (by simpa using hi))
  · rcases hε with rfl | rfl
    · simpa using key j false (by simpa using hj)
    · simpa using key j true (by simpa using hj)

end SemialgMoments.ArithVar.VarN.RayTop
