module

public import SemialgMoments.Families.RayTop1

/-!
# Transport on rays, II: Hardt triviality of the fibres over a ray

**`ray_hardt`**: there are `b > 0` and a map `T r₀ t : ℂ^N → ℂ^N`, semialgebraic without
parameters jointly in `(r₀, t, y)`, such that for `r₀, t ∈ (0, b)` the map `T r₀ t` sends
`F_{1/r₀}` into `F_{1/t}` and `D` into `D`, is jointly continuous in `(t, y)`, and `T r₀ r₀ = id` on
`F_{1/r₀}`. It is `hardt_alg_nc` applied to `{(t, y) : y ∈ Y, t U(y) = 1, t > 0} ⊆ ℝ × ℝ^{2N}`
with the faces `{z_i = 0}`, `{z_i = 1}` as preserved sets.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin CubeDatum

variable {N : ℕ}

/-- Decoding `ℝ^{1+2N} → ℂ^N` (the first coordinate is the parameter). -/
def decR (u : Fin (N + N + 1) → ℝ) : Fin N → ℂ :=
  fun l => ⟨u (Fin.castAdd N l).succ, u (Fin.natAdd N l).succ⟩

/-- Encoding `ℝ × ℂ^N → ℝ^{1+2N}`. -/
def encR (t : ℝ) (y : Fin N → ℂ) : Fin (N + N + 1) → ℝ :=
  Fin.cons t (Fin.append (fun l => (y l).re) (fun l => (y l).im))

theorem decR_encR (t : ℝ) (y : Fin N → ℂ) : decR (encR t y) = y := by
  funext l; apply Complex.ext
  · simp [decR, encR]
  · simp only [decR, encR, Fin.cons_succ, Fin.append_right]

theorem encR_zero (t : ℝ) (y : Fin N → ℂ) : encR t y 0 = t := by simp [encR]

theorem sa_decR : SA kp (decR (N := N)) := by unfold decR; sadef

theorem sa_encR : SA kp fun p : ℝ × (Fin N → ℂ) => encR p.1 p.2 := by
  refine SA.pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [encR, Fin.cons_zero]; sadef
  · simp only [encR, Fin.cons_succ]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]; sadef
    · simp only [Fin.append_right]; sadef

theorem continuous_decR : Continuous (decR (N := N)) := by
  refine continuous_pi fun l => ?_
  have : (fun u : Fin (N + N + 1) → ℝ => decR u l) = fun u =>
      (u (Fin.castAdd N l).succ : ℂ) + (u (Fin.natAdd N l).succ : ℂ) * Complex.I := by
    funext u; apply Complex.ext <;> simp [decR]
  rw [this]; fun_prop

theorem continuous_encR : Continuous fun p : ℝ × (Fin N → ℂ) => encR p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [encR, Fin.cons_zero]; exact continuous_fst
  · simp only [encR, Fin.cons_succ]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [Fin.append_left]
      exact Complex.continuous_re.comp ((continuous_apply l).comp continuous_snd)
    · simp only [Fin.append_right]
      exact Complex.continuous_im.comp ((continuous_apply l).comp continuous_snd)

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- The total space of the fibres over the ray `t ↦ 1/t`. -/
def SR : Set (Fin (𝔇.N + 𝔇.N + 1) → ℝ) :=
  {u | 0 < u 0 ∧ decR u ∈ 𝔇.Y ∧ (u 0 : ℂ) * MvPolynomial.eval (decR u) 𝔇.U = 1}

/-- The faces `{z_i = 0}` and `{z_i = 1}`. -/
def TR (p : Fin (𝔇.q + 1) × Bool) : Set (Fin (𝔇.N + 𝔇.N + 1) → ℝ) :=
  {u | 𝔇.z (decR u) p.1 = if p.2 then 1 else 0}

theorem sa_SR : SA kp fun u => u ∈ SR 𝔇 := by
  have hd := sa_decR (N := 𝔇.N) (kp := kp)
  have hU : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.U :=
    𝔇.sa_U hd
  have hh : SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.h :=
    𝔇.sa_h hd
  have he : ∀ i, SA kp fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) (𝔇.eqs i) :=
    fun i => 𝔇.sa_eqs i hd
  simp only [SR, CubeDatum.Y, Set.mem_ofPred_eq]
  sadef

theorem sa_TR (p : Fin (𝔇.q + 1) × Bool) : SA kp fun u => u ∈ TR 𝔇 p := by
  have hd := sa_decR (N := 𝔇.N) (kp := kp)
  rcases p with ⟨i, _ | _⟩ <;> simp only [TR, CubeDatum.z, Set.mem_ofPred_eq] <;> sadef

theorem encR_mem_SR {r₀ : ℝ} (hr₀ : 0 < r₀) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.F ((r₀ : ℂ)⁻¹)) :
    encR r₀ y ∈ SR 𝔇 := by
  refine ⟨by rw [encR_zero]; exact hr₀, by rw [decR_encR]; exact hy.1, ?_⟩
  rw [encR_zero, decR_encR, hy.2]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hr₀.ne')

/-- The extension of a trivialisation by the identity off its domain. -/
def extH (b : ℝ) (H : ℝ → (Fin (𝔇.N + 𝔇.N + 1) → ℝ) → (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) (t : ℝ)
    (u : Fin (𝔇.N + 𝔇.N + 1) → ℝ) : Fin (𝔇.N + 𝔇.N + 1) → ℝ :=
  open Classical in if (t, u) ∈ dTr (SR 𝔇) 0 b then H t u else u

/-- **Hardt triviality of the fibres over the ray `s = 1/t`.** -/
theorem ray_hardt : ∃ b : ℝ, 0 < b ∧ ∃ T : ℝ → ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
    SA kp (fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => T p.1.1 p.1.2 p.2) ∧
    ∀ r₀ ∈ Ioo 0 b,
      ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => T r₀ p.1 p.2)
        (Ioo 0 b ×ˢ 𝔇.F ((r₀ : ℂ)⁻¹)) ∧
      ∀ y ∈ 𝔇.F ((r₀ : ℂ)⁻¹), T r₀ r₀ y = y ∧
        ∀ t ∈ Ioo 0 b, T r₀ t y ∈ 𝔇.F ((t : ℂ)⁻¹) ∧ (y ∈ 𝔇.D → T r₀ t y ∈ 𝔇.D) ∧
          ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (T r₀ t y) j = ε := by
  classical
  obtain ⟨b, hb, H, hT, hHsa⟩ := hardt_alg_nc (S := SR 𝔇) (T := TR 𝔇) (sa_SR 𝔇 (kp := kp)) (sa_TR 𝔇 (kp := kp))
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set R : (ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) → Prop :=
    fun p => p.1 ∈ dTr (SR 𝔇) 0 b ∧ H p.1.1 p.1.2 = p.2 with hR
  have hRsa : SA kp R := hHsa
  have hdom : SA kp fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => z ∈ dTr (SR 𝔇) 0 b := by
    have : (fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => z ∈ dTr (SR 𝔇) 0 b) =
        fun z => ∃ v, R (z, v) := by
      funext z; exact propext ⟨fun h => ⟨H z.1 z.2, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [this]; sadef
  have hext : SA kp fun z : ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) => extH 𝔇 b H z.1 z.2 := by
    rw [SA.graph_iff]
    have : (fun p : (ℝ × (Fin (𝔇.N + 𝔇.N + 1) → ℝ)) × (Fin (𝔇.N + 𝔇.N + 1) → ℝ) =>
        extH 𝔇 b H p.1.1 p.1.2 = p.2) =
        fun p => R p ∨ (¬ p.1 ∈ dTr (SR 𝔇) 0 b ∧ p.1.2 = p.2) := by
      funext p
      by_cases hp : p.1 ∈ dTr (SR 𝔇) 0 b
      · simp [extH, hp, hR]
      · simp [extH, hp, hR]
    rw [this]; sadef
  refine ⟨b, hb', fun r₀ t y => decR (extH 𝔇 b H t (encR r₀ y)), ?_, fun r₀ hr₀ => ?_⟩
  · have he := sa_encR (N := 𝔇.N) (kp := kp)
    have hd := sa_decR (N := 𝔇.N) (kp := kp)
    sadef
  have hmem : ∀ y ∈ 𝔇.F ((r₀ : ℂ)⁻¹), ∀ t ∈ Ioo 0 (b : ℝ),
      (t, encR r₀ y) ∈ dTr (SR 𝔇) 0 b := fun y hy t ht =>
    ⟨ht.1, ht.2, encR_mem_SR 𝔇 hr₀.1 hy, by show 0 < encR r₀ y 0; rw [encR_zero]; exact hr₀.1,
      by show encR r₀ y 0 < b; rw [encR_zero]; exact hr₀.2⟩
  refine ⟨?_, fun y hy => ?_⟩
  · have hc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => decR (H p.1 (encR r₀ p.2)))
        (Ioo 0 (b : ℝ) ×ˢ 𝔇.F ((r₀ : ℂ)⁻¹)) := by
      refine continuous_decR.comp_continuousOn (hT.cont.comp ?_
        fun (p : ℝ × (Fin 𝔇.N → ℂ)) (hp : p ∈ Ioo 0 (b : ℝ) ×ˢ 𝔇.F ((r₀ : ℂ)⁻¹)) =>
          hmem p.2 hp.2 p.1 hp.1)
      exact (continuous_fst.prodMk (continuous_encR.comp
        (continuous_const.prodMk continuous_snd))).continuousOn
    refine hc.congr fun p hp => ?_
    simp only [extH, ite_eq_left (hmem p.2 hp.2 p.1 hp.1)]
  have hS := encR_mem_SR 𝔇 hr₀.1 hy
  have h0 : encR r₀ y 0 = r₀ := encR_zero r₀ y
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [extH, ite_eq_left (hmem y hy r₀ hr₀)]
    have := hT.self _ hS (by rw [h0]; exact hr₀.1) (by rw [h0]; exact hr₀.2)
    rw [h0] at this
    rw [this, decR_encR]
  simp only [extH, ite_eq_left (hmem y hy t ht)]
  have hS0 : 0 < encR r₀ y 0 := by rw [h0]; exact hr₀.1
  have hSb : encR r₀ y 0 < b := by rw [h0]; exact hr₀.2
  have hmS := hT.mem _ hS hS0 hSb t ht.1 ht.2
  have hlev := hT.lev _ hS hS0 hSb t ht.1 ht.2
  have hF : decR (H t (encR r₀ y)) ∈ 𝔇.F ((t : ℂ)⁻¹) := by
    refine ⟨hmS.2.1, ?_⟩
    have h3 := hmS.2.2
    rw [hlev] at h3
    simp only [Set.mem_ofPred_eq]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h3)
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
