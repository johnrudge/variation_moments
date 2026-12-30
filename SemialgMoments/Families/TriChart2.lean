module

public import SemialgMoments.Families.TriChart

/-!
# A semialgebraic chart of a compact piece of a fibre, II

**`exists_chart`**: `SC 𝔇 r M` has a `Chart`, built from the triangulation of its realification
`SCR 𝔇 r M` compatible with the faces `TR 𝔇 b`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open CubeDatum TrivChains TrivHyp

variable {N : ℕ} {S : Set (Fin (N + N + 1) → ℝ)} {V : Type} [Fintype V]

open Classical in
/-- The chart map `y ↦ f(encR 0 y)`. -/
def chartL (f : S → barycentricSimplex V) (y : Fin N → ℂ) : V → ℝ :=
  if h : encR 0 y ∈ S then (f ⟨encR 0 y, h⟩ : V → ℝ) else 0

open Classical in
/-- Its inverse `w ↦ decR (f⁻¹ w)`. -/
def chartΨ (f : S → barycentricSimplex V) (w : V → ℝ) : Fin N → ℂ :=
  if h : ∃ u : S, (f u : V → ℝ) = w then decR (h.choose : Fin (N + N + 1) → ℝ) else 0

theorem chartL_of_mem (f : S → barycentricSimplex V) {y : Fin N → ℂ} (h : encR 0 y ∈ S) :
    chartL f y = (f ⟨encR 0 y, h⟩ : V → ℝ) := dite_eq_left h

theorem chartΨ_f {f : S → barycentricSimplex V} (hf : Function.Injective f) (u : S) :
    chartΨ f (f u : V → ℝ) = decR (u : Fin (N + N + 1) → ℝ) := by
  have h : ∃ u' : S, (f u' : V → ℝ) = f u := ⟨u, rfl⟩
  rw [chartΨ, dite_eq_left h, hf (Subtype.ext h.choose_spec)]

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

theorem carrierF_aux {r : ℚ} {M : ℕ} {V : Type} [Fintype V] [PartialOrder V]
    {f : SCR 𝔇 r M → barycentricSimplex V} (hemb : Topology.IsEmbedding f)
    [CompactSpace (SCR 𝔇 r M)] {K : Set V} (i : Fin (𝔇.q + 1)) (b : Bool) {Ab : Set V}
    (hAb : f '' {x : SCR 𝔇 r M | (x : Fin _ → ℝ) ∈ TR 𝔇 (i, b)} = Cut.region K Ab)
    {y : Fin 𝔇.N → ℂ} (hy : y ∈ SC 𝔇 r M) (hz : 𝔇.z y i = if b then 1 else 0)
    {w : V → ℝ} (hw : w ∈ StdSimplex V) (hsupp : ∀ v, 0 < w v → 0 < chartL f y v) :
    ∃ y' ∈ SC 𝔇 r M, 𝔇.z y' i = (if b then 1 else 0) ∧ chartL f y' = w := by
  have hR : IsClosed (f '' {x : SCR 𝔇 r M | (x : Fin _ → ℝ) ∈ TR 𝔇 (i, b)}) :=
    (((isClosed_TR (i, b)).preimage continuous_subtype_val).isCompact.image
      hemb.continuous).isClosed
  have hpt : encR 0 y ∈ TR 𝔇 (i, b) := by
    change 𝔇.z (decR (encR 0 y)) i = if b then 1 else 0
    rw [decR_encR, hz]
  have hL : chartL f y = (f ⟨encR 0 y, encR_mem_SCR.2 hy⟩ : V → ℝ) := chartL_of_mem f _
  set w' : barycentricSimplex V := ⟨w, hw⟩
  have hsub : Cut.face w' ⊆ Cut.face (f ⟨encR 0 y, encR_mem_SCR.2 hy⟩) := fun v hv => by
    have := hsupp v hv; rwa [hL] at this
  have hmem := carrier_closed hR
    (fun w w' h hw => by rw [hAb] at hw ⊢; exact mem_region_of_face_eq h hw)
    ⟨⟨encR 0 y, encR_mem_SCR.2 hy⟩, hpt, rfl⟩ hsub
  obtain ⟨u, hu, hfu⟩ := hmem
  have hu' : 𝔇.z (decR (u : Fin _ → ℝ)) i = if b then 1 else 0 := hu
  refine ⟨decR (u : Fin _ → ℝ), u.2.2, hu', ?_⟩
  rw [chartL_of_mem f (by rw [encR_decR_of_mem u.2]; exact u.2)]
  have : (⟨encR 0 (decR (u : Fin _ → ℝ)), by rw [encR_decR_of_mem u.2]; exact u.2⟩ :
      SCR 𝔇 r M) = u := Subtype.ext (encR_decR_of_mem u.2)
  rw [this, hfu]; rfl

/-- **A semialgebraic chart of `SC 𝔇 r M`.** -/
theorem exists_chart (r : ℚ) (M : ℕ) : ∃ (V : Type) (_ : Fintype V), Nonempty (Chart 𝔇 (SC 𝔇 r M) V kp) := by
  haveI : SA.QE := SA.QE.assembled
  obtain ⟨V, hV, hPO, f, K, hemb, hsaf, ⟨A, hA⟩, hB⟩ :=
    triangulate_set (SCR 𝔇 r M) (sa_SCR (kp := kp) r M) (TR 𝔇) (sa_TR 𝔇 (kp := kp))
  classical
  have hinj : Function.Injective f := hemb.injective
  have hL : ∀ y (hy : y ∈ SC 𝔇 r M), chartL f y = (f ⟨encR 0 y, encR_mem_SCR.2 hy⟩ : V → ℝ) :=
    fun y hy => chartL_of_mem f _
  have hinv : ∀ y ∈ SC 𝔇 r M, chartΨ f (chartL f y) = y := fun y hy => by
    rw [hL y hy, chartΨ_f hinj, decR_encR]
  have hcontL : ContinuousOn (chartL f) (SC 𝔇 r M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun y : SC 𝔇 r M => chartL f y.1
    have : (fun y : SC 𝔇 r M => chartL f y.1) =
        fun y : SC 𝔇 r M => (f ⟨encR 0 y.1, encR_mem_SCR.2 y.2⟩ : V → ℝ) :=
      funext fun y => hL y.1 y.2
    rw [this]
    exact continuous_subtype_val.comp (hemb.continuous.comp
      ((continuous_encR.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _))
  haveI : CompactSpace (SCR 𝔇 r M) := isCompact_iff_compactSpace.1 (isCompact_SCR r M)
  have hface : ∀ A' : Set V, ∀ w w' : barycentricSimplex V, Cut.face w = Cut.face w' →
      w ∈ Cut.region K A' → w' ∈ Cut.region K A' := fun A' w w' h hw =>
    mem_region_of_face_eq h hw
  -- the point of the simplex over `y`, and recovery of a point from its chart value
  have hback : ∀ (u : SCR 𝔇 r M), chartL f (decR (u : Fin _ → ℝ)) = f u := fun u => by
    rw [hL _ u.2.2]
    congr 2
    exact Subtype.ext (encR_decR_of_mem u.2)
  refine ⟨V, hV, ⟨{
    L := chartL f
    Ψ := chartΨ f
    contL := hcontL
    contΨ := contΨ_of (isCompact_SC r M) hcontL hinv
    inv := hinv
    simplex := fun y hy => by rw [hL y hy]; exact (f _).2
    carrier := ?_
    carrierF := ?_
    sa := ?_ }⟩⟩
  · intro y hy w hw hsupp
    have hR : IsClosed (range f) := (isCompact_range hemb.continuous).isClosed
    have hmem := carrier_closed hR (fun w w' h hw => by rw [hA] at hw ⊢; exact hface A w w' h hw)
      (p := f ⟨encR 0 y, encR_mem_SCR.2 hy⟩) (w := ⟨w, hw⟩) ⟨_, rfl⟩ (fun v hv => by
        have := hsupp v hv; rwa [hL y hy] at this)
    obtain ⟨u, hu⟩ := hmem
    exact ⟨decR (u : Fin _ → ℝ), u.2.2, by rw [hback, hu]; rfl⟩
  · intro i ε hε y hy hz w hw hsupp
    rcases hε with rfl | rfl
    · obtain ⟨Ab, hAb⟩ := hB (i, false)
      simpa using carrierF_aux 𝔇 hemb i false hAb hy (by simpa using hz) hw hsupp
    · obtain ⟨Ab, hAb⟩ := hB (i, true)
      simpa using carrierF_aux 𝔇 hemb i true hAb hy (by simpa using hz) hw hsupp
  · rw [SA.graph_iff]
    have hgr : (fun t : (V → ℝ) × (Fin 𝔇.N → ℂ) => chartΨ f t.1 = t.2) = fun t =>
        (∃ u : SCR 𝔇 r M, (f u : V → ℝ) = t.1 ∧ decR (u : Fin _ → ℝ) = t.2) ∨
          ((¬ ∃ u : SCR 𝔇 r M, (f u : V → ℝ) = t.1) ∧ t.2 = 0) := by
      funext ⟨w, y⟩
      apply propext
      by_cases h : ∃ u : SCR 𝔇 r M, (f u : V → ℝ) = w
      · obtain ⟨u, rfl⟩ := h
        simp only
        rw [chartΨ_f hinj]
        constructor
        · intro h'; exact Or.inl ⟨u, rfl, h'⟩
        · rintro (⟨u', hu', h'⟩ | ⟨hn, -⟩)
          · rw [← hinj (Subtype.ext hu')]; exact h'
          · exact absurd ⟨u, rfl⟩ hn
      · simp only
        rw [chartΨ, dite_eq_right h]
        constructor
        · intro h'; exact Or.inr ⟨h, h'.symm⟩
        · rintro (⟨u', hu', -⟩ | ⟨-, h'⟩)
          · exact absurd ⟨u', hu'⟩ h
          · exact h'.symm
    rw [hgr]
    have hS := sa_SCR (𝔇 := 𝔇) (kp := kp) r M
    have hd := sa_decR (N := 𝔇.N) (kp := kp)
    sadef

end SemialgMoments.ArithVar.VarN.RayTop
