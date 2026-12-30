module

public import SemialgMoments.Families.TriHypProof
public import SemialgMoments.Families.FibPerCF

/-!
# Triangulation of smooth relative cycles of the fibres, for complex `s`

The general-`s` version of `TriChart`, `TriChart2`, `TriHypProof`: `SCg 𝔇 s M = {eqs = 0, U = s,
M² |h|² ≥ 1, |y_m| ≤ M}` is a compact subset of `F_s`, semialgebraic with real parameters, and
every compact subset of `F_s` lies in some `SCg 𝔇 s M` (`exists_SCg`); it has a `Chart` with
parameters (`exists_chartg`).

**`triGenHyp 𝔇 : TriGenHyp 𝔇`**: off a finite set, every smooth relative cycle of
`(F_s, D ∩ F_s)` is face-adapted homologous, up to subdivision, to a continuous semialgebraic
(real parameters) face-adapted relative cycle.

**`latticeHyp_of_finCF`**: Lemma lattice from `FinCF` (finite generation of face-adapted
continuous relative homology) alone.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

local notation "Uℝ" => (Set.univ : Set ℝ)


variable (𝔇 : CubeDatum)

/-- A compact piece of `F_s`, `s ∈ ℂ`. -/
def SCg (s : ℂ) (M : ℕ) : Set (Fin 𝔇.N → ℂ) :=
  {y | (∀ i, MvPolynomial.eval y (𝔇.eqs i) = 0) ∧ MvPolynomial.eval y 𝔇.U = s ∧
    1 ≤ (M : ℝ) ^ 2 * Complex.normSq (MvPolynomial.eval y 𝔇.h) ∧
    ∀ m, Complex.normSq (y m) ≤ (M : ℝ) ^ 2}

/-- Its realification. -/
def SCRg (s : ℂ) (M : ℕ) : Set (Fin (𝔇.N + 𝔇.N + 1) → ℝ) := {u | u 0 = 0 ∧ decR u ∈ SCg 𝔇 s M}

variable {𝔇}

theorem SCg_sub_F {s : ℂ} (M : ℕ) : SCg 𝔇 s M ⊆ 𝔇.F s := by
  intro y hy
  refine ⟨⟨hy.1, fun h0 => ?_⟩, hy.2.1⟩
  have := hy.2.2.1
  rw [h0, map_zero, mul_zero] at this
  linarith

theorem isCompact_SCg (s : ℂ) (M : ℕ) : IsCompact (SCg 𝔇 s M) := by
  have hev : ∀ p : MvPolynomial (Fin 𝔇.N) ℂ, Continuous fun y => MvPolynomial.eval y p :=
    fun p => MvPolynomial.continuous_eval p
  have hcl : IsClosed (SCg 𝔇 s M) := by
    simp only [SCg, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_eq (hev _) continuous_const).inter
      ((isClosed_eq (hev _) continuous_const).inter
        ((isClosed_le continuous_const
          (continuous_const.mul (Complex.continuous_normSq.comp (hev _)))).inter
          (isClosed_iInter fun m =>
            isClosed_le (Complex.continuous_normSq.comp (continuous_apply m)) continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨M, fun y hy => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).2 fun m => ?_
  have h := hy.2.2.2 m
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (y m), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

theorem exists_SCg {s : ℂ} {K : Set (Fin 𝔇.N → ℂ)} (hK : IsCompact K)
    (hKF : K ⊆ 𝔇.F s) : ∃ M : ℕ, K ⊆ SCg 𝔇 s M := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > 0, ∀ y ∈ K, μ ≤ Complex.normSq (MvPolynomial.eval y 𝔇.h) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
        (Complex.continuous_normSq.comp (MvPolynomial.continuous_eval _)).continuousOn
      exact ⟨_, Complex.normSq_pos.2 (hKF hy₀).1.2, fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (max B (1 / μ) + 1)
  have hBM : B ≤ M := by linarith [le_max_left B (1 / μ)]
  have hμM : 1 / μ ≤ M := by linarith [le_max_right B (1 / μ)]
  have hM1 : (1 : ℝ) ≤ M := by linarith [one_div_pos.2 hμ, le_max_right B (1 / μ)]
  have hMμ : 1 ≤ (M : ℝ) * μ := by rwa [div_le_iff₀ hμ] at hμM
  refine ⟨M, fun y hy => ⟨(hKF hy).1.1, ?_, ?_, fun m => ?_⟩⟩
  · exact (hKF hy).2
  · have := hμK y hy
    nlinarith
  · rw [Complex.normSq_eq_norm_sq]
    have h1 := norm_le_pi_norm y m
    have h2 := hB y hy
    nlinarith [norm_nonneg (y m)]

theorem encR_mem_SCRg {s : ℂ} {M : ℕ} {y : Fin 𝔇.N → ℂ} :
    encR 0 y ∈ SCRg 𝔇 s M ↔ y ∈ SCg 𝔇 s M := by
  simp [SCRg, encR_zero, decR_encR]

theorem encR_decR_of_memg {s : ℂ} {M : ℕ} {u : Fin (𝔇.N + 𝔇.N + 1) → ℝ} (hu : u ∈ SCRg 𝔇 s M) :
    encR 0 (decR u) = u := by
  conv_rhs => rw [← encR_decR u]
  rw [hu.1]

theorem isCompact_SCRg (s : ℂ) (M : ℕ) : IsCompact (SCRg 𝔇 s M) := by
  have : SCRg 𝔇 s M = (fun y => encR 0 y) '' SCg 𝔇 s M := by
    ext u
    constructor
    · intro hu; exact ⟨decR u, hu.2, encR_decR_of_memg hu⟩
    · rintro ⟨y, hy, rfl⟩; exact encR_mem_SCRg.2 hy
  rw [this]
  exact (isCompact_SCg s M).image (continuous_encR.comp (continuous_const.prodMk continuous_id))

theorem sa_SCRg (s : ℂ) (M : ℕ) : SA Uℝ fun u => u ∈ SCRg 𝔇 s M := by
  have hs : SA Uℝ fun _ : Fin (𝔇.N + 𝔇.N + 1) → ℝ => s :=
    SA.complex_iff.2 ⟨SA.of_mem (mem_univ _), SA.of_mem (mem_univ _)⟩
  have hd := sa_decR (N := 𝔇.N) (kp := Uℝ)
  have hU : SA Uℝ fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.U :=
    𝔇.sa_U hd
  have hh : SA Uℝ fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) 𝔇.h :=
    𝔇.sa_h hd
  have he : ∀ i, SA Uℝ fun u : Fin (𝔇.N + 𝔇.N + 1) → ℝ => MvPolynomial.eval (decR u) (𝔇.eqs i) :=
    fun i => 𝔇.sa_eqs i hd
  simp only [SCRg, SCg, Set.mem_ofPred_eq]
  have hd' : SA Uℝ (decR (N := 𝔇.N)) := hd
  clear hd
  sadef

variable (𝔇) in
theorem carrierF_auxg {s : ℂ} {M : ℕ} {V : Type} [Fintype V] [PartialOrder V]
    {f : SCRg 𝔇 s M → barycentricSimplex V} (hemb : Topology.IsEmbedding f)
    [CompactSpace (SCRg 𝔇 s M)] {K : Set V} (i : Fin (𝔇.q + 1)) (b : Bool) {Ab : Set V}
    (hAb : f '' {x : SCRg 𝔇 s M | (x : Fin _ → ℝ) ∈ TR 𝔇 (i, b)} = Cut.region K Ab)
    {y : Fin 𝔇.N → ℂ} (hy : y ∈ SCg 𝔇 s M) (hz : 𝔇.z y i = if b then 1 else 0)
    {w : V → ℝ} (hw : w ∈ StdSimplex V) (hsupp : ∀ v, 0 < w v → 0 < chartL f y v) :
    ∃ y' ∈ SCg 𝔇 s M, 𝔇.z y' i = (if b then 1 else 0) ∧ chartL f y' = w := by
  have hR : IsClosed (f '' {x : SCRg 𝔇 s M | (x : Fin _ → ℝ) ∈ TR 𝔇 (i, b)}) :=
    (((isClosed_TR (i, b)).preimage continuous_subtype_val).isCompact.image
      hemb.continuous).isClosed
  have hpt : encR 0 y ∈ TR 𝔇 (i, b) := by
    change 𝔇.z (decR (encR 0 y)) i = if b then 1 else 0
    rw [decR_encR, hz]
  have hL : chartL f y = (f ⟨encR 0 y, encR_mem_SCRg.2 hy⟩ : V → ℝ) := chartL_of_mem f _
  set w' : barycentricSimplex V := ⟨w, hw⟩
  have hsub : Cut.face w' ⊆ Cut.face (f ⟨encR 0 y, encR_mem_SCRg.2 hy⟩) := fun v hv => by
    have := hsupp v hv; rwa [hL] at this
  have hmem := carrier_closed hR
    (fun w w' h hw => by rw [hAb] at hw ⊢; exact mem_region_of_face_eq h hw)
    ⟨⟨encR 0 y, encR_mem_SCRg.2 hy⟩, hpt, rfl⟩ hsub
  obtain ⟨u, hu, hfu⟩ := hmem
  have hu' : 𝔇.z (decR (u : Fin _ → ℝ)) i = if b then 1 else 0 := hu
  refine ⟨decR (u : Fin _ → ℝ), u.2.2, hu', ?_⟩
  rw [chartL_of_mem f (by rw [encR_decR_of_memg u.2]; exact u.2)]
  have : (⟨encR 0 (decR (u : Fin _ → ℝ)), by rw [encR_decR_of_memg u.2]; exact u.2⟩ :
      SCRg 𝔇 s M) = u := Subtype.ext (encR_decR_of_memg u.2)
  rw [this, hfu]; rfl

variable (𝔇) in
/-- **A semialgebraic chart of `SCg 𝔇 s M`.** -/
theorem exists_chartg (s : ℂ) (M : ℕ) : ∃ (V : Type) (_ : Fintype V), Nonempty (Chart 𝔇 (SCg 𝔇 s M) V Uℝ) := by
  haveI : SA.QE := SA.QE.assembled
  obtain ⟨V, hV, hPO, f, K, hemb, hsaf, ⟨A, hA⟩, hB⟩ :=
    triangulate_set (SCRg 𝔇 s M) (sa_SCRg s M) (TR 𝔇) (fun b => sa_TR 𝔇 (kp := Uℝ) b)
  classical
  have hinj : Function.Injective f := hemb.injective
  have hL : ∀ y (hy : y ∈ SCg 𝔇 s M), chartL f y = (f ⟨encR 0 y, encR_mem_SCRg.2 hy⟩ : V → ℝ) :=
    fun y hy => chartL_of_mem f _
  have hinv : ∀ y ∈ SCg 𝔇 s M, chartΨ f (chartL f y) = y := fun y hy => by
    rw [hL y hy, chartΨ_f hinj, decR_encR]
  have hcontL : ContinuousOn (chartL f) (SCg 𝔇 s M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun y : SCg 𝔇 s M => chartL f y.1
    have : (fun y : SCg 𝔇 s M => chartL f y.1) =
        fun y : SCg 𝔇 s M => (f ⟨encR 0 y.1, encR_mem_SCRg.2 y.2⟩ : V → ℝ) :=
      funext fun y => hL y.1 y.2
    rw [this]
    exact continuous_subtype_val.comp (hemb.continuous.comp
      ((continuous_encR.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _))
  haveI : CompactSpace (SCRg 𝔇 s M) := isCompact_iff_compactSpace.1 (isCompact_SCRg s M)
  have hface : ∀ A' : Set V, ∀ w w' : barycentricSimplex V, Cut.face w = Cut.face w' →
      w ∈ Cut.region K A' → w' ∈ Cut.region K A' := fun A' w w' h hw =>
    mem_region_of_face_eq h hw
  -- the point of the simplex over `y`, and recovery of a point from its chart value
  have hback : ∀ (u : SCRg 𝔇 s M), chartL f (decR (u : Fin _ → ℝ)) = f u := fun u => by
    rw [hL _ u.2.2]
    congr 2
    exact Subtype.ext (encR_decR_of_memg u.2)
  refine ⟨V, hV, ⟨{
    L := chartL f
    Ψ := chartΨ f
    contL := hcontL
    contΨ := contΨ_of (isCompact_SCg s M) hcontL hinv
    inv := hinv
    simplex := fun y hy => by rw [hL y hy]; exact (f _).2
    carrier := ?_
    carrierF := ?_
    sa := ?_ }⟩⟩
  · intro y hy w hw hsupp
    have hR : IsClosed (range f) := (isCompact_range hemb.continuous).isClosed
    have hmem := carrier_closed hR (fun w w' h hw => by rw [hA] at hw ⊢; exact hface A w w' h hw)
      (p := f ⟨encR 0 y, encR_mem_SCRg.2 hy⟩) (w := ⟨w, hw⟩) ⟨_, rfl⟩ (fun v hv => by
        have := hsupp v hv; rwa [hL y hy] at this)
    obtain ⟨u, hu⟩ := hmem
    exact ⟨decR (u : Fin _ → ℝ), u.2.2, by rw [hback, hu]; rfl⟩
  · intro i ε hε y hy hz w hw hsupp
    rcases hε with rfl | rfl
    · obtain ⟨Ab, hAb⟩ := hB (i, false)
      simpa using carrierF_auxg 𝔇 hemb i false hAb hy (by simpa using hz) hw hsupp
    · obtain ⟨Ab, hAb⟩ := hB (i, true)
      simpa using carrierF_auxg 𝔇 hemb i true hAb hy (by simpa using hz) hw hsupp
  · rw [SA.graph_iff]
    have hgr : (fun t : (V → ℝ) × (Fin 𝔇.N → ℂ) => chartΨ f t.1 = t.2) = fun t =>
        (∃ u : SCRg 𝔇 s M, (f u : V → ℝ) = t.1 ∧ decR (u : Fin _ → ℝ) = t.2) ∨
          ((¬ ∃ u : SCRg 𝔇 s M, (f u : V → ℝ) = t.1) ∧ t.2 = 0) := by
      funext ⟨w, y⟩
      apply propext
      by_cases h : ∃ u : SCRg 𝔇 s M, (f u : V → ℝ) = w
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
    have hS := sa_SCRg (𝔇 := 𝔇) s M
    have hd : SA Uℝ (decR (N := 𝔇.N)) := sa_decR
    sadef


variable (𝔇) in
/-- **Triangulation up to subdivision, for complex `s`.** -/
theorem triGenHyp : TriGenHyp 𝔇 := by
  obtain ⟨E, hE, hcol⟩ := face_collapse 𝔇
  refine ⟨E, hE.countable, fun s hs Z' hZ' hZ'r => ?_⟩
  obtain ⟨Z₁, k, hZ₁, hZ₁r, hg, hhom⟩ := hcol _ hs Z' hZ' hZ'r
  obtain ⟨M, hM⟩ := exists_SCg (isCompact_chainImg (suppInC_of_suppIn hZ₁))
    (chainImg_sub (suppInC_of_suppIn hZ₁))
  have hZS : SuppIn Z₁ (SCg 𝔇 s M) := fun c hc =>
    ⟨(hZ₁ c hc).1, fun x hx => hM (mem_chainImg hc hx)⟩
  obtain ⟨V, hV, ⟨C⟩⟩ := exists_chartg 𝔇 s M
  obtain ⟨Z₃, hsa, hrel, hg3, hK⟩ := approx_chart' C (SCg_sub_F M) hZS hZ₁r hg
  refine ⟨Sd^[k] Z₃, ⟨relCycC_Sd_iter k hrel, fun c hc => ?_, bdryInFaces_Sd_iter hg3⟩,
    ⟨k, ((hhom.Sd_iter k).trans hK.toHomCF_Sd).symm⟩⟩
  obtain ⟨c₀, hc₀, j, -, rfl⟩ := mem_support_Sd_iter k hc
  exact (hsa c₀ hc₀).comp (sa_cell k j).of_empty

/-- **Lemma lattice from finite generation of face-adapted continuous relative homology.** -/
theorem latticeHyp_of_finCF
    (hF : ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, FinCF 𝔇 s) :
    ThmE.Analytic.LatticeHyp :=
  latticeHyp_of_CF triGenHyp hF

end SemialgMoments.ArithVar.VarN.RayTop
