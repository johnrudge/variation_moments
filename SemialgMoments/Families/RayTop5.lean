module

public import SemialgMoments.Families.RayTop4

/-!
# Transport on rays, V: the local step

`local_step`: fix a Hardt transport `T` over `(0, b)`, a base `r_* ∈ (0, b)` and a continuous
semialgebraic relative cycle `Z` of `F_{1/r_*}`. Let `r₀ ∈ (0, b')` and let `W'` be a smooth
relative cycle of `F_{1/r₀}` continuously homologous to `T_{r₀} ∘ Z`. Then there are an isotopy
`φ` centred at `1/r₀` and `δ > 0` such that for `|r - r₀| < δ` the semialgebraic period of
`T_r ∘ Z` equals the fibre period of the smooth cycle `φ_{1/r} ∘ W'` (given the pairing part of
`ChainCompHyp`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {𝔇 : CubeDatum} [𝔇.CoeffK kp]

/-- The union of the images of the cubes of a chain. -/
def chainImg {q N : ℕ} (Z : Chain q N) : Set (Fin N → ℂ) := ⋃ c ∈ Z.support, c '' cube q

theorem mem_chainImg {q N : ℕ} {Z : Chain q N} {c : Cub q N} (hc : c ∈ Z.support) {x : Fin q → ℝ}
    (hx : x ∈ cube q) : c x ∈ chainImg Z :=
  mem_biUnion (Finset.mem_coe.2 hc) ⟨x, hx, rfl⟩

theorem isCompact_chainImg {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (hZ : SuppInC Z S) :
    IsCompact (chainImg Z) :=
  Z.support.finite_toSet.isCompact_biUnion fun c hc => isCompact_Icc.image_of_continuousOn (hZ c hc).1

theorem chainImg_sub {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (hZ : SuppInC Z S) :
    chainImg Z ⊆ S := by
  intro y hy
  obtain ⟨c, hc, x, hx, rfl⟩ := mem_iUnion₂.1 hy
  exact (hZ c hc).2 x hx

theorem suppInC_inter_img {q N : ℕ} {Z : Chain q N} {S A : Set (Fin N → ℂ)} (hZ : SuppInC Z S)
    (hA : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ A) : SuppInC Z (S ∩ A) :=
  fun c hc => ⟨(hZ c hc).1, fun x hx => ⟨(hZ c hc).2 x hx, hA c hc x hx⟩⟩

theorem RelCycC.inter {q N : ℕ} {Z : Chain q N} {S T A : Set (Fin N → ℂ)}
    (hZ : RelCycC q Z S T) (hA : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ A) :
    RelCycC q Z (S ∩ A) (T ∩ A) := by
  cases q with
  | zero => exact suppInC_inter_img hZ hA
  | succ q =>
    refine ⟨suppInC_inter_img hZ.1 hA, suppInC_inter_img hZ.2 fun c' hc' x hx => ?_⟩
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    exact hA c hc _ (insertNth_mem_cube i (ev_mem b) hx)

theorem RelCycC.push {q N : ℕ} {Z : Chain q N} {S T S' T' : Set (Fin N → ℂ)}
    (hZ : RelCycC q Z S T) (hTS : T ⊆ S) {f : (Fin N → ℂ) → (Fin N → ℂ)} (hf : ContinuousOn f S)
    (hfS : ∀ y ∈ S, f y ∈ S') (hfT : ∀ y ∈ T, f y ∈ T') :
    RelCycC q (TrivChains.push f Z) S' T' := by
  cases q with
  | zero => exact suppInC_push hZ hf hfS
  | succ q =>
    refine ⟨suppInC_push hZ.1 hf hfS, ?_⟩
    rw [← push_bdry]
    exact suppInC_push hZ.2 (hf.mono hTS) hfT

/-- A map which is the identity on the images does not change the homology class. -/
theorem homC_push_of_eqOn {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)}
    (hZ : RelCycC q Z S T) (hTS : T ⊆ S) {f : (Fin N → ℂ) → (Fin N → ℂ)}
    (hf : ∀ y ∈ S, f y = y) : HomC S T (TrivChains.push f Z) Z := by
  classical
  set H : ℝ → (Fin N → ℂ) → (Fin N → ℂ) := fun τ => if τ = 0 then f else id with hH
  have h := homC_homotopy' (S' := S) (T' := T) hZ hTS (H := H)
    ((continuous_snd.continuousOn).congr fun p hp => by
      by_cases h0 : p.1 = 0
      · simp [hH, h0, hf p.2 hp.2]
      · simp [hH, h0])
    (fun t _ y hy => by by_cases h0 : t = 0 <;> simp [hH, h0, hf y hy, hy])
    (fun t _ y hy => by by_cases h0 : t = 0 <;> simp [hH, h0, hf y (hTS hy), hy])
  simpa [hH, push_id] using h

section local_step

variable {E_C E_L : Set ℂ} {b b' rs : ℝ} {T : ℝ → ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
  {Z : Chain 𝔇.q 𝔇.N}

/-- **The local step.** -/
theorem local_step
    (hP : ∀ s ∉ E_C, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' → perVc 𝔇 Z = fibPerC 𝔇 Z')
    (hLT : ∀ s₀ ∉ E_L, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
      ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
        ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
          ∀ u ∈ ball s₀ r,
            (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u))
    (hTsa : SA kp (fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => T p.1.1 p.1.2 p.2))
    (hb'b : b' ≤ b) (hrs : rs ∈ Ioo 0 b)
    (hTc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => T rs p.1 p.2)
      (Ioo 0 b ×ˢ 𝔇.F ((rs : ℂ))⁻¹))
    (hTp : ∀ y ∈ 𝔇.F ((rs : ℂ))⁻¹, ∀ t ∈ Ioo 0 b,
      T rs t y ∈ 𝔇.F ((t : ℂ))⁻¹ ∧ (y ∈ 𝔇.D → T rs t y ∈ 𝔇.D))
    (hZ : RelCycC 𝔇.q Z (𝔇.F ((rs : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((rs : ℂ))⁻¹))
    (hZsa : ∀ c ∈ Z.support, SA kp c)
    (hclean : ∀ r ∈ Ioo 0 b', ((r : ℂ))⁻¹ ∉ E_C ∧ ((r : ℂ))⁻¹ ∉ E_L)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 b') {W' : Chain 𝔇.q 𝔇.N} (hW' : SuppIn W' (𝔇.F ((r₀ : ℂ))⁻¹))
    (hW'r : RelCycle 𝔇.q W' (𝔇.D ∩ 𝔇.F ((r₀ : ℂ))⁻¹))
    (hh : HomC (𝔇.F ((r₀ : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((r₀ : ℂ))⁻¹) (TrivChains.push (T rs r₀) Z) W')
    {K₁ : Set (Fin 𝔇.N → ℂ)} (hK₁ : IsCompact K₁) (hK₁Y : K₁ ⊆ 𝔇.Y) :
    ∃ ρ > 0, ∃ K : Set (Fin 𝔇.N → ℂ), ∃ I : Iso 𝔇 ((r₀ : ℂ))⁻¹ ρ K, K₁ ⊆ K ∧
      (∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K) ∧ ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ →
        r ∈ Ioo 0 b' ∧ ((r : ℂ))⁻¹ ∈ ball ((r₀ : ℂ))⁻¹ ρ ∧
        perVc 𝔇 (TrivChains.push (T rs r) Z) =
          fibPerC 𝔇 (TrivChains.push (I.φ ((r : ℂ))⁻¹) W') := by
  set s₁ : ℂ := ((r₀ : ℂ))⁻¹ with hs₁
  obtain ⟨e, d, he, hd, hed⟩ := hh
  -- the interval
  set δ₀ : ℝ := min (r₀ / 2) ((b' - r₀) / 2) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min (by linarith [hr₀.1]) (by linarith [hr₀.2])
  have hJ : ∀ t, |t - r₀| ≤ δ₀ → t ∈ Ioo 0 b' := fun t ht => by
    have h1 := min_le_left (r₀ / 2) ((b' - r₀) / 2)
    have h2 := min_le_right (r₀ / 2) ((b' - r₀) / 2)
    rw [abs_le] at ht
    exact ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  set J : Set ℝ := Icc (r₀ - δ₀) (r₀ + δ₀) with hJdef
  have hJsub : J ⊆ Ioo 0 b := fun t ht => by
    have := hJ t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨this.1, this.2.trans_le hb'b⟩
  -- the compact set
  have hZs : SuppInC Z (𝔇.F ((rs : ℂ))⁻¹) := hZ.supp
  set Zi := chainImg Z with hZi
  have hZic : IsCompact Zi := isCompact_chainImg hZs
  have hZiF : Zi ⊆ 𝔇.F ((rs : ℂ))⁻¹ := chainImg_sub hZs
  set L := (fun p : ℝ × (Fin 𝔇.N → ℂ) => T rs p.1 p.2) '' (J ×ˢ Zi) with hL
  have hLc : IsCompact L := (isCompact_Icc.prod hZic).image_of_continuousOn
    (hTc.mono (prod_mono hJsub hZiF))
  set K := L ∪ chainImg e ∪ chainImg d ∪ chainImg W' ∪ K₁ with hK
  have hKc : IsCompact K :=
    ((((hLc.union (isCompact_chainImg he)).union (isCompact_chainImg hd)).union
      (isCompact_chainImg (suppInC_of_suppIn hW'))).union hK₁)
  have hKY : K ⊆ 𝔇.Y := by
    rintro y ((((⟨⟨t, y'⟩, ⟨ht, hy'⟩, rfl⟩ | hy) | hy) | hy) | hy)
    · exact (hTp y' (hZiF hy') t (hJsub ht)).1.1
    · exact (chainImg_sub he hy).1
    · exact (chainImg_sub hd hy).2.1
    · exact (chainImg_sub (suppInC_of_suppIn hW') hy).1
    · exact hK₁Y hy
  have hs₁E : s₁ ∉ E_L := (hclean r₀ hr₀).2
  obtain ⟨ρ, hρ, hKφ⟩ := hLT s₁ hs₁E
  obtain ⟨φ, hsm, hinit, hprop⟩ := hKφ K hKc hKY
  let I : Iso 𝔇 s₁ ρ K := ⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy => (hprop a ha y hy).2.1, fun a ha y hy => (hprop a ha y hy).2.2⟩
  have hW'K : ∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K := fun c hc x hx =>
    Or.inl (Or.inr (mem_chainImg hc hx))
  -- continuity of `t ↦ 1/t` at `r₀`
  have hinvc : ContinuousAt (fun t : ℝ => ((t : ℂ))⁻¹) r₀ :=
    (Complex.continuous_ofReal.continuousAt).inv₀ (Complex.ofReal_ne_zero.2 hr₀.1.ne')
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousAt_iff.1 hinvc (ρ / 2) (half_pos hρ)
  refine ⟨ρ, hρ, K, I, subset_union_right, hW'K, min δ₀ δ₁, lt_min hδ₀p hδ₁, fun r hr => ?_⟩
  have hrδ₀ : |r - r₀| < δ₀ := hr.trans_le (min_le_left _ _)
  have hrδ₁ : |r - r₀| < δ₁ := hr.trans_le (min_le_right _ _)
  have hball : ∀ t : ℝ, |t - r₀| ≤ |r - r₀| → dist ((t : ℂ))⁻¹ s₁ < ρ / 2 := fun t ht =>
    hδ₁c (by rw [Real.dist_eq]; exact ht.trans_lt hrδ₁)
  have hrb : r ∈ Ioo 0 b' := hJ r hrδ₀.le
  have hrball : ((r : ℂ))⁻¹ ∈ ball s₁ ρ := by
    have := hball r le_rfl; rw [mem_ball]; linarith
  refine ⟨hrb, hrball, ?_⟩
  -- the homotopy step on `[r₀ - |r - r₀|, r₀ + |r - r₀|]`
  set ε := |r - r₀| with hε
  have hJr : ∀ t ∈ Icc (r₀ - ε) (r₀ + ε), |t - r₀| ≤ ε := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJrJ : ∀ t ∈ Icc (r₀ - ε) (r₀ + ε), t ∈ J := fun t ht => by
    have := hJr t ht
    rw [abs_le] at this
    exact ⟨by linarith [hrδ₀.le], by linarith [hrδ₀.le]⟩
  have hZ' : RelCycC 𝔇.q Z (𝔇.F ((rs : ℂ))⁻¹ ∩ Zi) (𝔇.D ∩ (𝔇.F ((rs : ℂ))⁻¹ ∩ Zi)) := by
    rw [← inter_assoc]; exact hZ.inter fun c hc x hx => mem_chainImg hc hx
  have h1 := homC_shift I hρ (G := T rs) (S₀ := 𝔇.F ((rs : ℂ))⁻¹ ∩ Zi) hZ'
    (a := r₀ - ε) (b := r₀ + ε) (r₀ := r₀) (r := r)
    ⟨by linarith [abs_nonneg (r - r₀)], by linarith [abs_nonneg (r - r₀)]⟩
    ⟨by linarith [neg_abs_le (r - r₀)], by linarith [le_abs_self (r - r₀)]⟩ rfl
    (fun t ht => (hJsub (hJrJ t ht)).1)
    (hTc.mono (prod_mono (fun t ht => hJsub (hJrJ t ht)) inter_subset_left))
    (fun t ht y hy => ⟨(hTp y hy.1 t (hJsub (hJrJ t ht))).1,
      Or.inl (Or.inl (Or.inl (Or.inl ⟨(t, y), ⟨hJrJ t ht, hy.2⟩, rfl⟩)))⟩)
    (fun t ht y hy => (hTp y hy.2.1 t (hJsub (hJrJ t ht))).2 hy.1)
    (fun t ht => ⟨by rw [mem_ball]; linarith [hball t (hJr t ht)], by
      rw [mem_ball, dist_eq_norm, show ((r : ℂ))⁻¹ - ((t : ℂ))⁻¹ + s₁ - s₁ =
        (((r : ℂ))⁻¹ - s₁) - (((t : ℂ))⁻¹ - s₁) by ring]
      have h1 := hball r le_rfl
      have h2 := hball t (hJr t ht)
      rw [dist_eq_norm] at h1 h2
      linarith [norm_sub_le (((r : ℂ))⁻¹ - s₁) (((t : ℂ))⁻¹ - s₁)]⟩)
  -- the push step
  have hh' : HomC (𝔇.F s₁ ∩ K) (𝔇.D ∩ 𝔇.F s₁ ∩ K) (TrivChains.push (T rs r₀) Z) W' :=
    ⟨e, d, suppInC_inter_img he fun c hc x hx => Or.inl (Or.inl (Or.inl (Or.inr
        (mem_chainImg hc hx)))),
      suppInC_inter_img hd fun c hc x hx => Or.inl (Or.inl (Or.inr (mem_chainImg hc hx))), hed⟩
  have h2 := homC_iso_push I hρ hrball hh'
  have h3 := h1.symm.trans h2
  -- the pairing
  have hcl := (hclean r hrb).1
  have hrbb : r ∈ Ioo 0 b := ⟨hrb.1, hrb.2.trans_le hb'b⟩
  refine hP _ hcl _ _ ?_ ?_ ?_ ?_ h3
  · refine hZ.push inter_subset_right (hTc.comp (continuous_const.prodMk
      continuous_id).continuousOn fun y hy => ⟨hrbb, hy⟩) (fun y hy => (hTp y hy r hrbb).1)
      fun y hy => ⟨(hTp y hy.2 r hrbb).2 hy.1, (hTp y hy.2 r hrbb).1⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
    have := hZsa c hc
    show SA Uℝ fun x => T rs r (c x)
    sadef
  · have hW'K' : SuppIn W' (𝔇.F s₁ ∩ K) := fun c hc => ⟨(hW' c hc).1, fun x hx =>
      ⟨(hW' c hc).2 x hx, hW'K c hc x hx⟩⟩
    refine TrivHyp.suppIn_push hW'K' (contDiff_slice I.smooth _) fun y hy => ?_
    have := iso_mapsF I hρ hrball (mem_ball_self hρ) hy.2 hy.1
    rwa [add_sub_cancel] at this
  · refine FibLoc.relCycle_push hW'K hW'r (contDiff_slice I.smooth _) fun y hy => ?_
    refine ⟨I.memD _ hrball y hy.2 hy.1.1, ?_⟩
    have := iso_mapsF I hρ hrball (mem_ball_self hρ) hy.2 hy.1.2
    rwa [add_sub_cancel] at this

end local_step

end SemialgMoments.ArithVar.VarN.RayTop
