module

public import SemialgMoments.Families.RayZ1
public import SemialgMoments.Families.NoOS
public import SemialgMoments.Families.CoreProof
public import SemialgMoments.Families.TriHypProof

/-!
# Transport on the ray `s = t`, II: semialgebraic cubes along the ray

The analogue of `RayTopS.rayCubeHyp_of_compS` for the ray `s = t`, `t → 0+`.

* `connect_identity0`: the identity theorem along the ray `s = t`.
* `local_step0`: the local step.
* `RayCubeHyp0K kp 𝔇`: a fibre-period germ at `x₁ > 0` continued along `(0, x₁]` (avoiding a finite
  set) is, near `0+`, `2πi Σ_j n_j ∫_{[0,1]^q} resDens(Φ_j(r, ·))` with `Φ_j` jointly
  semialgebraic over `∅`, continuous and nondegenerate in `F_r`.
* **`rayCubeHyp0`**: `RayCubeHyp0K kp 𝔇` for every cube datum (unconditional).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp Collapse ExplLift SemialgMoments.Families.OMin

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **Semialgebraic cubes along the ray `s = t`.** -/
def RayCubeHyp0K (kp : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ) ∉ E) → 𝔇.Afib (x₁ : ℂ) a →
    g =ᶠ[𝓝 (x₁ : ℂ)] a →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) →
    ∃ (m : ℕ) (n : Fin m → ℤ) (Φ : Fin m → ℝ → Cub 𝔇.q 𝔇.N),
      (∀ j, SA kp fun z : ℝ × (Fin 𝔇.q → ℝ) => Φ j z.1 z.2) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∀ j, ContinuousOn (Φ j r) (cube 𝔇.q)) ∧
        (∀ j, ∀ x ∈ cube 𝔇.q, dJ 𝔇 (Φ j r x) ≠ 0 ∧ gradSq 𝔇 (Φ j r x) ≠ 0) ∧
        g r = 2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) *
          ∫ x in Vc, resDens 𝔇 (Φ j r) x

/-- `RayCubeHyp0K` without parameters. -/
def RayCubeHyp0 (𝔇 : CubeDatum) : Prop := RayCubeHyp0K ∅ 𝔇

variable {𝔇 : CubeDatum} in
theorem homCF_shift0 {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K)
    (hIf : IsoFace I) (hρ : 0 < ρ)
    {G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} {S₀ : Set (Fin 𝔇.N → ℂ)} {Z : Chain 𝔇.q 𝔇.N}
    (hZ : RelCycC 𝔇.q Z S₀ (𝔇.D ∩ S₀)) (hZf : BdryInFaces 𝔇 𝔇.q Z) {a b r₀ r : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b)
    (hs₁ : s₁ = (r₀ : ℂ)) (hpos : ∀ t ∈ Icc a b, 0 < t)
    (hGc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2) (Icc a b ×ˢ S₀))
    (hGF : ∀ t ∈ Icc a b, ∀ y ∈ S₀, G t y ∈ 𝔇.F (t : ℂ) ∧ G t y ∈ K)
    (hGD : ∀ t ∈ Icc a b, ∀ y ∈ 𝔇.D ∩ S₀, G t y ∈ 𝔇.D)
    (hGf : ∀ t ∈ Icc a b, FacePres 𝔇 (G t) (𝔇.D ∩ S₀))
    (hball : ∀ t ∈ Icc a b, (t : ℂ) ∈ ball s₁ ρ ∧
      (r : ℂ) - (t : ℂ) + s₁ ∈ ball s₁ ρ) :
    HomCF 𝔇 (𝔇.F (r : ℂ)) (𝔇.D ∩ 𝔇.F (r : ℂ))
      (TrivChains.push (I.φ (r : ℂ)) (TrivChains.push (G r₀) Z))
      (TrivChains.push (G r) Z) := by
  set tt : ℝ → ℝ := fun τ => r₀ + τ * (r - r₀) with htt
  have htt_mem : ∀ τ ∈ Icc (0 : ℝ) 1, tt τ ∈ Icc a b := fun τ hτ => by
    have h1 := hτ.1; have h2 := hτ.2
    constructor
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.1, hr.1]
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.2, hr.2]
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun τ y => I.φ ((r : ℂ) - ((tt τ : ℝ) : ℂ) + s₁) (G (tt τ) y) with hH
  have hcont : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) := by
    have hφ : Continuous fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2 := I.smooth.continuous
    have htc : Continuous tt := continuous_const.add (continuous_id.mul continuous_const)
    have hinv : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => ((tt p.1 : ℝ) : ℂ))
        (Icc (0 : ℝ) 1 ×ˢ S₀) := by
      exact (Complex.continuous_ofReal.comp (htc.comp continuous_fst)).continuousOn
    have hG : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G (tt p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) :=
      hGc.comp ((htc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨htt_mem _ hp.1, hp.2⟩
    exact hφ.comp_continuousOn ((continuousOn_const.sub hinv).add continuousOn_const |>.prodMk hG)
  have hmapF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S₀, H τ y ∈ 𝔇.F (r : ℂ) := fun τ hτ y hy => by
    obtain ⟨hF, hK⟩ := hGF _ (htt_mem τ hτ) y hy
    obtain ⟨hb1, hb2⟩ := hball _ (htt_mem τ hτ)
    have := iso_mapsF I hρ hb2 hb1 hK hF
    rwa [show ((tt τ : ℝ) : ℂ) + ((r : ℂ) - ((tt τ : ℝ) : ℂ) + s₁ - s₁) = (r : ℂ) by
      ring] at this
  have hmapD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ S₀, H τ y ∈ 𝔇.D ∩ 𝔇.F (r : ℂ) :=
    fun τ hτ y hy => ⟨I.memD _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2
      (hGD _ (htt_mem τ hτ) y hy), hmapF τ hτ y hy.2⟩
  have hface : ∀ τ ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H τ) (𝔇.D ∩ S₀) := fun τ hτ y hy j ε hε hj =>
    hIf _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2 j ε hε
      (hGf _ (htt_mem τ hτ) y hy j ε hε hj)
  have hh : HomCF 𝔇 (𝔇.F (r : ℂ)) (𝔇.D ∩ 𝔇.F (r : ℂ)) (TrivChains.push (H 0) Z)
      (TrivChains.push (H 1) Z) :=
    homCF_homotopy' hZ hZf inter_subset_right hcont hmapF hmapD hface
  have h0 : H 0 = I.φ (r : ℂ) ∘ G r₀ := by
    funext y; simp only [hH, htt, zero_mul, add_zero, Function.comp_apply]
    rw [← hs₁, sub_add_cancel]
  have h1 : H 1 = G r := by
    funext y; simp only [hH, htt, one_mul, add_sub_cancel, sub_self, zero_add, I.init, id]
  rw [h0, h1, ← push_comp] at hh
  exact hh


/-- **The identity theorem along the ray.** -/
theorem connect_identity0 {b' : ℝ} (F : ℝ → ℂ)
    (hloc : ∀ r₀ ∈ Ioo 0 b', ∃ D : ℂ → ℂ, ∃ ε > 0, AnalyticOnNhd ℂ D (ball (r₀ : ℂ) ε) ∧
      ∀ᶠ r in 𝓝 r₀, (F r = 0 ↔ D (r : ℂ) = 0))
    {rs : ℝ} (hrs : rs ∈ Ioo 0 b') (hbase : ∀ᶠ r in 𝓝 rs, F r = 0) :
    ∀ r ∈ Ioo 0 b', F r = 0 := by
  set A : Set ℝ := {r | r ∈ Ioo 0 b' ∧ ∀ᶠ r' in 𝓝 r, F r' = 0} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨hr, hev⟩
    filter_upwards [isOpen_Ioo.mem_nhds hr, hev.eventually_nhds] with r' h1 h2 using ⟨h1, h2⟩
  have hsub : Ioo 0 b' ⊆ A := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hAo ⟨rs, hrs, hrs, hbase⟩ ?_
    rintro r₀ ⟨hcl, hr₀⟩
    obtain ⟨D, ε, hε, hD, hev⟩ := hloc r₀ hr₀
    have hinvc : ContinuousAt (fun t : ℝ => (t : ℂ)) r₀ :=
      Complex.continuous_ofReal.continuousAt
    have hball : ∀ᶠ r : ℝ in 𝓝 r₀, (r : ℂ) ∈ ball (r₀ : ℂ) ε :=
      hinvc.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    obtain ⟨U, hU, hUo, hr₀U⟩ := _root_.mem_nhds_iff.1 (hev.and (hball.and (isOpen_Ioo.mem_nhds hr₀)))
    obtain ⟨r₁, hr₁U, hr₁A⟩ := mem_closure_iff.1 hcl U hUo hr₀U
    -- `D` vanishes near `1/r₁`
    have hD0 : ∀ᶠ r : ℝ in 𝓝 r₁, D (r : ℂ) = 0 := by
      filter_upwards [hr₁A.2, hUo.mem_nhds hr₁U] with r h1 h2
      exact (hU h2).1.1 h1
    have hr₁0 : r₁ ≠ 0 := (hU hr₁U).2.2.1.ne'
    have htend : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] r₁) (𝓝[≠] (r₁ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        exact hr
    have hfreq : ∃ᶠ z in 𝓝[≠] (r₁ : ℂ), D z = 0 :=
      htend.frequently (hD0.filter_mono nhdsWithin_le_nhds).frequently
    have hzero := hD.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (hU hr₁U).2.1 hfreq
    refine ⟨hr₀, ?_⟩
    filter_upwards [hUo.mem_nhds hr₀U] with r hr
    exact (hU hr).1.2 (hzero (hU hr).2.1)
  exact fun r hr => (hsub hr).2.self_of_nhds

variable {𝔇 : CubeDatum} [𝔇.CoeffK kp]

section local_step0

variable {E_C E_L : Set ℂ} {b b' rs : ℝ} {T : ℝ → ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
  {Z : Chain 𝔇.q 𝔇.N}

/-- **The local step.** -/
theorem local_step0
    (hP : ∀ s ∉ E_C, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      BdryInFaces 𝔇 𝔇.q Z → HomCS 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' → perVc 𝔇 Z = fibPerC 𝔇 Z')
    (hLT : ∀ s₀ ∉ E_L, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
      ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
        ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧
          (∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (φ a y) j = ε) ∧
          ∀ u ∈ ball s₀ r,
            (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u))
    (hTsa : SA kp (fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => T p.1.1 p.1.2 p.2))
    (hb'b : b' ≤ b) (hrs : rs ∈ Ioo 0 b)
    (hTc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => T rs p.1 p.2)
      (Ioo 0 b ×ˢ 𝔇.F (rs : ℂ)))
    (hTp : ∀ y ∈ 𝔇.F (rs : ℂ), ∀ t ∈ Ioo 0 b,
      T rs t y ∈ 𝔇.F (t : ℂ) ∧ (y ∈ 𝔇.D → T rs t y ∈ 𝔇.D))
    (hTf : ∀ t ∈ Ioo 0 b, FacePres 𝔇 (T rs t) (𝔇.F (rs : ℂ)))
    (hZ : RelCycC 𝔇.q Z (𝔇.F (rs : ℂ)) (𝔇.D ∩ 𝔇.F (rs : ℂ)))
    (hZsa : ∀ c ∈ Z.support, SA kp c) (hZf : BdryInFaces 𝔇 𝔇.q Z)
    (hclean : ∀ r ∈ Ioo 0 b', (r : ℂ) ∉ E_C ∧ (r : ℂ) ∉ E_L)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 b') {W' : Chain 𝔇.q 𝔇.N} (hW' : SuppIn W' (𝔇.F (r₀ : ℂ)))
    (hW'r : RelCycle 𝔇.q W' (𝔇.D ∩ 𝔇.F (r₀ : ℂ)))
    (hh : HomCS 𝔇 (𝔇.F (r₀ : ℂ)) (𝔇.D ∩ 𝔇.F (r₀ : ℂ)) (TrivChains.push (T rs r₀) Z) W')
    {K₁ : Set (Fin 𝔇.N → ℂ)} (hK₁ : IsCompact K₁) (hK₁Y : K₁ ⊆ 𝔇.Y) :
    ∃ ρ > 0, ∃ K : Set (Fin 𝔇.N → ℂ), ∃ I : Iso 𝔇 (r₀ : ℂ) ρ K, IsoFace I ∧ K₁ ⊆ K ∧
      (∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K) ∧ ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ →
        r ∈ Ioo 0 b' ∧ (r : ℂ) ∈ ball (r₀ : ℂ) ρ ∧
        perVc 𝔇 (TrivChains.push (T rs r) Z) =
          fibPerC 𝔇 (TrivChains.push (I.φ (r : ℂ)) W') := by
  set s₁ : ℂ := (r₀ : ℂ) with hs₁
  obtain ⟨kS, e, d, he, hd, hg, hed⟩ := hh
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
  have hZs : SuppInC Z (𝔇.F (rs : ℂ)) := hZ.supp
  set Zi := chainImg Z with hZi
  have hZic : IsCompact Zi := isCompact_chainImg hZs
  have hZiF : Zi ⊆ 𝔇.F (rs : ℂ) := chainImg_sub hZs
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
    fun a ha y hy hyD => by
      obtain ⟨hyY, i, hi⟩ := hyD
      refine ⟨(hprop a ha y hy).1, i, ?_⟩
      rcases hi with hi | hi
      · exact Or.inl ((hprop a ha y hy).2.1 i 0 (Or.inl rfl) hi)
      · exact Or.inr ((hprop a ha y hy).2.1 i 1 (Or.inr rfl) hi),
    fun a ha y hy => (hprop a ha y hy).2.2⟩
  have hIf : IsoFace I := fun a ha y hy => (hprop a ha y hy).2.1
  have hW'K : ∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K := fun c hc x hx =>
    Or.inl (Or.inr (mem_chainImg hc hx))
  -- continuity of `t ↦ 1/t` at `r₀`
  have hinvc : ContinuousAt (fun t : ℝ => (t : ℂ)) r₀ :=
    Complex.continuous_ofReal.continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousAt_iff.1 hinvc (ρ / 2) (half_pos hρ)
  refine ⟨ρ, hρ, K, I, hIf, subset_union_right, hW'K, min δ₀ δ₁, lt_min hδ₀p hδ₁, fun r hr => ?_⟩
  have hrδ₀ : |r - r₀| < δ₀ := hr.trans_le (min_le_left _ _)
  have hrδ₁ : |r - r₀| < δ₁ := hr.trans_le (min_le_right _ _)
  have hball : ∀ t : ℝ, |t - r₀| ≤ |r - r₀| → dist (t : ℂ) s₁ < ρ / 2 := fun t ht =>
    hδ₁c (by rw [Real.dist_eq]; exact ht.trans_lt hrδ₁)
  have hrb : r ∈ Ioo 0 b' := hJ r hrδ₀.le
  have hrball : (r : ℂ) ∈ ball s₁ ρ := by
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
  have hZ' : RelCycC 𝔇.q Z (𝔇.F (rs : ℂ) ∩ Zi) (𝔇.D ∩ (𝔇.F (rs : ℂ) ∩ Zi)) := by
    rw [← inter_assoc]; exact hZ.inter fun c hc x hx => mem_chainImg hc hx
  have h1 := homCF_shift0 I hIf hρ (G := T rs) (S₀ := 𝔇.F (rs : ℂ) ∩ Zi) hZ' hZf
    (a := r₀ - ε) (b := r₀ + ε) (r₀ := r₀) (r := r)
    ⟨by linarith [abs_nonneg (r - r₀)], by linarith [abs_nonneg (r - r₀)]⟩
    ⟨by linarith [neg_abs_le (r - r₀)], by linarith [le_abs_self (r - r₀)]⟩ rfl
    (fun t ht => (hJsub (hJrJ t ht)).1)
    (hTc.mono (prod_mono (fun t ht => hJsub (hJrJ t ht)) inter_subset_left))
    (fun t ht y hy => ⟨(hTp y hy.1 t (hJsub (hJrJ t ht))).1,
      Or.inl (Or.inl (Or.inl (Or.inl ⟨(t, y), ⟨hJrJ t ht, hy.2⟩, rfl⟩)))⟩)
    (fun t ht y hy => (hTp y hy.2.1 t (hJsub (hJrJ t ht))).2 hy.1)
    (fun t ht y hy => hTf t (hJsub (hJrJ t ht)) y hy.2.1)
    (fun t ht => ⟨by rw [mem_ball]; linarith [hball t (hJr t ht)], by
      rw [mem_ball, dist_eq_norm, show (r : ℂ) - (t : ℂ) + s₁ - s₁ =
        ((r : ℂ) - s₁) - ((t : ℂ) - s₁) by ring]
      have h1 := hball r le_rfl
      have h2 := hball t (hJr t ht)
      rw [dist_eq_norm] at h1 h2
      linarith [norm_sub_le ((r : ℂ) - s₁) ((t : ℂ) - s₁)]⟩)
  -- the push step
  have hh' : HomCF 𝔇 (𝔇.F s₁ ∩ K) (𝔇.D ∩ 𝔇.F s₁ ∩ K) (TrivChains.push (T rs r₀) Z)
      (Sd^[kS] W') :=
    ⟨e, d, suppInC_inter_img he fun c hc x hx => Or.inl (Or.inl (Or.inl (Or.inr
        (mem_chainImg hc hx)))),
      suppInC_inter_img hd fun c hc x hx => Or.inl (Or.inl (Or.inr (mem_chainImg hc hx))), hg,
      hed⟩
  have h2 := homCF_iso_push I hIf hρ hrball hh'
  have h3 := h1.symm.trans h2
  -- the pairing
  have hcl := (hclean r hrb).1
  have hrbb : r ∈ Ioo 0 b := ⟨hrb.1, hrb.2.trans_le hb'b⟩
  refine hP _ hcl _ _ ?_ ?_ ?_ ?_
    (bdryInFaces_push (fun c hc x hx => (hZ.supp c hc).2 x hx) (hTf r hrbb) hZf)
    ⟨kS, by rw [← push_Sd_iter]; exact h3⟩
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

end local_step0

variable (𝔇)

/-- **`RayCubeHyp` from the comparison of continuous and smooth relative homology.** -/
theorem rayCubeHyp0_of_compS (hC : ChainCompHypSK kp 𝔇) : RayCubeHyp0K kp 𝔇 := by
  classical
  obtain ⟨E_C, hECf, hP, hS, hTri⟩ := hC
  obtain ⟨E_L, hELf, hLT⟩ := locTrivHypF 𝔇
  obtain ⟨E_F, hEFf, hB⟩ := fibLocSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇)
  refine ⟨E_C ∪ E_L ∪ E_F ∪ K₀ 𝔇, ((hECf.union hELf).union hEFf).union (K₀_finite 𝔇), ?_⟩
  intro x₁ g a hx₁ hray ha hga hg
  obtain ⟨b, hb, T, hTsa, hT⟩ := ray_hardt0 𝔇 (kp := kp)
  set b' := min b x₁ with hb'def
  have hb' : 0 < b' := lt_min hb hx₁
  have hclean : ∀ r ∈ Ioo 0 b', (r : ℂ) ∉ E_C ∧ (r : ℂ) ∉ E_L ∧ (r : ℂ) ∉ E_F ∧
      (r : ℂ) ∉ K₀ 𝔇 := fun r hr => by
    have := hray r hr.1 (hr.2.le.trans (min_le_right _ _))
    simp only [mem_union, not_or] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hbb : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  -- the germs along the ray
  have hne : ∀ x : ℝ, 0 < x → (x : ℂ) ≠ 0 := fun x hx => Complex.ofReal_ne_zero.2 hx.ne'
  have hx₁F : (x₁ : ℂ) ∈ E_Fᶜ := fun h => hray x₁ hx₁ le_rfl (Or.inl (Or.inr h))
  have hEFc : (E_Fᶜ)ᶜ.Finite := by rw [compl_compl]; exact hEFf
  have hgerm : ∀ x ∈ Ioo 0 b', ∃ a0 : ℂ → ℂ, 𝔇.Afib (x : ℂ) a0 ∧ g =ᶠ[𝓝 (x : ℂ)] a0 :=
    fun x hx => ⟨g, branch_of_segment hB hEFc (hx.2.le.trans (min_le_right _ _)) hx₁F
      (hclean x hx).2.2.1 (fun y hy hy' => hg y (hx.1.trans_le hy) hy') (hB.congr ha hga.symm),
      EventuallyEq.rfl⟩
  -- the base point and the semialgebraic cycle
  obtain ⟨rq, hrq0, hrqb⟩ := exists_rat_btwn hb'
  set rs : ℝ := (rq : ℝ) with hrsdef
  have hrs : rs ∈ Ioo 0 b' := ⟨by exact_mod_cast hrq0, hrqb⟩
  have hrsb := hbb rs hrs
  obtain ⟨hTc, hTp⟩ := hT rs hrsb
  set ss : ℂ := (rs : ℂ) with hss
  obtain ⟨as, ⟨cs, hcs⟩, hgs⟩ := hgerm rs hrs
  have hW0 := suppIn_cyc cs
  have hW0r : RelCycle 𝔇.q (cs.cyc ss) (𝔇.D ∩ 𝔇.F ss) := cs.cycle.self_of_nhds
  have hrw : ((((rq⁻¹ : ℚ) : ℝ) : ℂ))⁻¹ = ss := by
    rw [hss, hrsdef]; push_cast; rw [inv_inv]
  have hTri' := hTri rq⁻¹ (inv_pos.2 (Rat.cast_pos.mp hrq0))
  rw [hrw] at hTri'
  obtain ⟨Z, hZ, hZsa, hZf, hZW⟩ := hTri' (hclean rs hrs).1 (cs.cyc ss) hW0 hW0r
  have hTp' : ∀ y ∈ 𝔇.F ss, ∀ t ∈ Ioo 0 b, T rs t y ∈ 𝔇.F (t : ℂ) ∧
      (y ∈ 𝔇.D → T rs t y ∈ 𝔇.D) := fun y hy t ht =>
    ⟨((hTp y hy).2 t ht).1, ((hTp y hy).2 t ht).2.1⟩
  have hTf : ∀ t ∈ Ioo 0 b, FacePres 𝔇 (T rs t) (𝔇.F (rs : ℂ)) := fun t ht y hy =>
    ((hTp y hy).2 t ht).2.2
  have hcl2 : ∀ r ∈ Ioo 0 b', (r : ℂ) ∉ E_C ∧ (r : ℂ) ∉ E_L := fun r hr =>
    ⟨(hclean r hr).1, (hclean r hr).2.1⟩
  have hlocal := fun {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 b') {W' : Chain 𝔇.q 𝔇.N} hW' hW'r hh
      {K₁ : Set (Fin 𝔇.N → ℂ)} (hK₁ : IsCompact K₁) (hK₁Y : K₁ ⊆ 𝔇.Y) =>
    local_step0 (E_C := E_C) (E_L := E_L) (T := T) (Z := Z) hP hLT hTsa (min_le_left b x₁) hrsb
      hTc hTp' hTf hZ hZsa hZf hcl2 hr₀ (W' := W') hW' hW'r hh hK₁ hK₁Y
  set P : ℝ → ℂ := fun r => perVc 𝔇 (TrivChains.push (T rs r) Z) with hPdef
  set Fd : ℝ → ℂ := fun r => g r - 2 * Real.pi * Complex.I * P r with hFd
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- the local analytic comparison
  have hloc : ∀ r₀ ∈ Ioo 0 b', ∃ D : ℂ → ℂ, ∃ ε > 0,
      AnalyticOnNhd ℂ D (ball (r₀ : ℂ) ε) ∧ ∀ᶠ r in 𝓝 r₀, (Fd r = 0 ↔ D (r : ℂ) = 0) := by
    intro r₀ hr₀
    set s₁ : ℂ := (r₀ : ℂ) with hs₁
    obtain ⟨a0, ⟨c0, hc0⟩, hg0⟩ := hgerm r₀ hr₀
    have hr₀b := hbb r₀ hr₀
    have hWrel : RelCycC 𝔇.q (TrivChains.push (T rs r₀) Z) (𝔇.F s₁) (𝔇.D ∩ 𝔇.F s₁) :=
      hZ.push inter_subset_right (hTc.comp (continuous_const.prodMk
        continuous_id).continuousOn fun y hy => ⟨hr₀b, hy⟩) (fun y hy => (hTp' y hy r₀ hr₀b).1)
        fun y hy => ⟨(hTp' y hy.2 r₀ hr₀b).2 hy.1, (hTp' y hy.2 r₀ hr₀b).1⟩
    have hWsa : ∀ c ∈ (TrivChains.push (T rs r₀) Z).support, SA Uℝ c := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
      have := hZsa c hc
      show SA Uℝ fun x => T rs r₀ (c x)
      sadef
    have hWf : BdryInFaces 𝔇 𝔇.q (TrivChains.push (T rs r₀) Z) :=
      bdryInFaces_push (fun c hc x hx => (hZ.supp c hc).2 x hx)
        (fun y hy j ε hε hj => ((hTp y hy).2 r₀ hr₀b).2.2 j ε hε hj) hZf
    obtain ⟨W', hW', hW'r, hWW'⟩ := hS s₁ (hclean r₀ hr₀).1 _ hWrel hWsa hWf
    obtain ⟨ρ, hρ, K, I, -, -, hW'K, δ, hδ, hstep⟩ :=
      hlocal hr₀ hW' hW'r hWW'.toHomCS isCompact_empty (empty_subset _)
    set Fam := famOfChain I hρ W' hW' hW'r hW'K with hFam
    set D : ℂ → ℂ := fun u => 2 * Real.pi * Complex.I * 𝔇.fibPer c0 u -
      2 * Real.pi * Complex.I * 𝔇.fibPer Fam u with hD
    have hs₁F : s₁ ∉ E_F := (hclean r₀ hr₀).2.2.1
    have hA1 := analyticAt_of_afib hB hs₁F (⟨c0, EventuallyEq.rfl⟩ : 𝔇.Afib s₁ _)
    have hA2 := analyticAt_of_afib hB hs₁F (⟨Fam, EventuallyEq.rfl⟩ : 𝔇.Afib s₁ _)
    obtain ⟨ε, hε, hDan⟩ := (hA1.sub hA2).exists_ball_analyticOnNhd
    refine ⟨D, ε, hε, hDan, ?_⟩
    have htinv := Complex.continuous_ofReal.tendsto r₀
    have hev1 : ∀ᶠ r : ℝ in 𝓝 r₀, g r = a0 (r : ℂ) := by
      have := (Complex.continuous_ofReal.tendsto r₀).eventually hg0
      filter_upwards [this] with r hr; exact hr
    have hev2 : ∀ᶠ r : ℝ in 𝓝 r₀, a0 (r : ℂ) =
        2 * Real.pi * Complex.I * 𝔇.fibPer c0 (r : ℂ) := htinv.eventually hc0
    have hev3 : ∀ᶠ r : ℝ in 𝓝 r₀, |r - r₀| < δ := by
      have : ∀ᶠ r : ℝ in 𝓝 r₀, dist r r₀ < δ := Metric.ball_mem_nhds r₀ hδ
      filter_upwards [this] with r hr; rwa [Real.dist_eq] at hr
    have hev4 : ∀ᶠ r : ℝ in 𝓝 r₀, ((∀ j, ∀ x ∈ cube 𝔇.q,
        gradSq 𝔇 (Fam.Ψ j (r : ℂ) x) ≠ 0) →
        𝔇.fibPer Fam (r : ℂ) = fibPerC 𝔇 (Fam.cyc (r : ℂ))) :=
      htinv.eventually (fibPer_eq_fibPerC 𝔇 Fam)
    have hev5 : ∀ᶠ r : ℝ in 𝓝 r₀, r ∈ Ioo 0 b' := isOpen_Ioo.mem_nhds hr₀
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with r h1 h2 h3 h4 h5
    obtain ⟨-, hrball, hPr⟩ := hstep r h3
    have hgr : ∀ j, ∀ x ∈ cube 𝔇.q, gradSq 𝔇 (Fam.Ψ j (r : ℂ) x) ≠ 0 := fun j x hx => by
      have hc := (W'.support.equivFin.symm j).2
      have hy := (hW' _ hc).2 x hx
      have hm := iso_mapsF I hρ hrball (mem_ball_self hρ) (hW'K _ hc x hx) hy
      rw [add_sub_cancel] at hm
      show gradSq 𝔇 (I.φ (r : ℂ) ((W'.support.equivFin.symm j : Cub 𝔇.q 𝔇.N) x)) ≠ 0
      exact gradSq_ne_zero_of 𝔇 hm.1 (by rw [hm.2]; exact (hclean r h5).2.2.2)
    have hPF : P r = 𝔇.fibPer Fam (r : ℂ) := by
      rw [h4 hgr, famOfChain_cyc]; exact hPr
    have hFdr : Fd r = D (r : ℂ) := by
      simp only [hFd, hD, h1, h2, hPF]
    rw [hFdr]
  -- the base point
  have hbase : ∀ᶠ r in 𝓝 rs, Fd r = 0 := by
    have hZs : HomCS 𝔇 (𝔇.F ss) (𝔇.D ∩ 𝔇.F ss) (TrivChains.push (T rs rs) Z) (cs.cyc ss) :=
      (homCF_push_of_eqOn hZ hZf inter_subset_right fun y hy => (hTp y hy).1).transS hZW
    -- the sweep of the base family
    obtain ⟨δc₀, hδc₀, hgood₀⟩ := Metric.eventually_nhds_iff_ball.1 (cs.mem.and cs.cycle)
    set δc := δc₀ / 2 with hδc
    set K₁ : Set (Fin 𝔇.N → ℂ) := ⋃ j, (fun p : ℂ × (Fin 𝔇.q → ℝ) => cs.Ψ j p.1 p.2) ''
      (closedBall ss δc ×ˢ cube 𝔇.q) with hK₁
    have hK₁c : IsCompact K₁ := isCompact_iUnion fun j =>
      ((isCompact_closedBall ss δc).prod isCompact_Icc).image (cs.smooth j).continuous
    have hcb : ∀ u ∈ closedBall ss δc, u ∈ ball ss δc₀ := fun u hu => by
      rw [mem_closedBall] at hu; rw [mem_ball]; linarith
    have hK₁Y : K₁ ⊆ 𝔇.Y := by
      intro y hy
      obtain ⟨j, ⟨u, x⟩, ⟨hu, hx⟩, rfl⟩ := mem_iUnion.1 hy
      exact ((hgood₀ u (hcb u hu)).1 j x hx).1
    obtain ⟨ρ, hρ, K, I, -, hK₁K, hW0K, δ, hδ, hstep⟩ := hlocal hrs hW0 hW0r hZs hK₁c hK₁Y
    have hKmem : ∀ u ∈ closedBall ss δc, ∀ j, ∀ x ∈ cube 𝔇.q, cs.Ψ j u x ∈ K :=
      fun u hu j x hx => hK₁K (mem_iUnion.2 ⟨j, (u, x), ⟨hu, hx⟩, rfl⟩)
    set δ' := min δc (ρ / 2) with hδ'
    have hδ'p : 0 < δ' := lt_min (by positivity) (half_pos hρ)
    have hδ'r : δ' + dist ss ss < ρ := by
      rw [dist_self, add_zero]; exact (min_le_right _ _).trans_lt (half_lt_self hρ)
    have hgood : ∀ u ∈ ball ss δ', (∀ j, ∀ x ∈ cube 𝔇.q, cs.Ψ j u x ∈ 𝔇.F u ∧ cs.Ψ j u x ∈ K) ∧
        RelCycle 𝔇.q (∑ j, cs.coef j • Finsupp.single (cs.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u) := by
      intro u hu
      have hu' : u ∈ closedBall ss δc :=
        ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hu)
      exact ⟨fun j x hx => ⟨(hgood₀ u (hcb u hu')).1 j x hx, hKmem u hu' j x hx⟩,
        (hgood₀ u (hcb u hu')).2⟩
    have hKs : ∀ j, ∀ x ∈ cube 𝔇.q, cs.Ψ j ss x ∈ K := fun j x hx =>
      hKmem ss (mem_closedBall_self (by positivity)) j x hx
    have htinv := Complex.continuous_ofReal.tendsto rs
    have hev1 : ∀ᶠ r : ℝ in 𝓝 rs, g r = as (r : ℂ) := by
      have := (Complex.continuous_ofReal.tendsto rs).eventually hgs
      filter_upwards [this] with r hr; exact hr
    have hev2 : ∀ᶠ r : ℝ in 𝓝 rs, as (r : ℂ) =
        2 * Real.pi * Complex.I * 𝔇.fibPer cs (r : ℂ) := htinv.eventually hcs
    have hev3 : ∀ᶠ r : ℝ in 𝓝 rs, |r - rs| < δ := by
      have : ∀ᶠ r : ℝ in 𝓝 rs, dist r rs < δ := Metric.ball_mem_nhds rs hδ
      filter_upwards [this] with r hr; rwa [Real.dist_eq] at hr
    have hev4 : ∀ᶠ r : ℝ in 𝓝 rs, (r : ℂ) ∈ ball ss (δ' / 2) :=
      htinv.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ'p)))
    have hev5 : ∀ᶠ r : ℝ in 𝓝 rs, r ∈ Ioo 0 b' := isOpen_Ioo.mem_nhds hrs
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with r h1 h2 h3 h4 h5
    obtain ⟨-, hrball, hPr⟩ := hstep r h3
    have htr := FibLoc.fibPer_eq_trPer I cs (mem_ball_self hρ) hδ'p hδ'r hgood h4
    have hgr : ∀ j, ∀ x ∈ cube 𝔇.q, gradSq 𝔇 (I.φ (r : ℂ) (cs.Ψ j ss x)) ≠ 0 :=
      fun j x hx => by
        have hm := iso_mapsF I hρ hrball (mem_ball_self hρ) (hKs j x hx)
          (cs.mem.self_of_nhds j x hx)
        rw [add_sub_cancel] at hm
        exact gradSq_ne_zero_of 𝔇 hm.1 (by rw [hm.2]; exact (hclean r h5).2.2.2)
    have hte := trPer_eq_fibPerC I hρ cs hKs hrball hgr
    simp only [hFd, hPdef]
    rw [h1, h2, htr, hte, ← hPr]; ring
  -- conclusion
  have hall := connect_identity0 Fd hloc hrs hbase
  set e := Z.support.equivFin with he
  refine ⟨Z.support.card, fun j => Z (e.symm j),
    fun j r => T rs r ∘ (e.symm j : Cub 𝔇.q 𝔇.N), fun j => ?_, ?_⟩
  · have hc := hZsa _ (e.symm j).2
    show SA kp fun z : ℝ × (Fin 𝔇.q → ℝ) => T (rq : ℝ) z.1 ((e.symm j : Cub 𝔇.q 𝔇.N) z.2)
    sadef
  filter_upwards [Ioo_mem_nhdsGT hb'] with r hr
  have hrb := hbb r hr
  have hcj : ∀ j, ∀ x ∈ cube 𝔇.q, (e.symm j : Cub 𝔇.q 𝔇.N) x ∈ 𝔇.F ss := fun j x hx =>
    (hZ.supp _ (e.symm j).2).2 x hx
  refine ⟨fun j => ?_, fun j x hx => ?_, ?_⟩
  · exact (hTc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
      ⟨hrb, hy⟩).comp (hZ.supp _ (e.symm j).2).1 (hcj j)
  · simp only [Function.comp_apply]
    have hm := (hTp' _ (hcj j x hx) r hrb).1
    exact ⟨ExplLift.dJ_ne_of_mem_Y 𝔇 hm.1,
      gradSq_ne_zero_of 𝔇 hm.1 (by rw [hm.2]; exact (hclean r hr).2.2.2)⟩
  · have h0 := hall r hr
    simp only [hFd, sub_eq_zero] at h0
    rw [h0]; congr 1; exact perVc_push_enum 𝔇 (T rs r) Z


/-- **`RayCubeHyp0`, unconditionally.** -/
theorem rayCubeHyp0 (𝔇 : CubeDatum) [𝔇.CoeffK kp] : RayCubeHyp0K kp 𝔇 :=
  rayCubeHyp0_of_compS 𝔇 (chainCompHypS_of_core 𝔇 (coreHyp 𝔇) (triHypS 𝔇))

end SemialgMoments.ArithVar.VarN.RayTop
