module

public import SemialgMoments.Families.FormSusp

/-!
# Lemma transportlemma for the complement pair

* `mapC`: the class `ι_{s*}η ∈ H_q(F'_s, F'_s ∩ D')` of the suspension attached to a class
  `η ∈ H_q(Y ∖ F_s, D ∖ F_s)` (`mapC_spec`: computed from any representative and any admissible
  smoothing parameter).
* **`isTransportF_mapC`**: a transported family of the complement pairs gives a transported family
  of fibre pairs of the suspension.
* **`transportlemma_comp`** (variation.tex, Lemma `transportlemma`, complement pair).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair FormSA RayTop TrivChains TrivHyp CubeDatum HomTransport
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

/-! ## Relative boundaries from homotopies -/

section htpy

variable {𝔈 : CubeDatum} {q : ℕ}

theorem sub_mem_BRelF_htpy {s : ℂ} {X : Chain q 𝔈.N} {S T : Set (Fin 𝔈.N → ℂ)}
    (hX : SuppIn X S) (hXT : RelCycle q X T) {H : ℝ → (Fin 𝔈.N → ℂ) → (Fin 𝔈.N → ℂ)}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔈.N → ℂ) => H p.1 p.2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ 𝔈.F s)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ 𝔈.D ∩ 𝔈.F s) :
    TrivChains.push (H 0) X - TrivChains.push (H 1) X ∈ BRelF 𝔈 q s := by
  cases q with
  | zero =>
    exact ⟨prism H X, 0, suppIn_prism hX hH hS, HomTransport.suppIn_zero' _, by
      rw [RayTop.bdry_prism0, add_zero]⟩
  | succ p =>
    exact ⟨prism H X, prism H (bdry X), suppIn_prism hX hH hS, suppIn_prism hXT hH hT, by
      rw [TrivChains.bdry_prism]; abel⟩

theorem sub_mem_BRelF_eqOn {s : ℂ} {X : Chain q 𝔈.N} {S T : Set (Fin 𝔈.N → ℂ)}
    (hX : SuppIn X S) (hXT : RelCycle q X T) (hTS : T ⊆ S)
    {f g : (Fin 𝔈.N → ℂ) → (Fin 𝔈.N → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hfg : ∀ y ∈ S, f y = g y)
    (hS : ∀ y ∈ S, f y ∈ 𝔈.F s) (hT : ∀ y ∈ T, f y ∈ 𝔈.D ∩ 𝔈.F s) :
    TrivChains.push f X - TrivChains.push g X ∈ BRelF 𝔈 q s := by
  set H : ℝ → (Fin 𝔈.N → ℂ) → (Fin 𝔈.N → ℂ) := fun t y => (1 - t) • f y + t • g y with hHd
  have hHy : ∀ t, ∀ y ∈ S, H t y = f y := fun t y hy => by
    simp only [hHd, ← hfg y hy]; rw [← add_smul, sub_add_cancel, one_smul]
  have h0 : H 0 = f := funext fun y => by simp [hHd]
  have h1 : H 1 = g := funext fun y => by simp [hHd]
  have hH : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔈.N → ℂ) => H p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul (hg.comp contDiff_snd))
  have := sub_mem_BRelF_htpy hX hXT hH (fun t _ y hy => by rw [hHy t y hy]; exact hS y hy)
    (fun t _ y hy => by rw [hHy t y (hTS hy)]; exact hT y hy)
  rwa [h0, h1] at this

theorem clsF_eq_of_sub {s : ℂ} {Z Z' : Chain q 𝔈.N} {h : Z ∈ CRelF 𝔈 q s}
    {h' : Z' ∈ CRelF 𝔈 q s} (hd : Z - Z' ∈ BRelF 𝔈 q s) : clsF Z h = clsF Z' h' := by
  refine (QuotientAddGroup.eq).2 ?_
  rw [AddSubgroup.mem_addSubgroupOf]
  have := neg_mem hd
  rw [neg_sub, sub_eq_neg_add] at this
  exact this

end htpy

/-! ## Margins -/

variable {𝔇 : CubeDatum} {q : ℕ}

/-- `U` stays at distance at least `δ` from `s` on the cubes of `Z`. -/
def Margin (Z : Chain q 𝔇.N) (s : ℂ) (δ : ℝ) : Prop :=
  ∀ c ∈ Z.support, ∀ x ∈ cube q, δ ≤ ‖s - eval (c x) 𝔇.U‖

theorem Margin.mono {Z : Chain q 𝔇.N} {s : ℂ} {δ δ' : ℝ} (h : Margin Z s δ) (hδ : δ' ≤ δ) :
    Margin Z s δ' := fun c hc x hx => hδ.trans (h c hc x hx)

theorem exists_margin {Z : Chain q 𝔇.N} {s : ℂ} (hZ : SuppIn Z (YF 𝔇 s)) :
    ∃ δ > 0, Margin Z s δ := by
  have hK := isCompact_chainImg (suppInC_of_suppIn hZ)
  rcases (chainImg Z).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun c hc x hx => ?_⟩
    have := mem_chainImg hc hx
    rw [he] at this
    exact this.elim
  · have hcont : ContinuousOn (fun y => ‖s - eval y 𝔇.U‖) (chainImg Z) :=
      (continuous_const.sub (contDiff_evalR 𝔇.U).continuous).norm.continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hcont
    have hy₀Y := chainImg_sub (suppInC_of_suppIn hZ) hy₀
    exact ⟨‖s - eval y₀ 𝔇.U‖, norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy₀Y.2)),
      fun c hc x hx => isMinOn_iff.1 hmin _ (mem_chainImg hc hx)⟩

variable {c₀ : ℕ} {hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀}

theorem pushX_suppIn_F {s : ℂ} {Z : Chain q 𝔇.N} (hZ : SuppIn Z (YF 𝔇 s)) {δ : ℝ}
    (hδ : 0 < δ) (hm : Margin Z s δ) :
    SuppIn (pushX (ιd 𝔇 c₀ s δ) Z) ((𝔇.susp c₀ hc₀).F s) :=
  suppIn_pushX (S := YF 𝔇 s ∩ {y | δ ≤ ‖s - eval y 𝔇.U‖})
    (fun c hc => ⟨(hZ c hc).1, fun x hx => ⟨(hZ c hc).2 x hx, hm c hc x hx⟩⟩)
    (contDiff_ιd c₀ s δ) fun y hy => ιd_mem_F hδ hy.1.1 hy.2

theorem pushX_suppIn_DF {s : ℂ} {Z : Chain q 𝔇.N} (hZ : SuppIn Z (DF 𝔇 s)) {δ : ℝ}
    (hδ : 0 < δ) (hm : Margin Z s δ) :
    SuppIn (pushX (ιd 𝔇 c₀ s δ) Z) ((𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s) :=
  suppIn_pushX (S := DF 𝔇 s ∩ {y | δ ≤ ‖s - eval y 𝔇.U‖})
    (fun c hc => ⟨(hZ c hc).1, fun x hx => ⟨(hZ c hc).2 x hx, hm c hc x hx⟩⟩)
    (contDiff_ιd c₀ s δ) fun y hy => ιd_mem_DF hδ hy.1.1 hy.2

theorem pushX_mem_CRelF {s : ℂ} {Z : Chain q 𝔇.N} (hZ : Z ∈ CRelC 𝔇 q s) {δ : ℝ}
    (hδ : 0 < δ) (hm : Margin Z s δ) :
    pushX (ιd 𝔇 c₀ s δ) Z ∈ CRelF (𝔇.susp c₀ hc₀) q s :=
  ⟨pushX_suppIn_F hZ.1 hδ hm, relCycle_pushX (K := {y | δ ≤ ‖s - eval y 𝔇.U‖}) hm hZ.2
    (contDiff_ιd c₀ s δ) fun y hy => ιd_mem_DF hδ hy.1.1 hy.2⟩

/-- Changing the smoothing parameter does not change the class. -/
theorem sub_mem_BRelF_δ {s : ℂ} {Z : Chain q 𝔇.N} (hZ : Z ∈ CRelC 𝔇 q s) {δ δ' : ℝ}
    (hδ' : 0 < δ') (hδδ : δ' ≤ δ) (hm : Margin Z s δ) :
    pushX (ιd 𝔇 c₀ s δ) Z - pushX (ιd 𝔇 c₀ s δ') Z ∈ BRelF (𝔇.susp c₀ hc₀) q s := by
  have hδ : 0 < δ := hδ'.trans_le hδδ
  set X := pushX (ιd 𝔇 c₀ s δ) Z with hXd
  set M : Set (Fin 𝔇.N' → ℂ) := {y' | δ ≤ ‖s - eval (prR 𝔇 y') 𝔇.U‖} with hMd
  have hXS : SuppIn X ((𝔇.susp c₀ hc₀).F s ∩ M) :=
    suppIn_pushX (S := YF 𝔇 s ∩ {y | δ ≤ ‖s - eval y 𝔇.U‖})
      (fun c hc => ⟨(hZ.1 c hc).1, fun x hx => ⟨(hZ.1 c hc).2 x hx, hm c hc x hx⟩⟩)
      (contDiff_ιd c₀ s δ) fun y hy => ⟨ιd_mem_F hδ hy.1.1 hy.2, by
        show δ ≤ ‖s - eval (prR 𝔇 (ιd 𝔇 c₀ s δ y)) 𝔇.U‖
        rw [prR_ιd]; exact hy.2⟩
  have hXT : RelCycle q X ((𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s ∩ M) :=
    relCycle_pushX (K := {y | δ ≤ ‖s - eval y 𝔇.U‖}) hm hZ.2 (contDiff_ιd c₀ s δ)
      fun y hy => ⟨ιd_mem_DF hδ hy.1.1 hy.2, by
        show δ ≤ ‖s - eval (prR 𝔇 (ιd 𝔇 c₀ s δ y)) 𝔇.U‖
        rw [prR_ιd]; exact hy.2⟩
  have h := sub_mem_BRelF_eqOn (𝔈 := 𝔇.susp c₀ hc₀) (s := s) hXS hXT (by intro y hy; exact ⟨hy.1.2, hy.2⟩)
    (f := id) (g := ιd 𝔇 c₀ s δ' ∘ prR 𝔇) contDiff_id
    ((contDiff_ιd c₀ s δ').comp (prR 𝔇).contDiff)
    (fun y' hy' => (ιd_prR hδ' hy'.1 (hδδ.trans hy'.2)).symm) (fun y' hy' => hy'.1)
    (fun y' hy' => hy'.1)
  rw [push_eq_pushX, push_eq_pushX, pushX_id, hXd, pushX_comp, Function.comp_assoc,
    prR_comp_ιd] at h
  exact h

variable (c₀ hc₀) in
/-- **The class of the suspension attached to a class of the complement pair**: represent `η` by
`Z` and push by `ι_s`. -/
def mapC {s : ℂ} (κ : LamC 𝔇 q s) : LamF (𝔇.susp c₀ hc₀) q s := by
  classical
  exact if h : ∃ p : Chain q 𝔇.N × ℝ, ∃ hp : p.1 ∈ CRelC 𝔇 q s, κ = clsC p.1 hp ∧ 0 < p.2 ∧
      Margin p.1 s p.2 then
    clsF (pushX (ιd 𝔇 c₀ s h.choose.2) h.choose.1)
      (pushX_mem_CRelF h.choose_spec.choose h.choose_spec.choose_spec.2.1
        h.choose_spec.choose_spec.2.2)
  else 0

theorem mapC_spec {s : ℂ} {κ : LamC 𝔇 q s} {Z : Chain q 𝔇.N} (hZ : Z ∈ CRelC 𝔇 q s)
    (hκ : κ = clsC Z hZ) {δ : ℝ} (hδ : 0 < δ) (hm : Margin Z s δ) :
    mapC c₀ hc₀ κ = clsF (pushX (ιd 𝔇 c₀ s δ) Z) (pushX_mem_CRelF hZ hδ hm) := by
  have hex : ∃ p : Chain q 𝔇.N × ℝ, ∃ hp : p.1 ∈ CRelC 𝔇 q s, κ = clsC p.1 hp ∧ 0 < p.2 ∧
      Margin p.1 s p.2 := ⟨(Z, δ), hZ, hκ, hδ, hm⟩
  rw [mapC, dite_eq_left hex]
  obtain ⟨hp, hκp, hδp, hmp⟩ := hex.choose_spec
  set Z₁ := hex.choose.1
  set δ₁ := hex.choose.2
  apply clsF_eq_of_sub
  have hB : Z - Z₁ ∈ BRelC 𝔇 q s := sub_mem_BRelC_of_clsC_eq (hκp.symm.trans hκ)
  obtain ⟨e, d, he, hd, hed⟩ := hB
  obtain ⟨δe, hδe, hme⟩ := exists_margin he
  obtain ⟨δd, hδd, hmd⟩ := exists_margin (Z := d)
    (fun c hc => ⟨(hd c hc).1, fun x hx => DF_sub_YF ((hd c hc).2 x hx)⟩)
  set δ₃ := min (min δ δ₁) (min δe δd) with hδ₃
  have hδ₃0 : 0 < δ₃ := lt_min (lt_min hδ hδp) (lt_min hδe hδd)
  have k1 := sub_mem_BRelF_δ (hc₀ := hc₀) hp hδ₃0
    ((min_le_left _ _).trans (min_le_right _ _)) hmp
  have k3 := sub_mem_BRelF_δ (hc₀ := hc₀) hZ hδ₃0
    ((min_le_left _ _).trans (min_le_left _ _)) hm
  have k2 : pushX (ιd 𝔇 c₀ s δ₃) Z - pushX (ιd 𝔇 c₀ s δ₃) Z₁ ∈ BRelF (𝔇.susp c₀ hc₀) q s := by
    rw [← map_sub, hed, map_add, pushX_bdry]
    exact ⟨_, _, pushX_suppIn_F he hδ₃0 (hme.mono ((min_le_right _ _).trans (min_le_left _ _))),
      pushX_suppIn_DF hd hδ₃0 (hmd.mono ((min_le_right _ _).trans (min_le_right _ _))), rfl⟩
  have := sub_mem (sub_mem k1 k2) k3
  convert this using 1
  abel

/-! ## Transport -/

theorem norm_sub_three_le (a b c : ℂ) : ‖a‖ - ‖b‖ - ‖c‖ ≤ ‖a + b - c‖ := by
  have h : ‖a + b - c + -b + c‖ ≤ ‖a + b - c‖ + ‖-b‖ + ‖c‖ := norm_add₃_le
  rw [show a + b - c + -b + c = a by ring, norm_neg] at h
  linarith

/-- **A transported family of the complement pairs gives a transported family of fibre pairs of
the suspension.** -/
theorem isTransportF_mapC {sr : ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (hsr : ContinuousOn sr J)
    {E_L : Set ℂ} (hLT : ∀ s₀ ∉ E_L, ∃ ρ > 0, LTF (𝔇.susp c₀ hc₀) s₀ ρ)
    (hE : ∀ r ∈ J, sr r ∉ E_L ∧ sr r - c₀ ≠ 0 ∧ sr r - c₀ ≠ 1)
    {κ : ∀ r, LamC 𝔇 q (sr r)} (hκ : IsTransportC 𝔇 sr J κ) :
    IsTransportF (𝔇.susp c₀ hc₀) sr J (fun r => mapC c₀ hc₀ (κ r)) := by
  intro r₀ hr₀
  set s₀ := sr r₀ with hs₀
  obtain ⟨Z, hZ⟩ := hκ r₀ hr₀
  obtain ⟨hZ₀, hκ₀⟩ := hZ.self_of_nhds hr₀
  obtain ⟨δ₀, hδ₀, hm₀⟩ := exists_margin hZ₀.1
  set X := pushX (ιd 𝔇 c₀ s₀ δ₀) Z with hXd
  have hX : X ∈ CRelF (𝔇.susp c₀ hc₀) q s₀ := pushX_mem_CRelF hZ₀ hδ₀ hm₀
  set K₀ := chainImg X with hK₀d
  have hK₀ : IsCompact K₀ := isCompact_chainImg (suppInC_of_suppIn hX.1)
  have hK₀F : K₀ ⊆ (𝔇.susp c₀ hc₀).F s₀ := chainImg_sub (suppInC_of_suppIn hX.1)
  obtain ⟨ρ, hρ, hLTF⟩ := hLT s₀ (hE r₀ hr₀).1
  obtain ⟨I, hIf⟩ := hLTF K₀ hK₀ fun y hy => (hK₀F hy).1
  have hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K₀ := fun c hc x hx => mem_chainImg hc hx
  -- the margin on `K₀`
  have hK₀m : ∀ y' ∈ K₀, δ₀ ≤ ‖s₀ - eval (prR 𝔇 y') 𝔇.U‖ := by
    intro y' hy'
    simp only [hK₀d, chainImg, mem_iUnion, mem_image] at hy'
    obtain ⟨c', hc', x, hx, rfl⟩ := hy'
    obtain ⟨c, hc, rfl⟩ := mem_support_pushX hc'
    simp only [Function.comp_apply, prR_ιd]
    exact hm₀ c hc x hx
  -- uniform continuity of `U ∘ π ∘ φ`
  set m : ℂ → (Fin 𝔇.N' → ℂ) → ℂ := fun u y' => eval (prR 𝔇 (I.φ u y')) 𝔇.U with hmd
  have hmc : Continuous fun p : ℂ × (Fin 𝔇.N' → ℂ) => m p.1 p.2 :=
    (contDiff_evalR 𝔇.U).continuous.comp ((prR 𝔇).continuous.comp I.smooth.continuous)
  have hunif : ∀ᶠ u in 𝓝 s₀, ∀ y' ∈ K₀, ‖m u y' - m s₀ y'‖ < δ₀ / 4 := by
    refine hK₀.eventually_forall_of_forall_eventually fun y' _ => ?_
    have ht : Tendsto (fun p : ℂ × (Fin 𝔇.N' → ℂ) => m p.1 p.2) (𝓝 (s₀, y'))
        (𝓝 (m s₀ y')) := hmc.tendsto _
    have h2 := ht (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ₀ / 8))
    have hc2 : Tendsto (fun p : ℂ × (Fin 𝔇.N' → ℂ) => m s₀ p.2) (𝓝 (s₀, y'))
        (𝓝 (m s₀ y')) :=
      ((hmc.comp (continuous_const.prodMk continuous_id)).tendsto y').comp
        (continuous_snd.tendsto _)
    have h3 := hc2 (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ₀ / 8))
    filter_upwards [h2, h3] with p hp hp3
    have hp' : dist (m p.1 p.2) (m s₀ y') < δ₀ / 8 := hp
    have hp3' : dist (m s₀ p.2) (m s₀ y') < δ₀ / 8 := hp3
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (m p.1 p.2) (m s₀ p.2) (m s₀ y')]
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff.1 hunif
  -- avoidance of `c₀`, `c₀ + 1`
  set θ := min ‖s₀ - c₀‖ ‖s₀ - c₀ - 1‖ with hθd
  have hθ : 0 < θ := lt_min (norm_pos_iff.2 (hE r₀ hr₀).2.1)
    (norm_pos_iff.2 (sub_ne_zero.2 (hE r₀ hr₀).2.2))
  set η' := min (min η ρ) (min (δ₀ / 4) θ) with hη'd
  have hη' : 0 < η' := lt_min (lt_min hη hρ) (lt_min (by positivity) hθ)
  have hball : ∀ u ∈ ball s₀ η', u ∈ ball s₀ ρ ∧ (u - c₀ ≠ 0 ∧ u - c₀ ≠ 1) ∧
      ∀ y' ∈ K₀, ‖m u y' - m s₀ y'‖ < δ₀ / 4 := by
    intro u hu
    have hu' : ‖u - s₀‖ < η' := by rwa [mem_ball, dist_eq_norm] at hu
    have h1 : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η' ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
    have h4 : η' ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, ⟨fun h0 => ?_, fun h1' => ?_⟩,
      hηu (by rw [dist_eq_norm]; linarith)⟩
    · have : ‖s₀ - c₀‖ ≤ ‖u - s₀‖ := by
        rw [show s₀ - (c₀ : ℂ) = -(u - s₀) + (u - c₀) by ring, h0, add_zero, norm_neg]
      linarith [min_le_left ‖s₀ - c₀‖ ‖s₀ - c₀ - 1‖]
    · have : ‖s₀ - c₀ - 1‖ ≤ ‖u - s₀‖ := by
        rw [show s₀ - (c₀ : ℂ) - 1 = -(u - s₀) + (u - c₀ - 1) by ring, h1', sub_self, add_zero,
          norm_neg]
      linarith [min_le_right ‖s₀ - c₀‖ ‖s₀ - c₀ - 1‖]
  have hsrc : ∀ᶠ r in 𝓝 r₀, sr r ∈ ball s₀ η' :=
    (hsr.continuousAt (hJ.mem_nhds hr₀)).preimage_mem_nhds (ball_mem_nhds _ hη')
  refine ⟨ρ, hρ, K₀, I, hIf, X, hX, hXK, mapC_spec hZ₀ hκ₀ hδ₀ hm₀, ?_⟩
  filter_upwards [hZ, hsrc] with r hr hrb hrJ
  obtain ⟨hZr, hκr⟩ := hr hrJ
  set s := sr r with hsd
  have hsb := hball s hrb
  have hss₀ : ‖s - s₀‖ < δ₀ / 4 := by
    have : ‖s - s₀‖ < η' := by rwa [mem_ball, dist_eq_norm] at hrb
    have h4 : η' ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨hsb.1, mem_CRelF_push I hρ hsb.1 hX hXK, ?_⟩
  have hmZ : Margin Z s (δ₀ / 2) := fun c hc x hx => by
    have h1 := hm₀ c hc x hx
    have h2 := norm_sub_three_le (s₀ - eval (c x) 𝔇.U) (s - s₀) 0
    rw [show s₀ - eval (c x) 𝔇.U + (s - s₀) - 0 = s - eval (c x) 𝔇.U by ring, norm_zero] at h2
    linarith
  have hδ₂ : (0 : ℝ) < δ₀ / 2 := half_pos hδ₀
  rw [mapC_spec hZr hκr hδ₂ hmZ]
  apply clsF_eq_of_sub
  -- the margin along the segment
  have hmarg : ∀ u ∈ ball s₀ η', ∀ y' ∈ K₀, δ₀ / 2 ≤ ‖s - m u y'‖ := by
    intro u hu y' hy'
    have h0 : m s₀ y' = eval (prR 𝔇 y') 𝔇.U := by simp [hmd, I.init]
    have h1 := hK₀m y' hy'
    have h2 := (hball u hu).2.2 y' hy'
    have h3 := norm_sub_three_le (s₀ - m s₀ y') (s - s₀) (m u y' - m s₀ y')
    rw [show s₀ - m s₀ y' + (s - s₀) - (m u y' - m s₀ y') = s - m u y' by ring] at h3
    rw [← h0] at h1
    linarith
  set H : ℝ → (Fin 𝔇.N' → ℂ) → (Fin 𝔇.N' → ℂ) :=
    fun t y' => ιd 𝔇 c₀ s (δ₀ / 2) (prR 𝔇 (I.φ (seg s₀ s t) y')) with hHd
  have hH : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N' → ℂ) => H p.1 p.2 :=
    (contDiff_ιd c₀ s _).comp ((prR 𝔇).contDiff.comp (I.smooth.comp
      (((contDiff_seg s₀ s).comp contDiff_fst).prodMk contDiff_snd)))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, seg s₀ s t ∈ ball s₀ η' := fun t ht => seg_mem_ball hrb ht
  have hφF : ∀ u ∈ ball s₀ η', ∀ y' ∈ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀,
      I.φ u y' ∈ (𝔇.susp c₀ hc₀).F u := fun u hu y' hy' => by
    have := iso_mapsF I hρ (hball u hu).1 (mem_ball_self hρ) hy'.2 hy'.1
    rwa [add_sub_cancel] at this
  have hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y' ∈ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀,
      H t y' ∈ (𝔇.susp c₀ hc₀).F s := fun t ht y' hy' =>
    ιd_mem_F hδ₂ (mem_YF_of_F (hφF _ (hseg t ht) y' hy')).1 (hmarg _ (hseg t ht) y' hy'.2)
  have hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y' ∈ (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀,
      H t y' ∈ (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s := fun t ht y' hy' => by
    have hu := hseg t ht
    have hD : I.φ (seg s₀ s t) y' ∈ (𝔇.susp c₀ hc₀).D :=
      I.memD _ (hball _ hu).1 y' hy'.2 hy'.1.1
    have hDF := mem_DF_of_DF (hball _ hu).2.1 ⟨hD, hφF _ hu y' ⟨hy'.1.2, hy'.2⟩⟩
    exact ιd_mem_DF hδ₂ hDF.1 (hmarg _ hu y' hy'.2)
  have hXS : SuppIn X ((𝔇.susp c₀ hc₀).F s₀ ∩ K₀) := fun c hc =>
    ⟨(hX.1 c hc).1, fun x hx => ⟨(hX.1 c hc).2 x hx, hXK c hc x hx⟩⟩
  have hXT : RelCycle q X ((𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀) :=
    relCycle_inter hX.2 hXK
  have hA := sub_mem_BRelF_htpy (𝔈 := 𝔇.susp c₀ hc₀) hXS hXT hH hHS hHT
  have hH0 : TrivChains.push (H 0) X = pushX (ιd 𝔇 c₀ s (δ₀ / 2)) Z := by
    have : H 0 = ιd 𝔇 c₀ s (δ₀ / 2) ∘ prR 𝔇 := funext fun y' => by
      simp [hHd, seg, I.init]
    rw [this, push_eq_pushX, hXd, pushX_comp, Function.comp_assoc, prR_comp_ιd]
    rfl
  have hH1 : H 1 = fun y' => ιd 𝔇 c₀ s (δ₀ / 2) (prR 𝔇 (I.φ s y')) := funext fun y' => by
    simp [hHd, seg]
  have hH1s : ContDiff ℝ (⊤ : ℕ∞) (H 1) := by
    rw [hH1]
    exact (contDiff_ιd c₀ s _).comp ((prR 𝔇).contDiff.comp (contDiff_slice I.smooth s))
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (I.φ s) := contDiff_slice I.smooth s
  have hfg : ∀ y' ∈ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀, H 1 y' = I.φ s y' := by
    intro y' hy'
    rw [hH1]
    exact ιd_prR hδ₂ (hφF s hrb y' hy') (hmarg s hrb y' hy'.2)
  have hS1 := hHS 1 ⟨zero_le_one, le_rfl⟩
  have hT1 := hHT 1 ⟨zero_le_one, le_rfl⟩
  have hTS : (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀ ⊆ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀ :=
    fun y hy => ⟨hy.1.2, hy.2⟩
  have hB := sub_mem_BRelF_eqOn (𝔈 := 𝔇.susp c₀ hc₀) (s := s) hXS hXT hTS hH1s hgs hfg hS1 hT1
  rw [hH0] at hA
  have := add_mem hA hB
  rwa [sub_add_sub_cancel] at this

/-! ## Lemma transportlemma, complement pair -/

theorem continuousOn_rayS (a ξ : ℂ) (inv : Bool) (b : ℝ) :
    ContinuousOn (rayS a ξ inv) (Ioo 0 b) := by
  cases inv with
  | true =>
    exact continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t ht =>
      Complex.ofReal_ne_zero.2 ht.1.ne'
  | false =>
    exact continuousOn_const.add (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

variable (𝔇) in
/-- **Lemma transportlemma, complement pair**: for an algebraic cube datum there is a finite set
`E` such that along every ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ` algebraic, `ξ ≠ 0`) which avoids
`E` for `0 < r < r₀`, the integral of a family of closed forms on the complement pairs
`(Y ∖ F_{s(r)}, D ∖ F_{s(r)})`, with coefficients in `z` semialgebraic over the real algebraic
numbers, over a transported family of classes belongs to `ℐ_q`. -/
theorem transportlemma_comp (h𝔇 : 𝔇.Alg) : ∃ E : Set ℂ, E.Finite ∧
    ∀ (a ξ : ℂ), a ∈ Problem26.KZ.Qbar → ξ ∈ Problem26.KZ.Qbar → ξ ≠ 0 →
    ∀ (inv : Bool) (r₀ : ℝ), 0 < r₀ → (∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E) →
    ∀ (q : ℕ) (η : ∀ r, LamC 𝔇 q (rayS a ξ inv r)),
      IsTransportC 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η →
    ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 r₀, CompForm 𝔇 (rayS a ξ inv r) (ρ r)) →
      ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ →
      InI q (fun r => perC (ρ r) (η r)) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀ := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : Fin (𝔇.q + 1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_evalR 𝔇.U).continuous.comp 𝔇.σ_smooth.continuous).continuousOn
    refine ⟨⌈R⌉₊ + 1, fun x hx => ?_⟩
    have h1 : ‖eval (𝔇.σ x) 𝔇.U‖ ≤ R := hR x hx
    push_cast
    linarith [Nat.le_ceil R]
  obtain ⟨E₁, hE₁, hT⟩ := transportlemma_fibre (𝔇.susp c₀ hc₀) (susp_alg 𝔇 h𝔇 c₀ hc₀)
  obtain ⟨E₂, hE₂, hLT⟩ := ltf (𝔇.susp c₀ hc₀)
  refine ⟨E₁ ∪ E₂ ∪ {(c₀ : ℂ), (c₀ : ℂ) + 1}, (hE₁.union hE₂).union (Set.toFinite _), ?_⟩
  intro a ξ ha hξ hξ0 inv r₀ hr₀ hE q η hη ρ hρ hZ
  have hEr : ∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E₁ ∧ rayS a ξ inv r ∉ E₂ ∧
      rayS a ξ inv r - c₀ ≠ 0 ∧ rayS a ξ inv r - c₀ ≠ 1 := by
    intro r hr
    have h := hE r hr
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at h
    refine ⟨h.1.1, h.1.2, fun h0 => h.2.1 (sub_eq_zero.1 h0), fun h1 => h.2.2 ?_⟩
    linear_combination h1
  have hκ := isTransportF_mapC (c₀ := c₀) (hc₀ := hc₀) isOpen_Ioo (continuousOn_rayS a ξ inv r₀)
    hLT (fun r hr => (hEr r hr).2) hη
  have hmain := hT a ξ ha hξ hξ0 inv r₀ hr₀ (fun r hr => (hEr r hr).1) q _ hκ
    (fun r => pbF 𝔇 (ρ r)) (fun r hr => fibForm_pb (hEr r hr).2.2 (hρ r hr)) (zCoeffs_pb hZ)
  refine InIK.congr hmain ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  obtain ⟨Z, hZr, hηr⟩ := clsC_surj (η r)
  obtain ⟨δ, hδ, hm⟩ := exists_margin hZr.1
  rw [perC_eq (hρ r hr) hZr hηr, perF, dite_eq_left (fibForm_pb (hc₀ := hc₀) (hEr r hr).2.2 (hρ r hr)),
    mapC_spec hZr hηr hδ hm, pairF_cls, fPer_pb_pushX _ _ _ hZr.1]

end FormTransport

end SemialgMoments.ArithVar.VarN
