module

public import SemialgMoments.Families.SingTransF2
public import SemialgMoments.Families.FormSusp2

/-!
# Lemma transportlemma for the complement pair, on singular homology

* `perCS ρ η`: the integral of a closed form `ρ` on the complement pair
  `(Y ∖ F_s, D ∖ F_s)`, zero on the faces, over a class `η ∈ H_q(Y ∖ F_s, D ∖ F_s; ℤ)` of singular
  homology;
* `IsTransportCS`: near each parameter the classes `η_r` are represented by one compact continuous
  relative cycle (as in the proof of Lemma `pairing` of the manuscript);
* `mapCS`: the class of the suspension datum attached to a class of the complement pair;
* **`transportlemma_comp_sing`** (variation.tex, Lemma `transportlemma`, complement pair).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormSA FormTransport FibStokesSA
  HomTransport
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {q : ℕ}

/-! ## Push-forward between ambient spaces -/

section Cross

variable {N N' : ℕ}

theorem suppInC_pushX {Z : Chain q N} {S : Set (Fin N → ℂ)} {T : Set (Fin N' → ℂ)}
    (h : SuppInC Z S) {f : (Fin N → ℂ) → (Fin N' → ℂ)} (hf : ContinuousOn f S)
    (hfST : ∀ y ∈ S, f y ∈ T) : SuppInC (pushX f Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_pushX hc'
  exact ⟨hf.comp (h c hc).1 (h c hc).2, fun x hx => hfST _ ((h c hc).2 x hx)⟩

theorem dgC_pushX {S : Set (Fin N → ℂ)} {T : Set (Fin N' → ℂ)} {δ : Chain q N} (h : DgC S δ)
    {f : (Fin N → ℂ) → (Fin N' → ℂ)} (hf : ContinuousOn f S) (hfS : ∀ y ∈ S, f y ∈ T) :
    DgC T (pushX f δ) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_pushX hc'
  refine ⟨⟨hf.comp (h c hc).1.1 (h c hc).1.2, fun x hx => hfS _ ((h c hc).1.2 x hx)⟩, ?_⟩
  obtain ⟨j, hj⟩ := (h c hc).2
  exact ⟨j, fun x t => by simp only [Function.comp_apply, hj]⟩

theorem clS_pushX (f : (Fin N → ℂ) → (Fin N' → ℂ)) (Z : Chain q N) :
    clS (pushX f Z) = pushX f (clS Z) := by
  simp only [clS, pushX, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

theorem clS_pushX_congr {f g : (Fin N → ℂ) → (Fin N' → ℂ)} {Z : Chain q N}
    (h : ∀ c ∈ Z.support, ∀ x ∈ cube q, f (c x) = g (c x)) :
    clS (pushX f Z) = clS (pushX g Z) := by
  classical
  rw [clS_pushX, clS_pushX]
  simp only [pushX, Finsupp.mapDomain.addMonoidHom_apply]
  refine Finsupp.mapDomain_congr fun c' hc' => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc')
  funext x
  exact h c hc _ (clampR_mem_cube x)

theorem relCycC_pushX {Z : Chain q N} {S T : Set (Fin N → ℂ)} {S' T' : Set (Fin N' → ℂ)}
    (hZ : RelCycC q Z S T) (hTS : T ⊆ S) {f : (Fin N → ℂ) → (Fin N' → ℂ)}
    (hf : ContinuousOn f S) (hfS : ∀ y ∈ S, f y ∈ S') (hfT : ∀ y ∈ T, f y ∈ T') :
    RelCycC q (pushX f Z) S' T' := by
  cases q with
  | zero => exact suppInC_pushX (show SuppInC Z S from hZ) hf hfS
  | succ q =>
    exact ⟨suppInC_pushX hZ.1 hf hfS, by
      rw [← pushX_bdry]; exact suppInC_pushX hZ.2 (hf.mono hTS) hfT⟩

theorem relCycC_suppC {Z : Chain q N} {S T : Set (Fin N → ℂ)} (hZ : RelCycC q Z S T) :
    SuppInC Z S := by
  cases q with
  | zero => exact hZ
  | succ q => exact hZ.1

end Cross

theorem relS_pushX {𝔇 𝔈 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)} {S' : Set (Fin 𝔈.N → ℂ)}
    {Z Z' : Chain q 𝔇.N} (hZ : SuppInC Z S) (hZ' : SuppInC Z' S) (h : RelS S Z Z')
    {f : (Fin 𝔇.N → ℂ) → (Fin 𝔈.N → ℂ)} (hf : ContinuousOn f S) (hfS : ∀ y ∈ S, f y ∈ S')
    (hfD : ∀ y ∈ 𝔇.D ∩ S, f y ∈ 𝔈.D ∩ S') :
    RelS (𝔇 := 𝔈) S' (pushX f Z) (pushX f Z') := by
  obtain ⟨e, d, δ, he, hd, hδ, heq⟩ := relS_lift hZ hZ' h
  refine relS_of_eq (suppInC_pushX he hf hfS)
    (suppInC_pushX hd (hf.mono inter_subset_right) hfD) (dgC_pushX hδ hf hfS) ?_
  rw [clS_pushX, clS_pushX, ← map_sub, heq, map_add, map_add, pushX_bdry]

theorem relS_of_clS_eq {𝔈 : CubeDatum} {S' : Set (Fin 𝔈.N → ℂ)} {X X' : Chain q 𝔈.N}
    (h : clS X = clS X') : RelS S' X X' :=
  relS_of_eq (e := 0) (d := 0) (δ := 0) (suppInC_zero' _) (suppInC_zero' _) (dgC_zero _)
    (by rw [h, sub_self, map_zero, add_zero, add_zero])

variable {𝔇 : CubeDatum}

/-! ## The pairing on the complement pair -/

theorem SC_eq_YF (s : ℂ) : SC 𝔇 s = HomTransport.YF 𝔇 s := (HomTransport.YF_eq (𝔇 := 𝔇) s).symm

theorem suppIn_YF_of_SC {Z : Chain q 𝔇.N} {s : ℂ} (h : SuppIn Z (SC 𝔇 s)) :
    SuppIn Z (HomTransport.YF 𝔇 s) := by
  rwa [SC_eq_YF] at h

theorem suppIn_DF_of_DSC {Z : Chain q 𝔇.N} {s : ℂ} (h : SuppIn Z (𝔇.D ∩ SC 𝔇 s)) :
    SuppIn Z (HomTransport.DF 𝔇 s) := fun c hc =>
  ⟨(h c hc).1, fun x hx => ⟨((h c hc).2 x hx).1, eval_ne_of_mem_SC ((h c hc).2 x hx).2⟩⟩

/-- The pairing with a closed form on the complement pair, as a `PerFun`. -/
def perFunCF {s : ℂ} {ρ : Form q 𝔇.N} (hρ : CompForm 𝔇 s ρ) : PerFun 𝔇 (SC 𝔇 s) q ℂ where
  P := fPerHom ρ
  bdry0 e he := by
    obtain ⟨W, hW, hYW, hρs, hcl, -⟩ := hρ
    exact fPer_bdry_eq_zero_closed 𝔇.eqs ρ hW hYW (hρs.of_le (by simp)) (levelSet_YF s) hcl e
      (suppIn_YF_of_SC he)
  face0 d hd := by
    obtain ⟨W, hW, hYW, hρs, -, hz⟩ := hρ
    exact fPer_eq_zero_faces 𝔇.eqs (zc 𝔇) hW (fun y hy => hYW (DF_sub_YF hy)) hρs.continuousOn
      (levelSet_DFc s) (fun y hy => by
        obtain ⟨-, k, hk⟩ := hy.1
        exact ⟨k, hk⟩) hz d (suppIn_DF_of_DSC hd)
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
    obtain ⟨W, hW, hYW, hρs, -, -⟩ := hρ
    exact fPer_Sd fun c hc => continuousOn_fDens (hZ c hc).1 hρs.continuousOn
      fun x hx => hYW (by rw [← SC_eq_YF]; exact (hZ c hc).2 x hx)
  congr c c' _ _ _ h := by
    show fPer ρ _ = fPer ρ _
    rw [fPer_single, fPer_single, integral_fDens_congr_cube h]

open Classical in
/-- **`∫_η ρ`** for a class `η ∈ H_q(Y ∖ F_s, D ∖ F_s; ℤ)` (singular homology) and a closed form
`ρ` on the complement pair, zero on the faces; `0` when `ρ` is not such a form. -/
def perCS {s : ℂ} (ρ : Form q 𝔇.N) (η : Hs (SC 𝔇 s) 𝔇.D q) : ℂ :=
  if h : CompForm 𝔇 s ρ then pairSG (perFunCF h) sdiff_subset (retrSupply_comp 𝔇 s) η else 0

theorem perCS_cls {s : ℂ} {ρ : Form q 𝔇.N} (hρ : CompForm 𝔇 s ρ) {z : Ch q ↥(SC 𝔇 s)}
    (hz : z ∈ ZS (SC 𝔇 s) 𝔇.D q) {W : Chain q 𝔇.N} (hW : SmoothRelD 𝔇 q W (SC 𝔇 s))
    (hzW : z - ΦS (SC 𝔇 s) W ∈ relBnd (Tsub (SC 𝔇 s) 𝔇.D) q) :
    perCS ρ (clsS 𝔇.D z hz) = fPer ρ W := by
  rw [perCS, dite_eq_left hρ, pairSG_cls _ _ _ hz hW hzW]
  rfl

theorem J_smooth {S : Set (Fin 𝔇.N → ℂ)} {W : Chain q 𝔇.N} (hW : SmoothRelD 𝔇 q W S) :
    SuppIn (J W) S ∧ RelCycle q (J W) (𝔇.D ∩ S) := by
  cases q with
  | zero => exact ⟨suppIn_J (show SuppIn W S from hW), trivial⟩
  | succ p =>
    obtain ⟨hWs, d, δ, hbd, hd, -, hδd⟩ := hW
    refine ⟨suppIn_J hWs, ?_⟩
    show SuppIn (bdry (J W)) _
    rw [bdry_J, hbd, map_add, J_degen hδd, add_zero]
    exact suppIn_J hd

theorem mem_CRelC_of {s : ℂ} {W : Chain q 𝔇.N} (h : SuppIn W (SC 𝔇 s) ∧
    RelCycle q W (𝔇.D ∩ SC 𝔇 s)) : W ∈ CRelC 𝔇 q s := by
  refine ⟨suppIn_YF_of_SC h.1, ?_⟩
  cases q with
  | zero => trivial
  | succ p => exact (suppIn_DF_of_DSC (show SuppIn (bdry W) _ from h.2) :)

/-! ## Margins -/

theorem exists_margin_set {K : Set (Fin 𝔇.N → ℂ)} (hK : IsCompact K) {s : ℂ}
    (hKS : K ⊆ SC 𝔇 s) : ∃ δ > 0, ∀ y ∈ K, δ ≤ ‖s - eval y 𝔇.U‖ := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
  · have hcont : ContinuousOn (fun y => ‖s - eval y 𝔇.U‖) K :=
      (continuous_const.sub (contDiff_evalR 𝔇.U).continuous).norm.continuousOn
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hcont
    exact ⟨‖s - eval y₀ 𝔇.U‖,
      norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (eval_ne_of_mem_SC (hKS hy₀)))),
      fun y hy => isMinOn_iff.1 hmin _ hy⟩

theorem exists_marginC {Z : Chain q 𝔇.N} {s : ℂ} (hZ : SuppInC Z (SC 𝔇 s)) :
    ∃ δ > 0, Margin Z s δ := by
  obtain ⟨δ, hδ, h⟩ := exists_margin_set (isCompact_chainImg hZ) (chainImg_sub hZ)
  exact ⟨δ, hδ, fun c hc x hx => h _ (mem_chainImg hc hx)⟩

/-! ## The suspension of a class of the complement pair -/

variable {c₀ : ℕ} {hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀}

include hc₀ in
theorem ιd_indep {s : ℂ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {y : Fin 𝔇.N → ℂ}
    (hy : y ∈ 𝔇.Y) (hm : δ ≤ ‖s - eval y 𝔇.U‖) (hm' : δ' ≤ ‖s - eval y 𝔇.U‖) :
    ιd 𝔇 c₀ s δ y = ιd 𝔇 c₀ s δ' y := by
  have h := ιd_prR (c₀ := c₀) (hc₀ := hc₀) hδ (ιd_mem_F (hc₀ := hc₀) hδ' hy hm')
    (by rwa [prR_ιd])
  rwa [prR_ιd] at h

theorem relCycC_ιd {s : ℂ} {W : Chain q 𝔇.N} (hW : RelCycC q W (SC 𝔇 s) (𝔇.D ∩ SC 𝔇 s))
    {δ : ℝ} (hδ : 0 < δ) (hm : Margin W s δ) :
    RelCycC q (pushX (ιd 𝔇 c₀ s δ) W) ((𝔇.susp c₀ hc₀).F s)
      ((𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s) :=
  relCycC_pushX (relCycC_inter (K := {y | δ ≤ ‖s - eval y 𝔇.U‖}) hW hm)
    (fun _ hy => hy.2) (contDiff_ιd c₀ s δ).continuous.continuousOn
    (fun _ hy => ιd_mem_F hδ hy.1.1 hy.2) (fun _ hy => ιd_mem_DF hδ hy.1 hy.2.2)

/-- Two representatives with margins give the same class of the suspension. -/
theorem relS_ιd {s : ℂ} {W W' : Chain q 𝔇.N} (hW : SuppInC W (SC 𝔇 s))
    (hW' : SuppInC W' (SC 𝔇 s)) (h : RelS (SC 𝔇 s) W W') {δ δ' : ℝ} (hδ : 0 < δ)
    (hδ' : 0 < δ') (hm : Margin W s δ) (hm' : Margin W' s δ') :
    RelS (𝔇 := 𝔇.susp c₀ hc₀) ((𝔇.susp c₀ hc₀).F s) (pushX (ιd 𝔇 c₀ s δ) W)
      (pushX (ιd 𝔇 c₀ s δ') W') := by
  obtain ⟨K, hK, hKS, hWK, hW'K, hrel⟩ := relS_local hW hW' h
  obtain ⟨δK, hδK, hmK⟩ := exists_margin_set hK hKS
  set δ₃ := min (min δ δ') δK with hδ₃d
  have hδ₃ : 0 < δ₃ := lt_min (lt_min hδ hδ') hδK
  have h3K : ∀ y ∈ K, δ₃ ≤ ‖s - eval y 𝔇.U‖ := fun y hy => (min_le_right _ _).trans (hmK y hy)
  have hinK : ∀ {V : Chain q 𝔇.N}, SuppInC V (SC 𝔇 s) → chainImg V ⊆ K →
      SuppInC V (SC 𝔇 s ∩ K) := fun hV hVK c hc =>
    ⟨(hV c hc).1, fun x hx => ⟨(hV c hc).2 x hx, hVK (mem_chainImg hc hx)⟩⟩
  have hA := relS_pushX (𝔈 := 𝔇.susp c₀ hc₀) (S' := (𝔇.susp c₀ hc₀).F s) (hinK hW hWK)
    (hinK hW' hW'K) hrel (f := ιd 𝔇 c₀ s δ₃) (contDiff_ιd c₀ s δ₃).continuous.continuousOn
    (fun y hy => ιd_mem_F hδ₃ hy.1.1 (h3K y hy.2))
    (fun y hy => ιd_mem_DF hδ₃ hy.1 (h3K y hy.2.2))
  have hB : ∀ {V : Chain q 𝔇.N} {δV : ℝ}, SuppInC V (SC 𝔇 s) → 0 < δV → Margin V s δV →
      δ₃ ≤ δV → clS (pushX (ιd 𝔇 c₀ s δV) V) = clS (pushX (ιd 𝔇 c₀ s δ₃) V) :=
    fun hV hδV hmV hle => clS_pushX_congr fun c hc x hx =>
      ιd_indep (hc₀ := hc₀) hδV hδ₃ ((hV c hc).2 x hx).1 (hmV c hc x hx) (hle.trans (hmV c hc x hx))
  exact ((relS_of_clS_eq (hB hW hδ hm ((min_le_left _ _).trans (min_le_left _ _)))).trans
    hA).trans (relS_of_clS_eq (hB hW' hδ' hm' ((min_le_left _ _).trans
      (min_le_right _ _)))).symm

variable (𝔇) in
/-- Exact continuous representatives with a margin. -/
def MarRep (s : ℂ) (η : Hs (SC 𝔇 s) 𝔇.D q) (p : Chain q 𝔇.N × ℝ) : Prop :=
  ∃ h : RelCycC q p.1 (SC 𝔇 s) (𝔇.D ∩ SC 𝔇 s),
    η = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC h)) ∧ 0 < p.2 ∧ Margin p.1 s p.2

variable (c₀ hc₀) in
open Classical in
/-- **The class of the suspension attached to a class of the complement pair**: push an exact
representative by `ι_s`. -/
def mapCS {s : ℂ} (η : Hs (SC 𝔇 s) 𝔇.D q) :
    Hs ((𝔇.susp c₀ hc₀).F s) (𝔇.susp c₀ hc₀).D q :=
  if h : ∃ p, MarRep 𝔇 s η p then
    clsS _ _ (ΦS_relD (relD_of_relCycC (relCycC_ιd (c₀ := c₀) (hc₀ := hc₀)
      h.choose_spec.choose h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2)))
  else 0

theorem mapCS_spec {s : ℂ} {η : Hs (SC 𝔇 s) 𝔇.D q} {W : Chain q 𝔇.N}
    (hW : RelCycC q W (SC 𝔇 s) (𝔇.D ∩ SC 𝔇 s))
    (hη : η = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC hW))) {δ : ℝ} (hδ : 0 < δ)
    (hm : Margin W s δ) :
    mapCS c₀ hc₀ η = clsS _ _ (ΦS_relD (relD_of_relCycC (relCycC_ιd (c₀ := c₀) (hc₀ := hc₀)
      hW hδ hm))) := by
  have hex : ∃ p, MarRep 𝔇 s η p := ⟨(W, δ), hW, hη, hδ, hm⟩
  rw [mapCS, dite_eq_left hex, relS_clsS_iff]
  obtain ⟨hp, hηp, hδp, hmp⟩ := hex.choose_spec
  have h1 : RelS (SC 𝔇 s) hex.choose.1 W := (relS_clsS_iff _ _).1 (hηp.symm.trans hη)
  exact relS_ιd (relCycC_suppC hp) (relCycC_suppC hW) h1 hδp hδ hmp hm

/-! ## Transport -/

variable (𝔇) in
/-- **A transported family of singular classes of the complement pair** along `r ↦ s(r)`,
`r ∈ J`: near each `r₀` one compact continuous relative cycle of
`(Y ∖ F_{s(r)}, D ∖ F_{s(r)})` represents the classes `η_r` (proof of Lemma `pairing`). -/
def IsTransportCS (sr : ℝ → ℂ) (J : Set ℝ) (η : ∀ r, Hs (SC 𝔇 (sr r)) 𝔇.D q) : Prop :=
  ∀ r₀ ∈ J, ∃ Z : Chain q 𝔇.N, ∀ᶠ r in 𝓝 r₀, r ∈ J →
    ∃ h : RelD 𝔇 q Z (SC 𝔇 (sr r)), η r = clsS 𝔇.D _ (ΦS_relD h)

theorem relCycC_J_cls {s : ℂ} {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z (SC 𝔇 s))
    {η : Hs (SC 𝔇 s) 𝔇.D q} (hη : η = clsS 𝔇.D _ (ΦS_relD hZ)) :
    η = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC (relCycC_J hZ))) := by
  rw [hη, relS_clsS_iff]
  exact (relS_J hZ.supp).symm

/-- **A transported family of the complement pairs gives a transported family of fibre pairs of
the suspension.** -/
theorem isTransportFS_mapCS {sr : ℝ → ℂ} {Jr : Set ℝ} (hJ : IsOpen Jr) (hsr : ContinuousOn sr Jr)
    {E_L : Set ℂ} (hLT : ∀ s₀ ∉ E_L, ∃ ρ > 0, LTF (𝔇.susp c₀ hc₀) s₀ ρ)
    (hE : ∀ r ∈ Jr, sr r ∉ E_L ∧ sr r - c₀ ≠ 0 ∧ sr r - c₀ ≠ 1)
    {κ : ∀ r, Hs (SC 𝔇 (sr r)) 𝔇.D q} (hκ : IsTransportCS 𝔇 sr Jr κ) :
    IsTransportFS (𝔇.susp c₀ hc₀) sr Jr (fun r => mapCS c₀ hc₀ (κ r)) := by
  intro r₀ hr₀
  set s₀ := sr r₀ with hs₀
  obtain ⟨Z, hZ⟩ := hκ r₀ hr₀
  obtain ⟨hZ₀, hκ₀⟩ := hZ.self_of_nhds hr₀
  have hJZ₀ := relCycC_J hZ₀
  have hJκ₀ := relCycC_J_cls hZ₀ hκ₀
  obtain ⟨δ₀, hδ₀, hm₀⟩ := exists_marginC (relCycC_suppC hJZ₀)
  set X := pushX (ιd 𝔇 c₀ s₀ δ₀) (J Z) with hXd
  have hX := relCycC_ιd (c₀ := c₀) (hc₀ := hc₀) hJZ₀ hδ₀ hm₀
  set K₀ := chainImg X with hK₀d
  have hK₀ : IsCompact K₀ := isCompact_chainImg (relCycC_suppC hX)
  have hK₀F : K₀ ⊆ (𝔇.susp c₀ hc₀).F s₀ := chainImg_sub (relCycC_suppC hX)
  obtain ⟨ρ, hρ, hLTF⟩ := hLT s₀ (hE r₀ hr₀).1
  obtain ⟨I, -⟩ := hLTF K₀ hK₀ fun y hy => (hK₀F hy).1
  have hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K₀ := fun c hc x hx => mem_chainImg hc hx
  have hK₀m : ∀ y' ∈ K₀, δ₀ ≤ ‖s₀ - eval (prR 𝔇 y') 𝔇.U‖ := by
    intro y' hy'
    simp only [hK₀d, chainImg, mem_iUnion, mem_image] at hy'
    obtain ⟨c', hc', x, hx, rfl⟩ := hy'
    obtain ⟨c, hc, rfl⟩ := mem_support_pushX hc'
    simp only [Function.comp_apply, prR_ιd]
    exact hm₀ c hc x hx
  have hXFK : RelD (𝔇.susp c₀ hc₀) q X ((𝔇.susp c₀ hc₀).F s₀ ∩ K₀) :=
    relD_of_relCycC (relCycC_inter hX hXK)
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
  refine ⟨ρ, hρ, K₀, I, X, relD_of_relCycC hX, hXK, mapCS_spec hJZ₀ hJκ₀ hδ₀ hm₀, ?_⟩
  filter_upwards [hZ, hsrc] with r hr hrb hrJ
  obtain ⟨hZr, hκr⟩ := hr hrJ
  set s := sr r with hsd
  have hsb := hball s hrb
  have hss₀ : ‖s - s₀‖ < δ₀ / 4 := by
    have : ‖s - s₀‖ < η' := by rwa [mem_ball, dist_eq_norm] at hrb
    have h4 : η' ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨hsb.1, relD_isoPush I hρ hsb.1 hXFK, ?_⟩
  have hmZ : Margin (J Z) s (δ₀ / 2) := fun c hc x hx => by
    have h1 := hm₀ c hc x hx
    have h2 := norm_sub_three_le (s₀ - eval (c x) 𝔇.U) (s - s₀) 0
    rw [show s₀ - eval (c x) 𝔇.U + (s - s₀) - 0 = s - eval (c x) 𝔇.U by ring, norm_zero] at h2
    linarith
  have hδ₂ : (0 : ℝ) < δ₀ / 2 := half_pos hδ₀
  rw [mapCS_spec (relCycC_J hZr) (relCycC_J_cls hZr hκr) hδ₂ hmZ, relS_clsS_iff]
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
  have hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y' ∈ (𝔇.susp c₀ hc₀).D ∩ ((𝔇.susp c₀ hc₀).F s₀ ∩ K₀),
      H t y' ∈ (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s := fun t ht y' hy' => by
    have hu := hseg t ht
    have hD : I.φ (seg s₀ s t) y' ∈ (𝔇.susp c₀ hc₀).D :=
      I.memD _ (hball _ hu).1 y' hy'.2.2 hy'.1
    have hDF := mem_DF_of_DF (hball _ hu).2.1 ⟨hD, hφF _ hu y' hy'.2⟩
    exact ιd_mem_DF hδ₂ hDF.1 (hmarg _ hu y' hy'.2.2)
  have hA := relS_htpy (𝔇 := 𝔇.susp c₀ hc₀) hXFK hH.continuous.continuousOn hHS hHT
  have hH0 : TrivChains.push (H 0) X = pushX (ιd 𝔇 c₀ s (δ₀ / 2)) (J Z) := by
    have : H 0 = ιd 𝔇 c₀ s (δ₀ / 2) ∘ prR 𝔇 := funext fun y' => by
      simp [hHd, seg, I.init]
    rw [this, push_eq_pushX, hXd, pushX_comp, Function.comp_assoc, prR_comp_ιd]
    rfl
  have hH1 : H 1 = fun y' => ιd 𝔇 c₀ s (δ₀ / 2) (prR 𝔇 (I.φ s y')) := funext fun y' => by
    simp [hHd, seg]
  have hfg : ∀ y' ∈ (𝔇.susp c₀ hc₀).F s₀ ∩ K₀, H 1 y' = I.φ s y' := by
    intro y' hy'
    rw [hH1]
    exact ιd_prR hδ₂ (hφF s hrb y' hy') (hmarg s hrb y' hy'.2)
  have hB : RelS ((𝔇.susp c₀ hc₀).F s) (TrivChains.push (H 1) X)
      (TrivChains.push (I.φ s) X) := by
    rw [push_eq_pushX, push_eq_pushX]
    exact relS_of_clS_eq (clS_pushX_congr fun c hc x hx =>
      hfg _ ⟨((relCycC_suppC hX) c hc).2 x hx, hXK c hc x hx⟩)
  rw [hH0] at hA
  exact hA.trans hB

/-! ## Lemma transportlemma, complement pair -/

variable (𝔇) in
/-- **Lemma transportlemma, complement pair**, on singular homology: for an algebraic cube datum
there is a finite set `E` such that along every ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ`
algebraic, `ξ ≠ 0`) which avoids `E` for `0 < r < r₀`, the integral of a family of closed forms
on the complement pairs `(Y ∖ F_{s(r)}, D ∖ F_{s(r)})`, zero on the faces, with coefficients in
`z` semialgebraic over the real algebraic numbers, over a transported family of classes
`η_r ∈ H_q(Y ∖ F_{s(r)}, D ∖ F_{s(r)}; ℤ)` belongs to `ℐ_q`. -/
theorem transportlemma_comp_sing (h𝔇 : 𝔇.Alg) : ∃ E : Set ℂ, E.Finite ∧
    ∀ (a ξ : ℂ), a ∈ Problem26.KZ.Qbar → ξ ∈ Problem26.KZ.Qbar → ξ ≠ 0 →
    ∀ (inv : Bool) (r₀ : ℝ), 0 < r₀ → (∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E) →
    ∀ (q : ℕ) (η : ∀ r, Hs (SC 𝔇 (rayS a ξ inv r)) 𝔇.D q),
      IsTransportCS 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η →
    ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 r₀, CompForm 𝔇 (rayS a ξ inv r) (ρ r)) →
      ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ →
      InI q (fun r => perCS (ρ r) (η r)) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀ := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : Fin (𝔇.q + 1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_evalR 𝔇.U).continuous.comp 𝔇.σ_smooth.continuous).continuousOn
    refine ⟨⌈R⌉₊ + 1, fun x hx => ?_⟩
    have h1 : ‖eval (𝔇.σ x) 𝔇.U‖ ≤ R := hR x hx
    push_cast
    linarith [Nat.le_ceil R]
  obtain ⟨E₁, hE₁, hT⟩ := transportlemma_fibre_sing (𝔇 := 𝔇.susp c₀ hc₀) (susp_alg 𝔇 h𝔇 c₀ hc₀)
  obtain ⟨E₂, hE₂, hLT⟩ := ltf (𝔇.susp c₀ hc₀)
  obtain ⟨E₃, hE₃, hP⟩ := perFS_SA (𝔇.susp c₀ hc₀)
  refine ⟨E₁ ∪ E₂ ∪ E₃ ∪ {(c₀ : ℂ), (c₀ : ℂ) + 1},
    ((hE₁.union hE₂).union hE₃).union (Set.toFinite _), ?_⟩
  intro a ξ ha hξ hξ0 inv r₀ hr₀ hE q η hη ρ hρ hZ
  have hEr : ∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E₁ ∧ (rayS a ξ inv r ∉ E₂ ∧
      rayS a ξ inv r - c₀ ≠ 0 ∧ rayS a ξ inv r - c₀ ≠ 1) ∧ rayS a ξ inv r ∉ E₃ := by
    intro r hr
    have h := hE r hr
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at h
    refine ⟨h.1.1.1, ⟨h.1.1.2, fun h0 => h.2.1 (sub_eq_zero.1 h0), fun h1 => h.2.2 ?_⟩, h.1.2⟩
    linear_combination h1
  have hκ := isTransportFS_mapCS (c₀ := c₀) (hc₀ := hc₀) isOpen_Ioo
    (continuousOn_rayS a ξ inv r₀) hLT (fun r hr => (hEr r hr).2.1) hη
  have hmain := hT a ξ ha hξ hξ0 inv r₀ hr₀ (fun r hr => (hEr r hr).1) q _ hκ
    (fun r => pbF 𝔇 (ρ r)) (fun r hr => fibForm_pb (hEr r hr).2.1.2 (hρ r hr)) (zCoeffs_pb hZ)
  refine InIK.congr hmain ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  obtain ⟨z, hz, hηz⟩ := clsS_surj (η r)
  obtain ⟨W, hW, hzW⟩ := surj_class sdiff_subset (retrSupply_comp 𝔇 _) hz
  have hJ := J_smooth hW
  have hJW : RelCycC q (J W) (SC 𝔇 (rayS a ξ inv r)) (𝔇.D ∩ SC 𝔇 (rayS a ξ inv r)) :=
    relCycC_J hW.relD
  have hcls : η r = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC hJW)) := by
    rw [hηz, clsS_eq_iff hz]
    have := Submodule.add_mem _ hzW
      (relS_J (suppInC_of_suppIn (smoothRelD_suppIn hW))).symm
    rwa [sub_add_sub_cancel] at this
  obtain ⟨δ, hδ, hm⟩ := exists_marginC (relCycC_suppC hJW)
  have hX := pushX_mem_CRelF (c₀ := c₀) (hc₀ := hc₀) (mem_CRelC_of hJ) hδ hm
  have hFr := fibForm_pb (hc₀ := hc₀) (hEr r hr).2.1.2 (hρ r hr)
  rw [hcls, perCS_cls (hρ r hr) _ (smoothRelD_of_relCycle hJ.1 hJ.2)
      (by rw [sub_self]; exact Submodule.zero_mem _),
    mapCS_spec hJW rfl hδ hm, perFS_cls hFr ((hP _ (hEr r hr).2.2).1) _
      (smoothRelD_of_relCycle hX.1 hX.2) (by rw [sub_self]; exact Submodule.zero_mem _),
    fPer_pb_pushX _ _ _ hJ.1]

end SemialgMoments.ArithVar.VarN.RayTop.Sing
