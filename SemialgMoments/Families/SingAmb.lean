module

public import SemialgMoments.Families.SingTransLit

/-!
# Lemma transportlemma for classes transported by ambient homeomorphisms

variation.tex, Section `trivial`: the *transport* along a path is a family of diffeomorphisms
`Ψ_τ` of `Y` preserving `D` which carry the fibre over the starting point to the fibre over `s_τ`;
a transported family of classes is `η_r = (Ψ_r)_* η_{r₁}`. Here `Ψ_r` may be any family of
homeomorphisms of `Y`, jointly continuous with their inverses, preserving `D` and carrying
`F_{s(r₁)}` onto `F_{s(r)}` (`AmbTrans`). Then `Ψ_r` also carries the complement pair at `r₁` to
the one at `r`. For both pairs, Lemma transportlemma holds for such families on every ray.

* `transportlemma_fibre_amb`, `transportlemma_comp_amb`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormSA FormTransport FibStokesSA

variable {𝔇 : CubeDatum} {q : ℕ}

/-- Every class has a continuous relative cycle as representative. -/
theorem exists_relD_rep {S : Set (Fin 𝔇.N → ℂ)} (κ : Hs S 𝔇.D q) :
    ∃ Z : Chain q 𝔇.N, ∃ h : RelD 𝔇 q Z S, κ = clsS 𝔇.D _ (ΦS_relD h) := by
  obtain ⟨z, hz, rfl⟩ := clsS_surj κ
  have hZ : RelD 𝔇 q (ExtS z) S := by
    cases q with
    | zero => exact suppInC_ExtS z
    | succ p =>
      obtain ⟨a, ⟨a₀, rfl⟩, δ, hδ, he⟩ :=
        Submodule.mem_sup.1 (show bd z ∈ chA (Tsub S 𝔇.D) p ⊔ Dg p ↥S from hz)
      exact ⟨suppInC_ExtS z, ExtS (push (incl (Tsub S 𝔇.D)) a₀), ExtS δ,
        by rw [← ExtS_bd, ← he, map_add], suppInC_ExtS_chA a₀, dgC_ExtS hδ⟩
  refine ⟨ExtS z, hZ, ?_⟩
  congr 1
  exact (ΦS_ExtS z).symm

/-- **Transport by ambient homeomorphisms** along a parameter set `J`: homeomorphisms `Ψ_r` of
`Y` (inverse `Ψi_r`), jointly continuous in `(r, y)`, preserving `D`, carrying `F_{s(r₁)}` onto
`F_{s(r)}`. -/
structure AmbTrans (𝔇 : CubeDatum) (sr : ℝ → ℂ) (J : Set ℝ) where
  r₁ : ℝ
  mem : r₁ ∈ J
  Ψ : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  Ψi : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  cont : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => Ψ p.1 p.2) (J ×ˢ 𝔇.Y)
  conti : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => Ψi p.1 p.2) (J ×ˢ 𝔇.Y)
  mapY : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, Ψ r y ∈ 𝔇.Y
  mapYi : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, Ψi r y ∈ 𝔇.Y
  left : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, Ψi r (Ψ r y) = y
  right : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, Ψ r (Ψi r y) = y
  mapD : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, (Ψ r y ∈ 𝔇.D ↔ y ∈ 𝔇.D)
  fib : ∀ r ∈ J, ∀ y ∈ 𝔇.Y, (Ψ r y ∈ 𝔇.F (sr r) ↔ y ∈ 𝔇.F (sr r₁))

namespace AmbTrans

variable {sr : ℝ → ℂ} {J : Set ℝ} (A : AmbTrans 𝔇 sr J)

theorem contAt {r : ℝ} (hr : r ∈ J) : ContinuousOn (A.Ψ r) 𝔇.Y :=
  A.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hr, hy⟩

theorem contAti {r : ℝ} (hr : r ∈ J) : ContinuousOn (A.Ψi r) 𝔇.Y :=
  A.conti.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hr, hy⟩

theorem mapF {r : ℝ} (hr : r ∈ J) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.F (sr A.r₁)) :
    A.Ψ r y ∈ 𝔇.F (sr r) := (A.fib r hr y hy.1).2 hy

theorem mapFi {r : ℝ} (hr : r ∈ J) {x : Fin 𝔇.N → ℂ} (hx : x ∈ 𝔇.F (sr r)) :
    A.Ψi r x ∈ 𝔇.F (sr A.r₁) := by
  have h := A.fib r hr _ (A.mapYi r hr x hx.1)
  rw [A.right r hr x hx.1] at h
  exact h.1 hx

theorem mapC {r : ℝ} (hr : r ∈ J) {y : Fin 𝔇.N → ℂ} (hy : y ∈ SC 𝔇 (sr A.r₁)) :
    A.Ψ r y ∈ SC 𝔇 (sr r) := ⟨A.mapY r hr y hy.1, fun h => hy.2 ((A.fib r hr y hy.1).1 h)⟩

theorem mapDi {r : ℝ} (hr : r ∈ J) {x : Fin 𝔇.N → ℂ} (hx : x ∈ 𝔇.Y) (hxD : x ∈ 𝔇.D) :
    A.Ψi r x ∈ 𝔇.D := by
  have h := A.mapD r hr _ (A.mapYi r hr x hx)
  rw [A.right r hr x hx] at h
  exact h.1 hxD

theorem relD_push {r : ℝ} (hr : r ∈ J) {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z (𝔇.F (sr A.r₁))) :
    RelD 𝔇 q (TrivChains.push (A.Ψ r) Z) (𝔇.F (sr r)) :=
  _root_.SemialgMoments.ArithVar.VarN.RayTop.Sing.relD_push hZ
    ((A.contAt hr).mono (F_sub_Y _)) (fun y hy => A.mapF hr hy)
    fun y hy => ⟨(A.mapD r hr y hy.2.1).2 hy.1, A.mapF hr hy.2⟩

theorem relD_pushC {r : ℝ} (hr : r ∈ J) {Z : Chain q 𝔇.N} (hZ : RelD 𝔇 q Z (SC 𝔇 (sr A.r₁))) :
    RelD 𝔇 q (TrivChains.push (A.Ψ r) Z) (SC 𝔇 (sr r)) :=
  _root_.SemialgMoments.ArithVar.VarN.RayTop.Sing.relD_push hZ
    ((A.contAt hr).mono Set.sdiff_subset) (fun y hy => A.mapC hr hy)
    fun y hy => ⟨(A.mapD r hr y hy.2.1).2 hy.1, A.mapC hr hy.2⟩

end AmbTrans

/-- `η_r = (Ψ_r)_* η_{r₁}` on the fibre pairs. -/
def IsAmbTransF {sr : ℝ → ℂ} {J : Set ℝ} (A : AmbTrans 𝔇 sr J) (η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q) : Prop :=
  ∀ (Z : Chain q 𝔇.N) (hZ : RelD 𝔇 q Z (𝔇.F (sr A.r₁))), η A.r₁ = clsS 𝔇.D _ (ΦS_relD hZ) →
    ∀ r (hr : r ∈ J), η r = clsS 𝔇.D _ (ΦS_relD (A.relD_push hr hZ))

/-- `η_r = (Ψ_r)_* η_{r₁}` on the complement pairs. -/
def IsAmbTransC {sr : ℝ → ℂ} {J : Set ℝ} (A : AmbTrans 𝔇 sr J) (η : ∀ r, Hs (SC 𝔇 (sr r)) 𝔇.D q) : Prop :=
  ∀ (Z : Chain q 𝔇.N) (hZ : RelD 𝔇 q Z (SC 𝔇 (sr A.r₁))), η A.r₁ = clsS 𝔇.D _ (ΦS_relD hZ) →
    ∀ r (hr : r ∈ J), η r = clsS 𝔇.D _ (ΦS_relD (A.relD_pushC hr hZ))

theorem relS_congr_on {S S' : Set (Fin 𝔇.N → ℂ)} {Z : Chain q 𝔇.N} (hZ : SuppInC Z S)
    {f g : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (h : ∀ y ∈ S, f y = g y) :
    RelS S' (TrivChains.push f Z) (TrivChains.push g Z) := by
  refine relS_of_clS_eq ?_
  rw [push_eq_pushX, push_eq_pushX]
  exact clS_pushX_congr fun c hc x hx => h _ ((hZ c hc).2 x hx)

theorem seg_mem_Ioo {b' rs r t : ℝ} (hrs : rs ∈ Ioo 0 b') (hr : r ∈ Ioo 0 b')
    (ht : t ∈ Icc (0 : ℝ) 1) : rs + t * (r - rs) ∈ Ioo 0 b' := by
  have := (convex_Ioo (0 : ℝ) b').add_smul_sub_mem hrs hr ht
  simpa [smul_eq_mul] using this

/-- **Ambient transports are carried by the Hardt maps.** -/
theorem alongRay_of_amb {kp : Set ℝ} {sr : ℝ → ℂ} {b b' : ℝ} {J : Set ℝ}
    (H : HardtRay 𝔇 kp sr b) (hb'b : b' ≤ b) (hJ : Ioo 0 b' ⊆ J) (A : AmbTrans 𝔇 sr J)
    {η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q} (hη : IsAmbTransF A η) : AlongRay H b' η := by
  intro rs hrs Z hZ hZf hbase r hr
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  have hrsJ := hJ hrs
  have hrJ := hJ hr
  obtain ⟨Z₁, h₁, hη₁⟩ := exists_relD_rep (η A.r₁)
  have e_rs := hη Z₁ h₁ hη₁ rs hrsJ
  have e_r := hη Z₁ h₁ hη₁ r hrJ
  have hZD := relD_of_relCycC hZ
  have R1 : RelS (𝔇.F (sr rs)) (TrivChains.push (A.Ψ rs) Z₁) Z :=
    (relS_clsS_iff _ _).1 (e_rs.symm.trans hbase)
  set g : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun y => A.Ψ r (A.Ψi rs y) with hg
  have hgc : ContinuousOn g (𝔇.F (sr rs)) :=
    ((A.contAt hrJ).comp ((A.contAti hrsJ).mono (F_sub_Y _))
      fun y hy => A.mapYi rs hrsJ y hy.1)
  have hgS : ∀ y ∈ 𝔇.F (sr rs), g y ∈ 𝔇.F (sr r) := fun y hy => A.mapF hrJ (A.mapFi hrsJ hy)
  have hgD : ∀ y ∈ 𝔇.D ∩ 𝔇.F (sr rs), g y ∈ 𝔇.D ∩ 𝔇.F (sr r) := fun y hy =>
    ⟨(A.mapD r hrJ _ (A.mapYi rs hrsJ y hy.2.1)).2 (A.mapDi hrsJ hy.2.1 hy.1), hgS y hy.2⟩
  have R2 := relS_push (A.relD_push hrsJ h₁).supp hZD.supp R1 hgc hgS hgD
  rw [push_comp] at R2
  have R0 : RelS (𝔇.F (sr r)) (TrivChains.push (A.Ψ r) Z₁)
      (TrivChains.push (g ∘ A.Ψ rs) Z₁) :=
    relS_congr_on h₁.supp fun y hy => by
      simp only [hg, Function.comp_apply, A.left rs hrsJ y hy.1]
  -- the homotopy `Ψ_r ∘ Ψ_{γ t}⁻¹ ∘ T_{rs, γ t}`
  set γ : ℝ → ℝ := fun t => rs + t * (r - rs) with hγ
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ioo 0 b' := fun t ht => seg_mem_Ioo hrs hr ht
  set G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun t y => A.Ψ r (A.Ψi (γ t) (H.T rs (γ t) y)) with hG
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F (sr rs), H.T rs (γ t) y ∈ 𝔇.F (sr (γ t)) :=
    fun t ht y hy => (H.maps rs (hsub rs hrs) y hy (γ t) (hsub _ (hγm t ht))).1
  have hGc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ 𝔇.F (sr rs)) := by
    have h1 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => ((γ p.1, p.2) : ℝ × (Fin 𝔇.N → ℂ)))
        (Icc (0 : ℝ) 1 ×ˢ 𝔇.F (sr rs)) := by fun_prop
    have h2 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H.T rs (γ p.1) p.2)
        (Icc (0 : ℝ) 1 ×ˢ 𝔇.F (sr rs)) :=
      (H.cont rs (hsub rs hrs)).comp h1 fun p hp => ⟨hsub _ (hγm p.1 hp.1), hp.2⟩
    have h3 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) =>
        ((γ p.1, H.T rs (γ p.1) p.2) : ℝ × (Fin 𝔇.N → ℂ))) (Icc (0 : ℝ) 1 ×ˢ 𝔇.F (sr rs)) :=
      (h1.fst).prodMk h2
    have h4 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => A.Ψi (γ p.1) (H.T rs (γ p.1) p.2))
        (Icc (0 : ℝ) 1 ×ˢ 𝔇.F (sr rs)) :=
      A.conti.comp h3 fun p hp => ⟨hJ (hγm p.1 hp.1), (hT p.1 hp.1 p.2 hp.2).1⟩
    exact (A.contAt hrJ).comp h4 fun p hp =>
      A.mapYi _ (hJ (hγm p.1 hp.1)) _ (hT p.1 hp.1 p.2 hp.2).1
  have hGF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F (sr rs), G t y ∈ 𝔇.F (sr r) := fun t ht y hy =>
    A.mapF hrJ (A.mapFi (hJ (hγm t ht)) (hT t ht y hy))
  have hGD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ 𝔇.F (sr rs), G t y ∈ 𝔇.D ∩ 𝔇.F (sr r) := by
    intro t ht y hy
    have hTD := (H.maps rs (hsub rs hrs) y hy.2 (γ t) (hsub _ (hγm t ht))).2.1 hy.1
    have hTY := (hT t ht y hy.2).1
    exact ⟨(A.mapD r hrJ _ (A.mapYi _ (hJ (hγm t ht)) _ hTY)).2
      (A.mapDi (hJ (hγm t ht)) hTY hTD), hGF t ht y hy.2⟩
  have R3 := relS_htpy hZD hGc hGF hGD
  have R4 : RelS (𝔇.F (sr r)) (TrivChains.push g Z) (TrivChains.push (G 0) Z) :=
    relS_congr_on hZD.supp fun y hy => by
      simp only [hg, hG, hγ, zero_mul, add_zero, H.id rs (hsub rs hrs) y hy]
  have R5 : RelS (𝔇.F (sr r)) (TrivChains.push (G 1) Z) (TrivChains.push (H.T rs r) Z) :=
    relS_congr_on hZD.supp fun y hy => by
      have e1 : γ 1 = r := by simp only [hγ]; ring
      simp only [hG, e1]
      exact A.right r hrJ _ (H.maps rs (hsub rs hrs) y hy r (hsub r hr)).1.1
  have hfin := H.relCycC (hsub rs hrs) (hsub r hr) hZ
  refine ⟨relD_of_relCycC hfin, e_r.trans ((relS_clsS_iff _ _).2 ?_)⟩
  exact R0.trans (R2.symm.symm.trans (R4.trans (R3.trans R5)))

/-- **Ambient transports of the complement pairs are locally represented by one cycle.** -/
theorem isTransportCS_of_amb {sr : ℝ → ℂ} {Jr : Set ℝ} (hJ : IsOpen Jr) (hsr : ContinuousOn sr Jr)
    (A : AmbTrans 𝔇 sr Jr) {η : ∀ r, Hs (SC 𝔇 (sr r)) 𝔇.D q} (hη : IsAmbTransC A η) :
    IsTransportCS 𝔇 sr Jr η := by
  classical
  intro r₀ hr₀
  obtain ⟨Z₀, h₀, hη₀⟩ := exists_relD_rep (η A.r₁)
  -- a representative supported in a compact set
  set Z₁ := J Z₀ with hZ₁def
  have hZ₁c : RelCycC q Z₁ (SC 𝔇 (sr A.r₁)) (𝔇.D ∩ SC 𝔇 (sr A.r₁)) := relCycC_J h₀
  have h₁ : RelD 𝔇 q Z₁ (SC 𝔇 (sr A.r₁)) := relD_of_relCycC hZ₁c
  have hη₁ : η A.r₁ = clsS 𝔇.D _ (ΦS_relD h₁) := relCycC_J_cls h₀ hη₀
  set K := chainImg Z₁ with hK
  have hKc : IsCompact K := isCompact_chainImg h₁.supp
  have hKS : K ⊆ SC 𝔇 (sr A.r₁) := chainImg_sub_of_suppInC h₁.supp
  have h₁K : RelD 𝔇 q Z₁ (SC 𝔇 (sr A.r₁) ∩ K) :=
    relD_of_relCycC' (relCycC_inter hZ₁c fun c hc x hx => mem_chainImg hc hx) subset_rfl
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ r₀ hr₀
  set B := closedBall r₀ (ε / 2) with hB
  have hBJ : B ⊆ Jr := (closedBall_subset_ball (by linarith)).trans hεJ
  -- a positive lower bound for `‖U (Ψ_{r'} y) - s(r')‖` on `B × K`
  set f : ℝ × (Fin 𝔇.N → ℂ) → ℝ :=
    fun p => ‖MvPolynomial.eval (A.Ψ p.1 p.2) 𝔇.U - sr p.1‖ with hf
  have hfc : ContinuousOn f (B ×ˢ K) := by
    have h1 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => A.Ψ p.1 p.2) (B ×ˢ K) :=
      A.cont.mono (prod_mono hBJ fun y hy => (hKS hy).1)
    have h2 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => sr p.1) (B ×ˢ K) :=
      hsr.comp continuousOn_fst fun p hp => hBJ hp.1
    exact (((MvPolynomial.continuous_eval 𝔇.U).comp_continuousOn h1).sub h2).norm
  have hfpos : ∀ p ∈ B ×ˢ K, 0 < f p := by
    rintro ⟨r', y⟩ ⟨hr', hy⟩
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    exact (A.mapC (hBJ hr') (hKS hy)).2 ⟨A.mapY _ (hBJ hr') y (hKS hy).1, h⟩
  obtain ⟨m, hm, hmf⟩ : ∃ m > 0, ∀ p ∈ B ×ˢ K, m ≤ f p := by
    rcases (B ×ˢ K).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := ((isCompact_closedBall _ _).prod hKc).exists_isMinOn hne hfc
      exact ⟨f p₀, hfpos p₀ hp₀, fun p hp => hmin hp⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousOn_iff.1 hsr r₀ hr₀ (m / 2) (half_pos hm)
  refine ⟨TrivChains.push (A.Ψ r₀) Z₁, ?_⟩
  have hnb : ∀ᶠ r in 𝓝 r₀, dist r r₀ < min δ (ε / 2) :=
    Metric.ball_mem_nhds r₀ (lt_min hδ (half_pos hε))
  filter_upwards [hnb] with r hrd hrJ
  have hrδ : dist r r₀ < δ := hrd.trans_le (min_le_left _ _)
  have hrε : dist r r₀ < ε / 2 := hrd.trans_le (min_le_right _ _)
  set γ : ℝ → ℝ := fun t => r₀ + t * (r - r₀) with hγ
  have hγB : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B ∧ dist (γ t) r₀ ≤ dist r r₀ := by
    intro t ht
    have hd : dist (γ t) r₀ = t * dist r r₀ := by
      simp only [hγ, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    have hle : dist (γ t) r₀ ≤ dist r r₀ := by
      rw [hd]; exact mul_le_of_le_one_left dist_nonneg ht.2
    exact ⟨mem_closedBall.2 (hle.trans hrε.le), hle⟩
  have havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, A.Ψ (γ t) y ∈ SC 𝔇 (sr r) := by
    intro t ht y hy
    obtain ⟨hγt, hle⟩ := hγB t ht
    refine ⟨A.mapY _ (hBJ hγt) y (hKS hy).1, fun h => ?_⟩
    have h1 := hmf (γ t, y) ⟨hγt, hy⟩
    simp only [hf] at h1
    rw [h.2] at h1
    have h2 : dist (sr r) (sr (γ t)) < m := by
      have a1 := hδs r hrJ hrδ
      have a2 := hδs (γ t) (hBJ hγt) (hle.trans_lt hrδ)
      calc dist (sr r) (sr (γ t)) ≤ dist (sr r) (sr r₀) + dist (sr (γ t)) (sr r₀) :=
            dist_triangle_right _ _ _
        _ < m / 2 + m / 2 := add_lt_add a1 a2
        _ = m := by ring
    rw [dist_eq_norm] at h2
    linarith
  have hHc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => A.Ψ (γ p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ (SC 𝔇 (sr A.r₁) ∩ K)) := by
    have h1 : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => ((γ p.1, p.2) : ℝ × (Fin 𝔇.N → ℂ)))
        (Icc (0 : ℝ) 1 ×ˢ (SC 𝔇 (sr A.r₁) ∩ K)) := by fun_prop
    exact A.cont.comp h1 fun p hp => ⟨hBJ (hγB p.1 hp.1).1, hp.2.1.1⟩
  have hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ SC 𝔇 (sr A.r₁) ∩ K, A.Ψ (γ t) y ∈ SC 𝔇 (sr r) :=
    fun t ht y hy => havoid t ht y hy.2
  have hHD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ (SC 𝔇 (sr A.r₁) ∩ K),
      A.Ψ (γ t) y ∈ 𝔇.D ∩ SC 𝔇 (sr r) := fun t ht y hy =>
    ⟨(A.mapD _ (hBJ (hγB t ht).1) y hy.2.1.1).2 hy.1, hHS t ht y hy.2⟩
  have R := relS_htpy (H := fun t y => A.Ψ (γ t) y) h₁K hHc hHS hHD
  have h0 : γ 0 = r₀ := by simp [hγ]
  have h1' : γ 1 = r := by simp only [hγ]; ring
  simp only [h0, h1'] at R
  have hZ0 : RelD 𝔇 q (TrivChains.push (A.Ψ r₀) Z₁) (SC 𝔇 (sr r)) := by
    have := _root_.SemialgMoments.ArithVar.VarN.RayTop.Sing.relD_push h₁K
      (f := fun y => A.Ψ (γ 0) y) (S' := SC 𝔇 (sr r))
      (hHc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨⟨le_rfl, zero_le_one⟩, hy⟩)
      (fun y hy => hHS 0 ⟨le_rfl, zero_le_one⟩ y hy)
      (fun y hy => hHD 0 ⟨le_rfl, zero_le_one⟩ y hy)
    simpa only [h0] using this
  refine ⟨hZ0, (hη Z₁ h₁ hη₁ r hrJ).trans ((relS_clsS_iff _ _).2 R.symm)⟩

/-- **Lemma transportlemma, fibre pair, for ambient transports** (variation.tex): for an
algebraic cube datum, every ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ` algebraic, `ξ ≠ 0`,
`0 < r < r₀`), every family `η_r = (Ψ_r)_* η_{r₁}` transported by ambient homeomorphisms of `Y`
preserving `D` and carrying fibres to fibres, and closed forms `ρ_r` on the fibre pairs, zero on
the faces, with semialgebraic `z`-coefficients: `r ↦ ∫_{η_r} ρ_r` belongs to `ℐ_q`. -/
theorem transportlemma_fibre_amb (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (A : AmbTrans 𝔇 (rayS a ξ inv) (Ioo 0 r₀))
    (η : ∀ r, Hs (𝔇.F (rayS a ξ inv r)) 𝔇.D q) (hη : IsAmbTransF A η)
    (ρ : ℝ → Form q 𝔇.N) (hρ : ∀ r ∈ Ioo 0 r₀, FibForm 𝔇 (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perFS (ρ r) (η r)) := by
  obtain ⟨E, hE, hT⟩ := transportlemma_fibre_along (𝔇 := 𝔇) h𝔇
  obtain ⟨r₁, hr₁, hr₁₀, hav⟩ := exists_avoid hE a ξ hξ0 inv hr₀
  have hsub : Ioo (0 : ℝ) r₁ ⊆ Ioo 0 r₀ := Ioo_subset_Ioo_right hr₁₀
  exact hT a ξ ha hξ hξ0 inv r₁ hr₁ hav q η
    (fun b H b' hb'b hb'r₁ _ _ => alongRay_of_amb H hb'b
      ((Ioo_subset_Ioo_right hb'r₁).trans hsub) A hη) ρ
    (fun r hr => hρ r (hsub hr)) (ZCoeffs.mono' hZ hsub)

theorem continuousOn_rayS (a ξ : ℂ) (inv : Bool) (r₀ : ℝ) :
    ContinuousOn (rayS a ξ inv) (Ioo 0 r₀) := by
  cases inv with
  | true =>
    refine (continuousOn_const.div Complex.continuous_ofReal.continuousOn) fun t ht => ?_
    exact Complex.ofReal_ne_zero.2 ht.1.ne'
  | false =>
    exact (continuousOn_const.add (continuousOn_const.mul
      Complex.continuous_ofReal.continuousOn))

/-- **Lemma transportlemma, complement pair, for ambient transports** (variation.tex). -/
theorem transportlemma_comp_amb (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (A : AmbTrans 𝔇 (rayS a ξ inv) (Ioo 0 r₀))
    (η : ∀ r, Hs (SC 𝔇 (rayS a ξ inv r)) 𝔇.D q) (hη : IsAmbTransC A η)
    (ρ : ℝ → Form q 𝔇.N) (hρ : ∀ r ∈ Ioo 0 r₀, CompForm 𝔇 (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perCS (ρ r) (η r)) :=
  transportlemma_comp_lit 𝔇 h𝔇 a ξ ha hξ hξ0 inv r₀ hr₀ q η
    (isTransportCS_of_amb isOpen_Ioo (continuousOn_rayS a ξ inv r₀) A hη) ρ hρ hZ

end SemialgMoments.ArithVar.VarN.RayTop.Sing
