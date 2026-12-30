module

public import SemialgMoments.Families.SingTransF

/-!
# Lemma transportlemma for the fibre pair, on singular homology

**`transportlemma_fibre_sing`** (variation.tex, Lemma `transportlemma`, fibre pair): for a
transported family of classes `η_r ∈ H_q(F_{s(r)}, F_{s(r)} ∩ D; ℤ)` of singular homology along a
ray `s(r)` avoiding a finite set, and closed forms `ρ_r` on the fibre pairs, zero on the faces,
whose coefficients are semialgebraic in `(r, z)`, the function `r ↦ ∫_{η_r} ρ_r` belongs to `ℐ_q`.

Proof, as in the manuscript: a smooth representative of `η` at a rational base point is
normalised (`J`) and triangulated; the Hardt images of the resulting semialgebraic cycle represent
`η_r` for all `r` (`clsS_along_ray`); the integral over such a class is the integral over the
cycle (`perFS_SA`), which is a semialgebraic integral.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormSA FormTransport FibStokesSA
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {𝔇 : CubeDatum} {q : ℕ}

theorem J_mem_CRelF {s : ℂ} {W : Chain q 𝔇.N} (hW : SmoothRelD 𝔇 q W (𝔇.F s)) :
    J W ∈ CRelF 𝔇 q s := by
  cases q with
  | zero => exact ⟨suppIn_J (show SuppIn W (𝔇.F s) from hW), trivial⟩
  | succ p =>
    obtain ⟨hWs, d, δ, hbd, hd, -, hδd⟩ := hW
    refine ⟨suppIn_J hWs, ?_⟩
    show SuppIn (bdry (J W)) _
    rw [bdry_J, hbd, map_add, J_degen hδd, add_zero]
    exact suppIn_J hd

theorem relD_of_CRelF {s : ℂ} {Z : Chain q 𝔇.N} (h : Z ∈ CRelF 𝔇 q s) : RelD 𝔇 q Z (𝔇.F s) := by
  cases q with
  | zero => exact suppInC_of_suppIn h.1
  | succ p =>
    exact ⟨suppInC_of_suppIn h.1, bdry Z, 0, (add_zero _).symm, suppInC_of_suppIn h.2,
      dgC_zero _⟩

theorem smoothRelD_suppIn {S : Set (Fin 𝔇.N → ℂ)} {W : Chain q 𝔇.N}
    (hW : SmoothRelD 𝔇 q W S) : SuppIn W S := by
  cases q with
  | zero => exact hW
  | succ p => exact hW.1

theorem relS_Sd_iter {S : Set (Fin 𝔇.N → ℂ)} (k : ℕ) {X : Chain q 𝔇.N} (hX : RelD 𝔇 q X S) :
    RelS S X (Sd^[k] X) := by
  rw [RelS, ΦS_Sd_iter k (allGoodS_of_suppInC hX.supp)]
  exact sd_iter_sub_mem_relBnd k (ΦS_relD hX)

/-- The classes `η_r` are carried along the ray by the Hardt maps: if `Z` represents `η_{rs}`,
then its Hardt image represents `η_r`. -/
def AlongRay {q : ℕ} {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ} (H : HardtRay 𝔇 kp sr b) (b' : ℝ)
    (η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q) : Prop :=
  ∀ rs ∈ Ioo 0 b', ∀ (Z : Chain q 𝔇.N) (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))),
    BdryInFaces 𝔇 q Z → η rs = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC hZ)) →
    ∀ r ∈ Ioo 0 b', ∃ h : RelD 𝔇 q (TrivChains.push (H.T rs r) Z) (𝔇.F (sr r)),
      η r = clsS 𝔇.D _ (ΦS_relD h)

/-- **Lemma transportlemma along an abstract ray**, for classes carried by the Hardt maps. -/
theorem transport_abstract_along : ∃ E : Set ℂ, E.Finite ∧
    ∀ {q : ℕ} {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ} (H : HardtRay 𝔇 kp sr b),
      ContinuousOn sr (Ioo 0 b) → ∀ {b' : ℝ}, b' ≤ b → (∀ r ∈ Ioo 0 b', sr r ∉ E) →
      ∀ {rq : ℚ}, (rq : ℝ) ∈ Ioo 0 b' → TriAt 𝔇 kp q (sr rq) →
      ∀ η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q, AlongRay H b' η →
      ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 b', FibForm 𝔇 (sr r) (ρ r)) →
      ZCoeffs 𝔇 kp sr (Ioo 0 b') ρ →
      InIK kp q (fun r => perFS (ρ r) (η r)) := by
  classical
  obtain ⟨E_P, hEP, hP⟩ := perFS_SA 𝔇
  obtain ⟨E_L, hEL, hLT⟩ := ltf 𝔇
  refine ⟨E_P ∪ E_L, hEP.union hEL, ?_⟩
  intro q kp sr b H hsr b' hb'b hE rq hrs hTri η hη ρ hρ hZc
  obtain ⟨a, ha, haρ⟩ := hZc
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  have hrsb := hsub (rq : ℝ) hrs
  have hPs := fun r (hr : r ∈ Ioo 0 b') => hP (sr r) fun h => hE r hr (Or.inl h)
  -- one semialgebraic cycle
  obtain ⟨z, hz, hηz⟩ := clsS_surj (η (rq : ℝ))
  obtain ⟨W, hW, hzW⟩ := surj_class (F_sub_Y _) (hPs _ hrs).1 hz
  have hJW := J_mem_CRelF hW
  obtain ⟨Z, hZ, hZsa, hZf, k, hZZ⟩ := hTri (J W) hJW
  have hbase : η (rq : ℝ) = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC hZ)) := by
    rw [hηz, clsS_eq_iff hz]
    have e1 : RelS (𝔇.F (sr rq)) W (J W) :=
      (relS_J (suppInC_of_suppIn (smoothRelD_suppIn hW))).symm
    have e2 := relS_Sd_iter k (relD_of_CRelF hJW)
    have e3 : RelS (𝔇.F (sr rq)) (Sd^[k] (J W)) Z := (relS_of_homC hZZ.toHomC).symm
    have := Submodule.add_mem _ hzW (e1.trans (e2.trans e3))
    rwa [sub_add_sub_cancel] at this
  have hray := hη rq hrs Z hZ hZf hbase
  -- the cubes of the Hardt images
  set Φ : Cub q 𝔇.N → ℝ → Cub q 𝔇.N := fun c r x => H.T (rq : ℝ) r (c x) with hΦ
  have hΦsa : ∀ c ∈ Z.support, SA kp fun z : ℝ × (Fin q → ℝ) => Φ c z.1 z.2 := fun c hc => by
    have h1 := H.sa
    have h2 := hZsa c hc
    show SA kp fun z : ℝ × (Fin q → ℝ) => H.T (rq : ℝ) z.1 (c z.2)
    sadef
  -- the period is the sum of the integrals
  have hper : ∀ r ∈ Ioo 0 b', perFS (ρ r) (η r) =
      ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, Kz a (Φ c) r x := by
    intro r hr
    obtain ⟨h, hηr⟩ := hray r hr
    have hFr := hρ r hr
    have hArel := H.relCycC hrsb (hsub r hr) hZ
    have hA := (hPs r hr).2 (ρ r) hFr (TrivChains.push (H.T (rq : ℝ) r) Z) hArel
      (fun c' hc' => by
        obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
        have h1 := H.sa
        have h2 := hZsa c hc
        show SA Uℝ fun x => H.T (rq : ℝ) r (c x)
        sadef)
      (H.bdryInFaces hrsb (hsub r hr) hZ hZf)
    have hA' : perFS (ρ r) (η r) = fPer (ρ r) (TrivChains.push (H.T (rq : ℝ) r) Z) := by
      rw [hηr]; exact hA
    rw [hA', fPer_push]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1
    obtain ⟨W, hW, hFW, hρs, -, -⟩ := hFr
    have hcF : ∀ x ∈ cube q, Φ c r x ∈ 𝔇.F (sr r) := fun x hx =>
      (H.maps (rq : ℝ) hrsb (c x) ((hZ.supp c hc).2 x hx) r (hsub r hr)).1
    have hsaR : SA Uℝ fun x => toRL (Φ c r x) := by
      have h1 := H.sa
      have h2 := hZsa c hc
      have h3 := sa_toRL (N := 𝔇.N)
      show SA Uℝ fun x => toRL (H.T (rq : ℝ) r (c x))
      sadef
    have hcont : ContinuousOn (Φ c r) (cube q) := ((H.cont (rq : ℝ) hrsb).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hsub r hr, hy⟩).comp
      (hZ.supp c hc).1 fun x hx => (hZ.supp c hc).2 x hx
    have hsas := Problem26.S4U.sas_of_sa hsaR (toRL.continuous.comp_continuousOn hcont)
    have D := (Problem26.S4U.tame_of_sas hsas).2.some
    refine integral_congr_ae ?_
    have hd : ∀ᵐ x ∂(volume.restrict (cube q)), DifferentiableAt ℝ (fun x => toRL (Φ c r x)) x :=
      D.ae_diff
    filter_upwards [hd, ae_openCube] with x hdx hxO
    have hcd : DifferentiableAt ℝ (Φ c r) x := by
      have : Φ c r = fun x => ofRL (toRL (Φ c r x)) := funext fun x => (ofRL_toRL _).symm
      rw [this]; exact ofRL.differentiableAt.comp x hdx
    exact fDens_eq_Kz (kp := kp) haρ hr hcF hxO hcd
  -- integrability
  have hintK : ∀ c ∈ Z.support, ∀ r ∈ Ioo 0 b', IntegrableOn (Kz a (Φ c) r) (cube q) := by
    intro c hc r hr
    obtain ⟨W, hW, hFW, hρs, -, -⟩ := hρ r hr
    have hcF : ∀ x ∈ cube q, Φ c r x ∈ 𝔇.F (sr r) := fun x hx =>
      (H.maps (rq : ℝ) hrsb (c x) ((hZ.supp c hc).2 x hx) r (hsub r hr)).1
    have hsaR : SA Uℝ fun x => toRL (Φ c r x) := by
      have h1 := H.sa
      have h2 := hZsa c hc
      have h3 := sa_toRL (N := 𝔇.N)
      show SA Uℝ fun x => toRL (H.T (rq : ℝ) r (c x))
      sadef
    have hcont : ContinuousOn (Φ c r) (cube q) := ((H.cont (rq : ℝ) hrsb).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hsub r hr, hy⟩).comp
      (hZ.supp c hc).1 fun x hx => (hZ.supp c hc).2 x hx
    have hsas := Problem26.S4U.sas_of_sa hsaR (toRL.continuous.comp_continuousOn hcont)
    have hi := integrableOn_fDens_sas hρs.continuousOn hsas hcont fun x hx => hFW (hcF x hx)
    have D := (Problem26.S4U.tame_of_sas hsas).2.some
    refine hi.congr_fun_ae ?_
    have hd : ∀ᵐ x ∂(volume.restrict (cube q)), DifferentiableAt ℝ (fun x => toRL (Φ c r x)) x :=
      D.ae_diff
    filter_upwards [hd, ae_openCube] with x hdx hxO
    have hcd : DifferentiableAt ℝ (Φ c r) x := by
      have : Φ c r = fun x => ofRL (toRL (Φ c r x)) := funext fun x => (ofRL_toRL _).symm
      rw [this]; exact ofRL.differentiableAt.comp x hdx
    exact fDens_eq_Kz (kp := kp) haρ hr hcF hxO hcd
  -- the presentation
  have hb'0 : 0 < b' := hrs.1.trans hrs.2
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b' := Ioo_mem_nhdsGT hb'0
  have hc : ∀ c ∈ Z.support, InIK kp q fun r => ∫ x in cube q, Kz a (Φ c) r x := by
    intro c hc
    set K : (Fin (q + 1) → ℝ) → ℂ := fun y => Kz a (Φ c) (y 0) (Fin.tail y) with hK
    have hKsa : SA kp K := by
      have h := sa_Kz ha (hΦsa c hc)
      show SA kp fun y : Fin (q + 1) → ℝ => Kz a (Φ c) (y 0) (Fin.tail y)
      have hp : SA kp fun y : Fin (q + 1) → ℝ => ((y 0, Fin.tail y) : ℝ × (Fin q → ℝ)) := by
        unfold Fin.tail; sadef
      exact h.comp hp
    have hfib : ∀ r, ArithVar.fib K r = Kz a (Φ c) r := fun r => by
      funext x; simp only [ArithVar.fib, hK, Fin.cons_zero, Fin.tail_cons]
    refine SemialgMoments.Families.OMin.inIK_of_setIntegral sa_mem_cubeK hKsa ?_
    filter_upwards [hev] with r hr
    rw [hfib]
    exact ⟨hintK c hc r hr, rfl⟩
  have hsum : InIK kp q fun r => ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, Kz a (Φ c) r x :=
    InIK.sum Z.support fun c hcs => (hc c hcs).zsmul (Z c)
  refine hsum.congr ?_
  filter_upwards [hev] with r hr
  exact hper r hr

/-- **Lemma transportlemma along an abstract ray**, on singular homology. -/
theorem transport_abstract_sing : ∃ E : Set ℂ, E.Finite ∧
    ∀ {q : ℕ} {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ} (H : HardtRay 𝔇 kp sr b),
      ContinuousOn sr (Ioo 0 b) → ∀ {b' : ℝ}, b' ≤ b → (∀ r ∈ Ioo 0 b', sr r ∉ E) →
      ∀ {rq : ℚ}, (rq : ℝ) ∈ Ioo 0 b' → TriAt 𝔇 kp q (sr rq) →
      ∀ η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q, IsTransportFS 𝔇 sr (Ioo 0 b') η →
      ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 b', FibForm 𝔇 (sr r) (ρ r)) →
      ZCoeffs 𝔇 kp sr (Ioo 0 b') ρ →
      InIK kp q (fun r => perFS (ρ r) (η r)) := by
  obtain ⟨E_A, hEA, hA⟩ := transport_abstract_along (𝔇 := 𝔇)
  obtain ⟨E_L, hEL, hLT⟩ := ltf 𝔇
  refine ⟨E_A ∪ E_L, hEA.union hEL, ?_⟩
  intro q kp sr b H hsr b' hb'b hE rq hrs hTri η hη ρ hρ hZc
  have hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (sr r) ρ := fun r hr =>
    hLT (sr r) fun h => hE r hr (Or.inr h)
  exact hA H hsr hb'b (fun r hr h => hE r hr (Or.inl h)) hrs hTri η
    (fun rs hrs' Z hZ hZf hbase => clsS_along_ray H hsr hb'b hL hrs' hZ hZf hη hbase) ρ hρ hZc

/-- **Lemma transportlemma on rays**, for classes carried by the Hardt maps of every Hardt
trivialisation of the ray. -/
theorem transportlemma_fibre_along (h𝔇 : 𝔇.Alg) : ∃ E : Set ℂ, E.Finite ∧
    ∀ (a ξ : ℂ), a ∈ Problem26.KZ.Qbar → ξ ∈ Problem26.KZ.Qbar → ξ ≠ 0 →
    ∀ (inv : Bool) (r₀ : ℝ), 0 < r₀ → (∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E) →
    ∀ (q : ℕ) (η : ∀ r, Hs (𝔇.F (rayS a ξ inv r)) 𝔇.D q),
      (∀ (b : ℝ) (H : HardtRay 𝔇 ∅ (rayS a ξ inv) b) (b' : ℝ), b' ≤ b → b' ≤ r₀ → 0 < b' →
        ContinuousOn (rayS a ξ inv) (Ioo 0 b) → AlongRay H b' η) →
    ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 r₀, FibForm 𝔇 (rayS a ξ inv r) (ρ r)) →
      ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ →
      InI q (fun r => perFS (ρ r) (η r)) := by
  obtain ⟨E, hE, hT⟩ := transport_abstract_along (𝔇 := 𝔇)
  refine ⟨E, hE, fun a ξ ha hξq hξ inv r₀ hr₀ hEr q η hη ρ hρ hZc => ?_⟩
  set a' : ℂ := if inv then 0 else a with ha'
  have ha'q : a' ∈ Problem26.KZ.Qbar := by
    rw [ha']; split_ifs
    · exact Problem26.KZ.Qbar.zero_mem
    · exact ha
  set 𝔇' := shiftD 𝔇 a' ξ with h𝔇'
  have : 𝔇'.CoeffK ∅ := (shiftD_alg h𝔇 ha'q hξq).coeffK
  set sr' : ℝ → ℂ := fun t => if inv then ((t : ℂ))⁻¹ else (t : ℂ) with hsr'
  have hsr : ∀ t, rayS a ξ inv t = a' + ξ * sr' t := fun t => by
    simp only [rayS, ha', hsr']; split_ifs <;> simp [div_eq_mul_inv]
  -- Hardt triviality for the shifted datum
  obtain ⟨b, hb, H'⟩ : ∃ b : ℝ, 0 < b ∧ Nonempty (HardtRay 𝔇' ∅ sr' b) := by
    cases inv with
    | true =>
      obtain ⟨b, hb, T, hTsa, hTp⟩ := ray_hardt 𝔇' (kp := ∅)
      exact ⟨b, hb, ⟨⟨T, hTsa, fun r₀ hr₀ => (hTp r₀ hr₀).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).2⟩⟩⟩
    | false =>
      obtain ⟨b, hb, T, hTsa, hTp⟩ := ray_hardt0 𝔇' (kp := ∅)
      exact ⟨b, hb, ⟨⟨T, hTsa, fun r₀ hr₀ => (hTp r₀ hr₀).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).1,
        fun r₀ hr₀ y hy => ((hTp r₀ hr₀).2 y hy).2⟩⟩⟩
  obtain ⟨H'⟩ := H'
  have H := HardtRay.ofShift (𝔇 := 𝔇) hξ hsr H'
  have hcont : ContinuousOn (rayS a ξ inv) (Ioo 0 b) := by
    cases inv with
    | true =>
      refine (continuousOn_const.div Complex.continuous_ofReal.continuousOn) fun t ht => ?_
      exact Complex.ofReal_ne_zero.2 ht.1.ne'
    | false =>
      exact (continuousOn_const.add (continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn))
  set b' := min b r₀ with hb'
  have hb'0 : 0 < b' := lt_min hb hr₀
  have hsub : Ioo 0 b' ⊆ Ioo 0 r₀ := fun r hr => ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  -- a rational base point at which the shifted datum is triangulated
  obtain ⟨E', hE', hTri⟩ := triAtQ 𝔇' (kp := ∅)
  have hbad : {r : ℝ | sr' r ∈ E'}.Finite := by
    cases inv with
    | true =>
      refine (hE'.image fun s => (s⁻¹).re).subset fun r hr => ⟨_, hr, ?_⟩
      simp only [hsr', ite_true, inv_inv, Complex.ofReal_re]
    | false =>
      refine (hE'.image fun s => s.re).subset fun r hr => ⟨_, hr, ?_⟩
      simp only [hsr', Bool.false_eq_true, ite_false, Complex.ofReal_re]
  obtain ⟨rq, hrq, hrqE⟩ := exists_rat_avoid hbad hb'0
  have hTri' : TriAt 𝔇' ∅ q (sr' rq) := by
    cases inv with
    | true =>
      have := hTri rq (by exact_mod_cast hrq.1) (fun h => hrqE h) q
      simpa [hsr'] using this
    | false =>
      have hq : (0 : ℚ) < rq⁻¹ := inv_pos.2 (by exact_mod_cast hrq.1)
      have h1 : (((rq⁻¹ : ℚ) : ℝ) : ℂ)⁻¹ = sr' rq := by
        simp [hsr']
      have := hTri rq⁻¹ hq (by rw [h1]; exact hrqE) q
      rw [h1] at this
      exact this
  have hTriD : TriAt 𝔇 ∅ q (rayS a ξ inv rq) := by
    rw [hsr]; exact triAt_shiftD hξ hTri'
  exact hT H hcont (min_le_left _ _) (fun r hr => hEr r (hsub hr)) hrq hTriD η
    (hη b H b' (min_le_left _ _) (min_le_right _ _) hb'0 hcont) ρ
    (fun r hr => hρ r (hsub hr)) (ZCoeffs.mono hZc hsub)

theorem transportlemma_fibre_sing (h𝔇 : 𝔇.Alg) : ∃ E : Set ℂ, E.Finite ∧
    ∀ (a ξ : ℂ), a ∈ Problem26.KZ.Qbar → ξ ∈ Problem26.KZ.Qbar → ξ ≠ 0 →
    ∀ (inv : Bool) (r₀ : ℝ), 0 < r₀ → (∀ r ∈ Ioo 0 r₀, rayS a ξ inv r ∉ E) →
    ∀ (q : ℕ) (η : ∀ r, Hs (𝔇.F (rayS a ξ inv r)) 𝔇.D q),
      IsTransportFS 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η →
    ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 r₀, FibForm 𝔇 (rayS a ξ inv r) (ρ r)) →
      ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ →
      InI q (fun r => perFS (ρ r) (η r)) := by
  obtain ⟨E_A, hEA, hA⟩ := transportlemma_fibre_along (𝔇 := 𝔇) h𝔇
  obtain ⟨E_L, hEL, hLT⟩ := ltf 𝔇
  refine ⟨E_A ∪ E_L, hEA.union hEL, fun a ξ ha hξq hξ inv r₀ hr₀ hEr q η hη ρ hρ hZc => ?_⟩
  refine hA a ξ ha hξq hξ inv r₀ hr₀ (fun r hr h => hEr r hr (Or.inl h)) q η ?_ ρ hρ hZc
  intro b H b' hb'b hb'r₀ _ hcont rs hrs Z hZ hZf hbase
  have hsub : Ioo (0 : ℝ) b' ⊆ Ioo 0 r₀ := Ioo_subset_Ioo_right hb'r₀
  have hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (rayS a ξ inv r) ρ := fun r hr =>
    hLT _ fun h => hEr r (hsub hr) (Or.inr h)
  exact clsS_along_ray H hcont hb'b hL hrs hZ hZf (hη.mono hsub) hbase

end SemialgMoments.ArithVar.VarN.RayTop.Sing
