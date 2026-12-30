module

public import SemialgMoments.Families.FormSA

/-!
# Lemma transportlemma for the fibre pair along an abstract ray

**`transport_abstract`**: given Hardt triviality over a ray `t ↦ sr t` (`HardtRay`), the
triangulation of the fibre at one base point (`TriAt`), a transported family of classes
`κ_r ∈ H_q(F_{sr r}, F_{sr r} ∩ D)` and forms `ρ_r` on the fibre pairs whose coefficients in `z`
are semialgebraic over `kp`, the function `r ↦ ∫_{κ_r} ρ_r` belongs to `ℐ_q` (over `kp`).

Proof, as in the manuscript: represent `κ_{rs}` by one continuous semialgebraic face-adapted
cycle `Z` (triangulation); its Hardt images represent `κ_r` for all `r` (`homCS_along_ray`); the
integral of `ρ_r` over `κ_r` is the integral over the Hardt image (`pairingFS`); this is
`Σ_c n_c ∫_{[0,1]^q} K_c(r, x) dx` with `K_c` semialgebraic (`sa_Kz`, `fDens_eq_Kz`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair FormSA RayTop TrivChains TrivHyp CubeDatum FibStokesSA
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {𝔇 : CubeDatum} {q : ℕ}

/-- **The integral `∫_κ ρ`** of a form on the fibre pair over a class (zero if `ρ` is not a form
on the fibre pair). -/
def perF {s : ℂ} (ρ : Form q 𝔇.N) (κ : LamF 𝔇 q s) : ℂ := by
  classical exact if h : FibForm 𝔇 s ρ then pairF ρ h κ else 0

variable (𝔇) in
/-- **Triangulation at `s`**: every smooth relative cycle of `(F_s, F_s ∩ D)` is homologous to a
continuous face-adapted relative cycle whose cubes are semialgebraic over `kp`. -/
def TriAt (kp : Set ℝ) (q : ℕ) (s : ℂ) : Prop :=
  ∀ Z' : Chain q 𝔇.N, Z' ∈ CRelF 𝔇 q s → ∃ Z : Chain q 𝔇.N,
    RelCycC q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) ∧ (∀ c ∈ Z.support, SA kp c) ∧ BdryInFaces 𝔇 q Z ∧
      HomCS 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z'

theorem fPer_push (ρ : Form q 𝔇.N) (f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (Z : Chain q 𝔇.N) :
    fPer ρ (TrivChains.push f Z) = ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, fDens ρ (f ∘ c) x := by
  have hp : TrivChains.push f Z = Finsupp.mapDomain (fun c => f ∘ c) Z := rfl
  rw [hp]
  unfold fPer
  rw [Finsupp.sum_mapDomain_index (f := fun c => f ∘ c) (s := Z)
    (h := fun c n => (n : ℂ) * ∫ x in cube q, fDens ρ c x) (by simp)
    (by intros; push_cast; ring)]
  rfl

theorem sa_mem_cubeK {kp : Set ℝ} : SA kp fun x : Fin q → ℝ => x ∈ cube q := by
  have : (fun x : Fin q → ℝ => x ∈ cube q) = fun x => ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
    ext x; simp only [cube, mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
  rw [this]; sadef

theorem ae_openCube : ∀ᵐ x ∂(volume.restrict (cube q)),
    x ∈ Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1 := by
  show ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin q → ℝ) 1)), x ∈ Problem26.S4.OCube q
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun u hu => ?_) (Problem26.S4.cube_compl_null _)
  simp only [Set.mem_ofPred_eq, not_imp] at hu
  exact hu

variable (𝔇) in
/-- **Lemma transportlemma (fibre pair) along an abstract ray.** -/
theorem transport_abstract : ∃ E : Set ℂ, E.Finite ∧
    ∀ {q : ℕ} {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ} (H : HardtRay 𝔇 kp sr b),
      ContinuousOn sr (Ioo 0 b) → ∀ {b' : ℝ}, b' ≤ b → (∀ r ∈ Ioo 0 b', sr r ∉ E) →
      ∀ {rq : ℚ}, (rq : ℝ) ∈ Ioo 0 b' → TriAt 𝔇 kp q (sr rq) →
      ∀ κ : ∀ r, LamF 𝔇 q (sr r), IsTransportF 𝔇 sr (Ioo 0 b') κ →
      ∀ ρ : ℝ → Form q 𝔇.N, (∀ r ∈ Ioo 0 b', FibForm 𝔇 (sr r) (ρ r)) →
      ZCoeffs 𝔇 kp sr (Ioo 0 b') ρ →
      InIK kp q (fun r => perF (ρ r) (κ r)) := by
  classical
  obtain ⟨E_P, hEP, hP⟩ := pairingFS 𝔇
  obtain ⟨E_L, hEL, hLT⟩ := ltf 𝔇
  refine ⟨E_P ∪ E_L, hEP.union hEL, ?_⟩
  intro q kp sr b H hsr b' hb'b hE rq hrs hTri κ hκ ρ hρ hZc
  obtain ⟨a, ha, haρ⟩ := hZc
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  have hrsb := hsub (rq : ℝ) hrs
  -- one semialgebraic cycle
  obtain ⟨Z₀, h₀, hκ₀⟩ := clsF_surj (κ (rq : ℝ))
  obtain ⟨Z, hZ, hZsa, hZf, hZZ₀⟩ := hTri Z₀ h₀
  have hbase : ∀ Z' (h : Z' ∈ CRelF 𝔇 q (sr (rq : ℝ))), κ (rq : ℝ) = clsF Z' h →
      HomCS 𝔇 (𝔇.F (sr (rq : ℝ))) (𝔇.D ∩ 𝔇.F (sr (rq : ℝ))) Z Z' := fun Z' h' hκ' =>
    HomCS.transF hZZ₀ (homCF_of_clsF_eq (hκ₀.symm.trans hκ'))
  have hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (sr r) ρ := fun r hr =>
    hLT (sr r) fun h => hE r hr (Or.inr h)
  have hray := homCS_along_ray H hsr hb'b hL hrs hZ hZf hκ hbase
  -- the cubes of the Hardt images
  set Φ : Cub q 𝔇.N → ℝ → Cub q 𝔇.N := fun c r x => H.T (rq : ℝ) r (c x) with hΦ
  have hΦsa : ∀ c ∈ Z.support, SA kp fun z : ℝ × (Fin q → ℝ) => Φ c z.1 z.2 := fun c hc => by
    have h1 := H.sa
    have h2 := hZsa c hc
    show SA kp fun z : ℝ × (Fin q → ℝ) => H.T (rq : ℝ) z.1 (c z.2)
    sadef
  -- the period is the sum of the integrals
  have hper : ∀ r ∈ Ioo 0 b', perF (ρ r) (κ r) =
      ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, Kz a (Φ c) r x := by
    intro r hr
    obtain ⟨Z', h', hκ'⟩ := clsF_surj (κ r)
    have hFr := hρ r hr
    rw [perF, dite_eq_left hFr, hκ', pairF_cls]
    have hArel := H.relCycC hrsb (hsub r hr) hZ
    have hA := hP (sr r) (fun h => hE r hr (Or.inl h)) (ρ r) hFr
      (TrivChains.push (H.T (rq : ℝ) r) Z) Z' hArel.supp
      (fun c' hc' => by
        obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
        have h1 := H.sa
        have h2 := hZsa c hc
        show SA Uℝ fun x => H.T (rq : ℝ) r (c x)
        sadef)
      (H.bdryInFaces hrsb (hsub r hr) hZ hZf) h'.1 (hray r hr Z' h' hκ')
    rw [← hA, fPer_push]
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

end FormTransport

end SemialgMoments.ArithVar.VarN
