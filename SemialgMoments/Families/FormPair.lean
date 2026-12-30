module

public import SemialgMoments.Families.FormStokesSA
public import SemialgMoments.Families.CoreProof
public import SemialgMoments.Families.HomCS
public import SemialgMoments.Families.FibCont
public import SemialgMoments.Families.CubeSd2

/-!
# Integrals of a general form: congruence, subdivision and `C¹` continuity

Generic facts about `fPer ρ` (a `q`-form `ρ` on `ℂ^N`) used in the pairing of closed forms with
relative cycles:

* `fDens_congr`, `integral_fDens_congr_cube`, `fPer_push_eqOn`: the integral over a cube only
  depends on the cube on `[0,1]^q`;
* `fPer_Sd_iter`: invariance under cubical subdivision;
* `integral_fDens_tendsto`: continuity of the integral under `C¹` convergence.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FormPair

open FormStokes RayTop TrivChains

variable {q N : ℕ}

theorem fDens_congr {ρ : Form q N} {φ ψ : Cub q N} {x : Fin q → ℝ} (h : φ =ᶠ[𝓝 x] ψ) :
    fDens ρ φ x = fDens ρ ψ x := by
  unfold fDens
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- The open cube is a.e. the closed cube. -/
theorem openCube_ae :
    (Set.pi univ fun j => Ioo ((0 : Fin q → ℝ) j) ((1 : Fin q → ℝ) j)) =ᵐ[volume]
      Icc (0 : Fin q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc

theorem integral_fDens_congr_cube {ρ : Form q N} {φ ψ : Cub q N}
    (h : ∀ x ∈ cube q, φ x = ψ x) :
    ∫ x in cube q, fDens ρ φ x = ∫ x in cube q, fDens ρ ψ x := by
  set B : Set (Fin q → ℝ) :=
    Set.pi univ fun j => Ioo ((0 : Fin q → ℝ) j) ((1 : Fin q → ℝ) j)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube q := fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1.le, fun j => (hx j (mem_univ _)).2.le⟩
  rw [show cube q = Icc 0 1 from rfl, ← setIntegral_congr_set openCube_ae,
    ← setIntegral_congr_set openCube_ae]
  exact setIntegral_congr_fun hBo.measurableSet fun x hx =>
    fDens_congr (Filter.eventually_of_mem (hBo.mem_nhds hx) fun x' hx' => h x' (hBc hx'))

theorem fPer_push_eqOn {ρ : Form q N} {f : (Fin N → ℂ) → (Fin N → ℂ)} {Z : Chain q N}
    (h : ∀ c ∈ Z.support, ∀ x ∈ cube q, f (c x) = c x) :
    fPer ρ (TrivChains.push f Z) = fPer ρ Z := by
  have hp : TrivChains.push f Z = Finsupp.mapDomain (fun c => f ∘ c) Z := rfl
  rw [hp]
  unfold fPer
  rw [Finsupp.sum_mapDomain_index (f := fun c => f ∘ c) (s := Z)
    (h := fun c n => (n : ℂ) * ∫ x in cube q, fDens ρ c x) (by simp)
    (by intros; push_cast; ring)]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [integral_fDens_congr_cube (φ := f ∘ c) (ψ := c) fun x hx => h c hc x hx]

/-! ## Subdivision -/

theorem fDens_comp_aff (ρ : Form q N) (c : Cub q N) (ε : Fin q → Bool) (x : Fin q → ℝ) :
    fDens ρ (c ∘ RayTop.aff ε) x = ((1 / 2 : ℂ)) ^ q * fDens ρ c (RayTop.aff ε x) := by
  unfold fDens
  have hfr : (fun j => fderiv ℝ (c ∘ RayTop.aff ε) x (Pi.single j 1)) =
      fun j => (1 / 2 : ℝ) • fderiv ℝ c (RayTop.aff ε x) (Pi.single j 1) := by
    funext j
    exact fderiv_comp_aff c ε x _
  rw [hfr, Function.comp_apply, ContinuousAlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((1 / 2 : ℝ) ^ q) • ρ (c (RayTop.aff ε x)) (fun j => fderiv ℝ c (RayTop.aff ε x) (Pi.single j 1)) =
    (((1 / 2 : ℝ) ^ q : ℝ) : ℂ) * _ from Complex.real_smul]
  push_cast; ring

theorem integral_fDens_split {ρ : Form q N} {c : Cub q N}
    (hc : ContinuousOn (fDens ρ c) (cube q)) :
    ∫ x in cube q, fDens ρ c x = ∑ ε : Fin q → Bool, ∫ x in cube q, fDens ρ (c ∘ RayTop.aff ε) x := by
  rw [integral_cube_eq_sum_aff (hc.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [show (fun x => fDens ρ (c ∘ RayTop.aff ε) x) =
      fun x => ((1 / 2 : ℂ)) ^ q * fDens ρ c (RayTop.aff ε x) from
    funext fun x => fDens_comp_aff ρ c ε x, integral_const_mul, Complex.real_smul]
  push_cast; ring

theorem continuousOn_fDens_comp_aff {ρ : Form q N} {c : Cub q N}
    (hc : ContinuousOn (fDens ρ c) (cube q)) (ε : Fin q → Bool) :
    ContinuousOn (fDens ρ (c ∘ RayTop.aff ε)) (cube q) := by
  have : fDens ρ (c ∘ RayTop.aff ε) = fun x => ((1 / 2 : ℂ)) ^ q * fDens ρ c (RayTop.aff ε x) := by
    funext x; exact fDens_comp_aff ρ c ε x
  rw [this]
  exact continuousOn_const.mul (hc.comp (continuous_aff ε).continuousOn
    fun x hx => aff_mem_cube ε hx)

theorem fPer_Sd {ρ : Form q N} {X : Chain q N}
    (hX : ∀ c ∈ X.support, ContinuousOn (fDens ρ c) (cube q)) :
    fPer ρ (Sd X) = fPer ρ X := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  rw [Finsupp.sum, map_sum, fPer_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Sd_single, fPer_zsmul, sdCube, fPer_sum]
  show _ = (X c : ℂ) * ∫ x in cube q, fDens ρ c x
  rw [integral_fDens_split (hX c hc)]
  simp only [fPer_single, Int.cast_one, one_mul]

theorem fPer_Sd_iter (k : ℕ) {ρ : Form q N} {X : Chain q N}
    (hX : ∀ c ∈ X.support, ContinuousOn (fDens ρ c) (cube q)) :
    fPer ρ (Sd^[k] X) = fPer ρ X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, fPer_Sd hX]
    intro c' hc'
    obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
    exact continuousOn_fDens_comp_aff (hX c hc) ε

/-! ## `C¹` continuity -/

theorem fDens_eq_eval (ρ : Form q N) (c : Cub q N) (x : Fin q → ℝ) :
    fDens ρ c x = ρ (c x) (fun j => fderiv ℝ c x (Pi.single j 1)) := rfl

theorem continuousOn_eval_form {ρ : Form q N} {W : Set (Fin N → ℂ)} (hρ : ContinuousOn ρ W) :
    ContinuousOn (fun p : (Fin N → ℂ) × (Fin q → Fin N → ℂ) => ρ p.1 p.2) (W ×ˢ univ) :=
  (hρ.comp continuousOn_fst fun p hp => hp.1).eval continuousOn_snd

/-- **The integral of a form is continuous under `C¹` convergence.** -/
theorem integral_fDens_tendsto {ρ : Form q N} {W : Set (Fin N → ℂ)} (hW : IsOpen W)
    (hρ : ContinuousOn ρ W) {c : Cub q N} (hc : ContDiff ℝ 1 c)
    (hcW : ∀ x ∈ cube q, c x ∈ W) {φ : ℕ → Cub q N} (hφ : ∀ n, ContDiff ℝ 1 (φ n))
    (hconv : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ cube q, ‖φ n x - c x‖ ≤ ε ∧
      ∀ j : Fin q, ‖fderiv ℝ (φ n) x (Pi.single j 1) - fderiv ℝ c x (Pi.single j 1)‖ ≤ ε) :
    Tendsto (fun n => ∫ x in cube q, fDens ρ (φ n) x) atTop
      (𝓝 (∫ x in cube q, fDens ρ c x)) := by
  set Dm : Cub q N → (Fin q → ℝ) → (Fin N → ℂ) × (Fin q → Fin N → ℂ) :=
    fun ψ x => (ψ x, fun j => fderiv ℝ ψ x (Pi.single j 1)) with hDm
  have hDmc : ∀ ψ : Cub q N, ContDiff ℝ 1 ψ → Continuous (Dm ψ) := fun ψ hψ =>
    hψ.continuous.prodMk (continuous_pi fun j =>
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcube : IsCompact (cube q) := isCompact_Icc
  set K := Dm c '' cube q
  have hK : IsCompact K := hcube.image (hDmc c hc)
  have hKG : K ⊆ W ×ˢ univ := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨hcW x hx, mem_univ _⟩
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open (hW.prod isOpen_univ) hKG
  have hK' : IsCompact (cthickening r K) := hK.cthickening
  have hRu := hK'.uniformContinuousOn_of_continuous ((continuousOn_eval_form hρ).mono hrK)
  have hRes : ∀ ψ : Cub q N, ContDiff ℝ 1 ψ → (∀ x ∈ cube q, Dm ψ x ∈ cthickening r K) →
      IntegrableOn (fDens ρ ψ) (cube q) := fun ψ hψ hin => by
    have hcont : ContinuousOn (fDens ρ ψ) (cube q) :=
      ((continuousOn_eval_form hρ).mono hrK).comp (hDmc ψ hψ).continuousOn hin
    exact hcont.integrableOn_compact hcube
  have hcin : ∀ x ∈ cube q, Dm c x ∈ cthickening r K := fun x hx =>
    self_subset_cthickening _ ⟨x, hx, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 hRu (ε / 2) (half_pos hε)
  set ρ' := min r (δ / 2)
  have hρ' : 0 < ρ' := lt_min hr (half_pos hδ)
  obtain ⟨n₀, hn₀⟩ := hconv ρ' hρ'
  refine ⟨n₀, fun n hn => ?_⟩
  have hclose : ∀ x ∈ cube q, dist (Dm (φ n) x) (Dm c x) ≤ ρ' := fun x hx => by
    obtain ⟨h1, h2⟩ := hn₀ n hn x hx
    rw [Prod.dist_eq]
    refine max_le (by rw [dist_eq_norm]; exact h1) ?_
    refine (dist_pi_le_iff hρ'.le).2 fun j => ?_
    rw [dist_eq_norm]; exact h2 j
  have hin : ∀ x ∈ cube q, Dm (φ n) x ∈ cthickening r K := fun x hx =>
    mem_cthickening_of_dist_le _ (Dm c x) _ _ ⟨x, hx, rfl⟩
      ((hclose x hx).trans (min_le_left _ _))
  have hpt : ∀ x ∈ cube q, ‖fDens ρ (φ n) x - fDens ρ c x‖ ≤ ε / 2 := fun x hx => by
    rw [fDens_eq_eval, fDens_eq_eval, ← dist_eq_norm]
    exact (hδc _ (hin x hx) _ (hcin x hx)
      (lt_of_le_of_lt ((hclose x hx).trans (min_le_right _ _)) (half_lt_self hδ))).le
  rw [dist_eq_norm, ← integral_sub (hRes _ (hφ n) hin) (hRes _ hc hcin)]
  calc ‖∫ x in cube q, (fDens ρ (φ n) x - fDens ρ c x)‖
      ≤ ε / 2 * volume.real (cube q) :=
        norm_setIntegral_le_of_norm_le_const (by
          rw [show cube q = Icc 0 1 from rfl, Real.volume_Icc_pi]
          simp) hpt
    _ < ε := by rw [volume_cube_real, mul_one]; exact half_lt_self hε

/-! ## Forms on the fibres of a cube datum -/

open CubeDatum TrivHyp SemialgMoments.Families.Bern FibStokesSA
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {𝔇 : CubeDatum}

variable (𝔇) in
/-- The equations of the fibres `F_s`: those of `Y` and `U`. -/
def Pf : Fin 𝔇.k ⊕ Unit → MvPolynomial (Fin 𝔇.N) ℂ := Sum.elim 𝔇.eqs fun _ => 𝔇.U

variable (𝔇) in
/-- The coordinates `z`. -/
def zc : Fin (𝔇.q + 1) → Fin 𝔇.N := Fin.castAdd 𝔇.k

theorem levelSet_F (s : ℂ) : LevelSet (Pf 𝔇) (𝔇.F s) := by
  rintro y ⟨⟨hy, -⟩, hyU⟩ y' ⟨⟨hy', -⟩, hy'U⟩ (i | i)
  · simp [Pf, hy i, hy' i]
  · simp only [Pf, Sum.elim_inr]
    exact (show MvPolynomial.eval y' 𝔇.U = s from hy'U).trans
      (show MvPolynomial.eval y 𝔇.U = s from hyU).symm

theorem levelSet_DF (s : ℂ) : LevelSet (Pf 𝔇) (𝔇.D ∩ 𝔇.F s) := fun y hy y' hy' =>
  levelSet_F s y hy.2 y' hy'.2

variable (𝔇) in
/-- **A form on the fibre pair** `(F_s, F_s ∩ D)`: a smooth `q`-form on an open neighbourhood of
`F_s` in `ℂ^N`, closed on `F_s` and restricting to zero on each component of `F_s ∩ D`. -/
def FibForm (s : ℂ) (ρ : Form q 𝔇.N) : Prop :=
  ∃ W : Set (Fin 𝔇.N → ℂ), IsOpen W ∧ 𝔇.F s ⊆ W ∧ ContDiffOn ℝ ∞ ρ W ∧
    ClosedOnP (Pf 𝔇) ρ (𝔇.F s) ∧ ZeroOnFaces (Pf 𝔇) (zc 𝔇) ρ (𝔇.D ∩ 𝔇.F s)

/-- A continuous semialgebraic cube of `F_s` lying in one face has zero integral. -/
theorem integral_fDens_inFace_sas {s : ℂ} {ρ : Form q 𝔇.N}
    (hz : ZeroOnFaces (Pf 𝔇) (zc 𝔇) ρ (𝔇.D ∩ 𝔇.F s)) {c : Cub q 𝔇.N}
    (hsa : Problem26.S4U.SAS q (𝔇.N + 𝔇.N) fun x => toRL (c x))
    (hF : ∀ x ∈ cube q, c x ∈ 𝔇.F s) (hface : InFace 𝔇 c) :
    ∫ x in cube q, fDens ρ c x = 0 := by
  obtain ⟨i, ε, hε, hzc⟩ := hface
  have D := (Problem26.S4U.tame_of_sas hsa).2.some
  have hd : ∀ᵐ x, x ∈ cube q → DifferentiableAt ℝ (fun x => toRL (c x)) x :=
    (ae_restrict_iff' measurableSet_Icc).1 D.ae_diff
  have hO : ∀ᵐ x, x ∈ cube q → x ∈ Problem26.S4.OCube q := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) (Problem26.S4.cube_compl_null _)
    simp only [Set.mem_ofPred_eq, not_imp] at hu
    exact hu
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hd, hO] with x hdx hOx hx
  have hxO := hOx hx
  have hev : ∀ᶠ x' in 𝓝 x, x' ∈ cube q :=
    Filter.eventually_of_mem ((Problem26.S4.isOpen_oCube _).mem_nhds hxO)
      (Problem26.S4.oCube_subset _)
  have hcd : DifferentiableAt ℝ c x := by
    have : c = fun x => ofRL (toRL (c x)) := funext fun x => (ofRL_toRL _).symm
    rw [this]; exact ofRL.differentiableAt.comp x (hdx hx)
  have hcx := hF x hx
  refine hz (c x) ⟨⟨hcx.1, i, by rw [hzc x hx]; exact hε⟩, hcx⟩ i ε hε (hzc x hx) _
    fun j => ⟨tanP_of_eventually (Pf 𝔇) hcd (hev.mono fun x' hx' i' =>
      levelSet_F s _ hcx _ (hF x' hx') i') _, ?_⟩
  rw [← LerayCalc.fderiv_coord hcd]
  have : (fun x' => c x' (zc 𝔇 i)) =ᶠ[𝓝 x] fun _ => ε := hev.mono fun x' hx' => hzc x' hx'
  rw [this.fderiv_eq]; simp

/-- A smooth cube of `F_s ∩ D` has zero integral. -/
theorem integral_fDens_D {s : ℂ} {ρ : Form q 𝔇.N} {W : Set (Fin 𝔇.N → ℂ)} (hW : IsOpen W)
    (hFW : 𝔇.F s ⊆ W) (hρ : ContinuousOn ρ W)
    (hz : ZeroOnFaces (Pf 𝔇) (zc 𝔇) ρ (𝔇.D ∩ 𝔇.F s)) {c : Cub q 𝔇.N}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcT : ∀ x ∈ cube q, c x ∈ 𝔇.D ∩ 𝔇.F s) :
    ∫ x in cube q, fDens ρ c x = 0 := by
  classical
  have := fPer_eq_zero_faces (Pf 𝔇) (zc 𝔇) hW (fun y hy => hFW hy.2) hρ (levelSet_DF s)
    (fun y hy => hy.1.2) hz (Finsupp.single c 1) fun c' hc' => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
      exact ⟨hc, hcT⟩
  rwa [fPer_single, Int.cast_one, one_mul] at this

theorem fPer_push_bernC (ρ : Form q N) (R : (Fin N → ℂ) → (Fin N → ℂ)) (n : ℕ)
    (X : Chain q N) :
    fPer ρ (TrivChains.push R (bernC n X)) =
      ∑ c ∈ X.support, (X c : ℂ) * ∫ x in cube q, fDens ρ (R ∘ bern n c) x := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  rw [Finsupp.sum, map_sum, map_sum, fPer_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bernC, opC_single, push_single, fPer_single]

/-- Bernstein smoothing followed by a face retraction converges, cube by cube. -/
theorem integral_bern_tendstoF {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)
    {ρ : Form q 𝔇.N} {W : Set (Fin 𝔇.N → ℂ)} (hW : IsOpen W) (hFW : 𝔇.F s ⊆ W)
    (hρ : ContinuousOn ρ W) {c : Cub q 𝔇.N} (hc1 : ContDiff ℝ 1 c)
    (hcF : ∀ x ∈ cube q, c x ∈ 𝔇.F s ∧ c x ∈ V) :
    Tendsto (fun n => ∫ x in cube q, fDens ρ (R.π ∘ bern n c) x) atTop
      (𝓝 (∫ x in cube q, fDens ρ c x)) := by
  have hπ1 : ContDiff ℝ 1 R.π := R.smooth.of_le (by exact_mod_cast le_top)
  have hlim := integral_fDens_tendsto hW hρ (hπ1.comp hc1) (fun x hx => by
      simp only [Function.comp_apply, R.id _ (hcF x hx).2 (hcF x hx).1]
      exact hFW (hcF x hx).1)
    (fun n => hπ1.comp ((contDiff_bern n c).of_le (by simp)))
    (fun ε hε => comp_partial_tendsto hc1 hπ1 hε)
  rwa [integral_fDens_congr_cube (φ := R.π ∘ c) (ψ := c)
    (fun x hx => R.id _ (hcF x hx).2 (hcF x hx).1)] at hlim

/-- **The single-chain core for a general form.** -/
theorem coreF {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V) {ρ : Form q 𝔇.N}
    (hρ : FibForm 𝔇 s ρ) (Z : Chain q 𝔇.N) (hZs : SuppInC Z (𝔇.F s))
    (hZsa : ∀ c ∈ Z.support, SA Uℝ c) (hZf : BdryInFaces 𝔇 q Z)
    (hZV : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ V) :
    ∀ᶠ n in atTop, fPer ρ (TrivChains.push R.π (bernC n Z)) = fPer ρ Z := by
  classical
  obtain ⟨W, hW, hFW, hρs, hcl, hz⟩ := hρ
  have hKc : IsCompact (chainImg Z) := isCompact_chainImg hZs
  have hKV : chainImg Z ⊆ V := by
    intro y hy
    simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    exact hZV c hc x hx
  obtain ⟨η, hη, hηV⟩ := hKc.exists_cthickening_subset_open R.isOpen hKV
  have hev : ∀ᶠ n in atTop, 0 < n ∧ ∀ c ∈ Z.support, ∀ x ∈ cube q, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • bern n c x ∈ V := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all_finset Z.support).2 fun c hc => ?_)
    obtain ⟨n₀, -, hn₀⟩ := bern_tendsto (hZs c hc).1 hη
    refine eventually_atTop.2 ⟨n₀, fun n hn x hx t ht => hηV ?_⟩
    refine mem_cthickening_of_dist_le _ (c x) _ _ (mem_chainImg hc hx) ?_
    have hb : ‖bern n c x - c x‖ ≤ η := hn₀ n hn x hx
    rw [dist_eq_norm, show (1 - t) • c x + t • bern n c x - c x = t • (bern n c x - c x) by
      simp only [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (bern n c x - c x)]
  filter_upwards [hev] with n ⟨hn, hV⟩
  obtain ⟨T, hid, hT⟩ := htpy (R := R) hn Z hZsa (fun c hc => (hZs c hc).1) hZf hV
  have hbd : fPer ρ (bdry (homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
      (fun c x => toRL (bern n c x)) (fun w => R.π (ofRL w)) Z)) = 0 := by
    set e := homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
      (fun c x => toRL (bern n c x)) (fun w => R.π (ofRL w)) Z
    have hb : bdry e = ∑ c ∈ e.support, e c • bdryCube c := by
      simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hb, fPer_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_homChainW hc
    obtain ⟨H1, H2, H3, -⟩ := hcube_props (R := R) hn (hZsa c₀ hc₀) (hZs c₀ hc₀).1 (hV c₀ hc₀)
    rw [fPer_zsmul, fPer_bdryCube_eq_zero_sas (Pf 𝔇) ρ hW hFW hρs (levelSet_F s) hcl _ H1 H2 H3,
      mul_zero]
  have hTz : fPer ρ T = 0 := by
    unfold fPer Finsupp.sum
    exact Finset.sum_eq_zero fun t ht => by
      obtain ⟨H1, H2, H3⟩ := hT t ht
      show (T t : ℂ) * ∫ x in cube q, fDens ρ t x = 0
      rw [integral_fDens_inFace_sas hz H1 H2 H3, mul_zero]
  have hA : fPer ρ (TrivChains.push ((fun w => R.π (ofRL w)) ∘
      fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) Z) = fPer ρ Z := by
    refine fPer_push_eqOn fun c hc x hx => ?_
    simp only [Function.comp_apply, ofRL_toRL]
    exact R.id _ (hZV c hc x hx) ((hZs c hc).2 x hx)
  have hB : opC (fun c => (fun w => R.π (ofRL w)) ∘ fun x => toRL (bern n c x)) Z =
      TrivChains.push R.π (bernC n Z) := by
    show Finsupp.mapDomain _ Z = Finsupp.mapDomain _ (Finsupp.mapDomain _ Z)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext c x
    simp [ofRL_toRL]
  have h1 := congrArg (fPer ρ) hid
  rw [hbd, fPer_sub, fPer_sub, hTz, hA, hB] at h1
  linear_combination h1

variable (𝔇) in
/-- **The pairing of a general form with face-adapted homologous relative cycles.** A continuous
semialgebraic face-adapted cycle `Z` and a smooth cycle `Z'` of `(F_s, F_s ∩ D)` which are
face-adapted homologous have the same integral against any form on the fibre pair. -/
theorem pairingF : ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ {q : ℕ} (ρ : Form q 𝔇.N), FibForm 𝔇 s ρ →
    ∀ Z Z' : Chain q 𝔇.N, SuppInC Z (𝔇.F s) → (∀ c ∈ Z.support, SA Uℝ c) →
      BdryInFaces 𝔇 q Z → SuppIn Z' (𝔇.F s) → HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' →
      fPer ρ Z = fPer ρ Z' := by
  classical
  obtain ⟨E₂, hE₂, hR⟩ := faceRetrHyp 𝔇
  refine ⟨E₂, hE₂, ?_⟩
  intro s hs q ρ hρ Z Z' hZs hZsa hZf hZ' hh
  obtain ⟨e, d, he, hd, hg, hed⟩ := hh
  have hρ' := hρ
  obtain ⟨W, hW, hFW, hρs, hcl, hz⟩ := hρ'
  have hρc : ContinuousOn ρ W := hρs.continuousOn
  set K := chainImg Z ∪ chainImg e ∪ chainImg d ∪ chainImg Z' with hKdef
  have hKc : IsCompact K := ((isCompact_chainImg hZs).union (isCompact_chainImg he)).union
    (isCompact_chainImg hd) |>.union (isCompact_chainImg (suppInC_of_suppIn hZ'))
  have hKF : K ⊆ 𝔇.F s := by
    rintro y (((hy | hy) | hy) | hy)
    · exact chainImg_sub hZs hy
    · exact chainImg_sub he hy
    · exact (chainImg_sub hd hy).2
    · exact chainImg_sub (suppInC_of_suppIn hZ') hy
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR s hs K hKc hKF
  have hZV : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inl (Or.inl (Or.inl (mem_chainImg hc hx))))
  have hdV : ∀ c ∈ d.support, ∀ x ∈ cube q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inl (Or.inr (mem_chainImg hc hx)))
  have hZ'V : ∀ c ∈ Z'.support, ∀ x ∈ cube q, c x ∈ V := fun c hc x hx =>
    hKV (Or.inr (mem_chainImg hc hx))
  have hπ : ContDiff ℝ (⊤ : ℕ∞) R.π := R.smooth
  -- the eventual statements
  have hev_e := eventually_bern_mem e.support (isCompact_chainImg he) R.isOpen
    (fun y hy => hKV (Or.inl (Or.inl (Or.inr hy))))
    fun c hc => ⟨(he c hc).1, fun x hx => mem_chainImg hc hx⟩
  have hev_d := eventually_bern_mem d.support (isCompact_chainImg hd) R.isOpen
    (fun y hy => hKV (Or.inl (Or.inr hy)))
    fun c hc => ⟨(hd c hc).1, fun x hx => mem_chainImg hc hx⟩
  have hev_core := coreF R hρ Z hZs hZsa hZf hZV
  set Sn : ℕ → Chain q 𝔇.N → Chain q 𝔇.N :=
    fun n X => TrivChains.push R.π (bernC n X) with hSn
  have hid : ∀ n, 0 < n → Sn n Z - Sn n Z' =
      bdry (TrivChains.push R.π (bernC n e)) + Sn n d := fun n hn => by
    simp only [hSn]
    rw [← map_sub, ← map_sub, hed, map_add, map_add, ← bdry_bernC n hn, push_bdry]
  -- Stokes for the smoothed `e`
  have hstokes : ∀ n, (∀ c ∈ e.support, ∀ x ∈ cube (q + 1), bern n c x ∈ V) →
      fPer ρ (bdry (TrivChains.push R.π (bernC n e))) = 0 := fun n hn => by
    refine fPer_bdry_eq_zero_closed (Pf 𝔇) ρ hW hFW (hρs.of_le (by simp)) (levelSet_F s) hcl _
      fun c' hc' => ?_
    obtain ⟨c'', hc'', rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc''
    exact ⟨hπ.comp (contDiff_bern n c), fun x hx => R.mem _ (hn c hc x hx)⟩
  -- the relative term
  have hdlim : Tendsto (fun n => fPer ρ (Sn n d)) atTop (𝓝 0) := by
    simp only [hSn, fPer_push_bernC]
    rw [show (0 : ℂ) = ∑ c ∈ d.support, (d c : ℂ) * 0 by simp]
    refine tendsto_finsetSum _ fun c hc => (Tendsto.const_mul _ ?_)
    rcases hg c hc with hface | hsm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_d, eventually_gt_atTop 0] with n hn hn0
      obtain ⟨j, ε, hε, -, hj⟩ := inFace_bern hface n hn0
      refine (integral_fDens_D hW hFW hρc hz (hπ.comp (contDiff_bern n c)) fun x hx => ?_).symm
      have hb := hn c hc x hx
      have hF := R.mem _ hb
      refine ⟨⟨hF.1, j, ?_⟩, hF⟩
      have := R.face _ hb j ε hε (hj x)
      simp only [Function.comp_apply, this]
      exact hε
    · obtain ⟨c₁, hsm, hceq⟩ := hsm
      have h0 : ∫ x in cube q, fDens ρ c₁ x = 0 :=
        integral_fDens_D hW hFW hρc hz hsm fun x hx => by
          rw [← hceq hx]; exact ⟨((hd c hc).2 x hx).1, ((hd c hc).2 x hx).2⟩
      rw [← h0]
      refine (integral_bern_tendstoF R hW hFW hρc (hsm.of_le (by simp)) fun x hx => by
        rw [← hceq hx]; exact ⟨((hd c hc).2 x hx).2, hdV c hc x hx⟩).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [bern_eqOn hceq n hn]
  have hZ'lim : Tendsto (fun n => fPer ρ (Sn n Z')) atTop (𝓝 (fPer ρ Z')) := by
    simp only [hSn, fPer_push_bernC]
    exact tendsto_finsetSum _ fun c hc =>
      (integral_bern_tendstoF R hW hFW hρc ((hZ' c hc).1.of_le (by simp))
        fun x hx => ⟨(hZ' c hc).2 x hx, hZ'V c hc x hx⟩).const_mul _
  have h1 : Tendsto (fun n => fPer ρ (Sn n Z) - fPer ρ (Sn n Z')) atTop
      (𝓝 (fPer ρ Z - fPer ρ Z')) := by
    refine Tendsto.sub (tendsto_const_nhds.congr' ?_) hZ'lim
    filter_upwards [hev_core] with n hn
    exact hn.symm
  have h2 : Tendsto (fun n => fPer ρ (Sn n Z) - fPer ρ (Sn n Z')) atTop (𝓝 0) := by
    refine hdlim.congr' ?_
    filter_upwards [hev_e, eventually_gt_atTop 0] with n hn hn0
    rw [← fPer_sub, hid n hn0, fPer_add, hstokes n hn, zero_add]
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

variable (𝔇) in
/-- **`pairingF` for subdivided homology** (`HomCS`). -/
theorem pairingFS : ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ {q : ℕ} (ρ : Form q 𝔇.N),
    FibForm 𝔇 s ρ → ∀ Z Z' : Chain q 𝔇.N, SuppInC Z (𝔇.F s) → (∀ c ∈ Z.support, SA Uℝ c) →
      BdryInFaces 𝔇 q Z → SuppIn Z' (𝔇.F s) → HomCS 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' →
      fPer ρ Z = fPer ρ Z' := by
  obtain ⟨E, hE, hP⟩ := pairingF 𝔇
  refine ⟨E, hE, fun s hs q ρ hρ Z Z' hZs hZsa hZf hZ' ⟨k, hh⟩ => ?_⟩
  rw [hP s hs ρ hρ Z _ hZs hZsa hZf (suppIn_Sd_iter k hZ') hh]
  obtain ⟨W, hW, hFW, hρs, -, -⟩ := hρ
  exact fPer_Sd_iter k fun c hc => continuousOn_fDens (hZ' c hc).1 hρs.continuousOn
    fun x hx => hFW ((hZ' c hc).2 x hx)

end FormPair

end SemialgMoments.ArithVar.VarN
