module

public import SemialgMoments.Families.FormComp
public import SemialgMoments.Families.Susp

/-!
# The complement pair as a fibre pair of the suspension

For the suspension `𝔖 = susp 𝔇 c₀` (coordinates `(y, w, v)`, `v (w + c₀ - U(y)) = 1`, observable
`w + c₀`) the projection `π(y, w, v) = y` maps `F'_s` onto `Y ∖ F_s`, with inverse
`ι_s(y) = (y, s - c₀, 1/(s - U(y)))` (smoothed by `chiD δ` away from `F_s`).

* `pushX`: push-forward of chains between different ambient dimensions.
* `prR`, `pbF ρ = π^* ρ`, `ιd c₀ s δ`.
* membership: `F'_s → Y ∖ F_s`, `Y ∖ F_s → F'_s`, faces (`mem_YF_of_F`, `ιd_mem_F`, …).
* **`fibForm_pb`**: a form on the complement pair pulls back to a form on the fibre pair of `𝔖`.
* **`zCoeffs_pb`**: semialgebraic `z`-coefficients pull back.
* **`fPer_pb_pushX`**: `∫_{ι_s Z} π^* ρ = ∫_Z ρ`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair FormSA RayTop TrivChains TrivHyp CubeDatum HomTransport
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

/-! ## Push-forward between ambient dimensions -/

section pushX

variable {q N N' : ℕ}

/-- Push-forward of chains along `f : ℂ^N → ℂ^{N'}`. -/
def pushX (f : (Fin N → ℂ) → (Fin N' → ℂ)) : Chain q N →+ Chain q N' :=
  Finsupp.mapDomain.addMonoidHom fun c => f ∘ c

theorem pushX_single (f : (Fin N → ℂ) → (Fin N' → ℂ)) (c : Cub q N) (n : ℤ) :
    pushX f (Finsupp.single c n) = Finsupp.single (f ∘ c) n := by
  simp [pushX]

theorem mem_support_pushX {f : (Fin N → ℂ) → (Fin N' → ℂ)} {Z : Chain q N}
    {c' : Cub q N'} (h : c' ∈ (pushX f Z).support) : ∃ c ∈ Z.support, c' = f ∘ c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem pushX_bdry (f : (Fin N → ℂ) → (Fin N' → ℂ)) (Z : Chain (q + 1) N) :
    pushX f (bdry Z) = bdry (pushX f Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n =>
    rw [bdry_single', pushX_single, bdry_single', map_zsmul]
    congr 1
    simp only [bdryCube, map_sum, map_zsmul, map_sub, pushX_single]
    rfl

theorem pushX_comp {N'' : ℕ} (g : (Fin N' → ℂ) → (Fin N'' → ℂ)) (f : (Fin N → ℂ) → (Fin N' → ℂ))
    (Z : Chain q N) : pushX g (pushX f Z) = pushX (g ∘ f) Z := by
  simp only [pushX, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
  rfl

theorem push_eq_pushX (f : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain q N) :
    TrivChains.push f Z = pushX f Z := rfl

theorem pushX_id (Z : Chain q N) : pushX id Z = Z := TrivChains.push_id Z

theorem suppIn_pushX {Z : Chain q N} {S : Set (Fin N → ℂ)} {T : Set (Fin N' → ℂ)}
    (h : SuppIn Z S) {f : (Fin N → ℂ) → (Fin N' → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfST : ∀ y ∈ S, f y ∈ T) : SuppIn (pushX f Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_pushX hc'
  exact ⟨hf.comp (h c hc).1, fun x hx => hfST _ ((h c hc).2 x hx)⟩

theorem relCycle_pushX {Z : Chain q N} {S K : Set (Fin N → ℂ)} {T : Set (Fin N' → ℂ)}
    (hZK : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) (hZ : RelCycle q Z S)
    {f : (Fin N → ℂ) → (Fin N' → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfT : ∀ y ∈ S ∩ K, f y ∈ T) :
    RelCycle q (pushX f Z) T := by
  cases q with
  | zero => trivial
  | succ q =>
    change SuppIn (bdry (pushX f Z)) T
    rw [← pushX_bdry]
    refine suppIn_pushX (S := S ∩ K) (fun c hc => ⟨(hZ c hc).1, fun x hx =>
      ⟨(hZ c hc).2 x hx, ?_⟩⟩) hf hfT
    obtain ⟨c₀, hc₀, i, b, rfl⟩ := mem_support_bdry hc
    exact hZK c₀ hc₀ _ (insertNth_mem_cube i (ev_mem b) hx)

theorem fPer_pushX (ρ : Form q N') (f : (Fin N → ℂ) → (Fin N' → ℂ)) (Z : Chain q N) :
    fPer ρ (pushX f Z) = ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, fDens ρ (f ∘ c) x := by
  have hp : pushX f Z = Finsupp.mapDomain (fun c => f ∘ c) Z := rfl
  rw [hp]
  unfold fPer
  rw [Finsupp.sum_mapDomain_index (f := fun c => f ∘ c) (s := Z)
    (h := fun c n => (n : ℂ) * ∫ x in cube q, fDens ρ c x) (by simp)
    (by intros; push_cast; ring)]
  rfl

theorem fPer_eq_sum (ρ : Form q N) (Z : Chain q N) :
    fPer ρ Z = ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube q, fDens ρ c x := rfl

end pushX

/-! ## Projection, pull-back, inverse -/

variable (𝔇 : CubeDatum)

/-- The projection `(y, w, v) ↦ y`, complex linear. -/
def prL : (Fin 𝔇.N' → ℂ) →L[ℂ] (Fin 𝔇.N → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (𝔇.sι a)

/-- The projection, real linear. -/
def prR : (Fin 𝔇.N' → ℂ) →L[ℝ] (Fin 𝔇.N → ℂ) := (prL 𝔇).restrictScalars ℝ

variable {𝔇}

@[simp] theorem prR_apply (y' : Fin 𝔇.N' → ℂ) : prR 𝔇 y' = fun a => y' (𝔇.sι a) := rfl

@[simp] theorem prR_slift (y : Fin 𝔇.N → ℂ) (w v : ℂ) : prR 𝔇 (𝔇.slift y w v) = y :=
  slift_comp y w v

variable (𝔇) in
/-- The pull-back `π^* ρ`. -/
def pbF {q : ℕ} (ρ : Form q 𝔇.N) : Form q 𝔇.N' := fun y' =>
  (ρ (prR 𝔇 y')).compContinuousLinearMap (prR 𝔇)

theorem pbF_apply {q : ℕ} (ρ : Form q 𝔇.N) (y' : Fin 𝔇.N' → ℂ) (w : Fin q → Fin 𝔇.N' → ℂ) :
    pbF 𝔇 ρ y' w = ρ (prR 𝔇 y') (fun j => prR 𝔇 (w j)) := rfl

variable (𝔇) in
/-- The inverse `y ↦ (y, s - c₀, 1/(s - U(y)))`, smoothed by `chiD δ`. -/
def ιd (c₀ : ℕ) (s : ℂ) (δ : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N' → ℂ :=
  𝔇.slift y (s - c₀) (chiD δ (s - eval y 𝔇.U))

theorem contDiff_ιd (c₀ : ℕ) (s : ℂ) (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ιd 𝔇 c₀ s δ) :=
  contDiff_slift contDiff_id contDiff_const
    ((contDiff_chiD δ).comp (contDiff_const.sub (contDiff_evalR 𝔇.U)))

@[simp] theorem prR_ιd (c₀ : ℕ) (s : ℂ) (δ : ℝ) (y : Fin 𝔇.N → ℂ) :
    prR 𝔇 (ιd 𝔇 c₀ s δ y) = y := prR_slift _ _ _

theorem prR_comp_ιd (c₀ : ℕ) (s : ℂ) (δ : ℝ) : prR 𝔇 ∘ ιd 𝔇 c₀ s δ = id :=
  funext fun y => prR_ιd c₀ s δ y

/-! ## Membership -/

variable {c₀ : ℕ} {hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀}

theorem eval_rename_sι (y' : Fin 𝔇.N' → ℂ) (p : MvPolynomial (Fin 𝔇.N) ℂ) :
    eval y' (rename 𝔇.sι p) = eval (prR 𝔇 y') p := by
  rw [eval_rename]; rfl

theorem susp_F_iff {s : ℂ} {y' : Fin 𝔇.N' → ℂ} :
    y' ∈ (𝔇.susp c₀ hc₀).F s ↔ (∀ i, eval (prR 𝔇 y') (𝔇.eqs i) = 0) ∧
      y' 𝔇.iv * (y' 𝔇.iw + c₀ - eval (prR 𝔇 y') 𝔇.U) - 1 = 0 ∧
      eval (prR 𝔇 y') 𝔇.h ≠ 0 ∧ y' 𝔇.iw + c₀ = s := by
  show ((∀ i, eval y' (𝔇.seqs c₀ i) = 0) ∧ eval y' (rename 𝔇.sι 𝔇.h) ≠ 0) ∧
    eval y' (X 𝔇.iw + C (c₀ : ℂ)) = s ↔ _
  simp only [Fin.forall_fin_succ', seqs, Fin.lastCases_castSucc, Fin.lastCases_last,
    eval_rename_sι, map_sub, map_mul, map_add, eval_X, eval_C, map_one]
  tauto

theorem mem_YF_of_F {s : ℂ} {y' : Fin 𝔇.N' → ℂ} (h : y' ∈ (𝔇.susp c₀ hc₀).F s) :
    prR 𝔇 y' ∈ YF 𝔇 s := by
  obtain ⟨he, hv, hh, hw⟩ := susp_F_iff.1 h
  refine ⟨⟨he, hh⟩, fun hU => ?_⟩
  rw [hw, hU, sub_self, mul_zero, zero_sub] at hv
  exact one_ne_zero (neg_eq_zero.1 hv)

theorem iw_of_F {s : ℂ} {y' : Fin 𝔇.N' → ℂ} (h : y' ∈ (𝔇.susp c₀ hc₀).F s) :
    y' 𝔇.iw = s - c₀ := by
  have := (susp_F_iff.1 h).2.2.2
  rw [← this]; ring

theorem iv_of_F {s : ℂ} {y' : Fin 𝔇.N' → ℂ} (h : y' ∈ (𝔇.susp c₀ hc₀).F s) :
    y' 𝔇.iv = (s - eval (prR 𝔇 y') 𝔇.U)⁻¹ := by
  obtain ⟨-, hv, -, hw⟩ := susp_F_iff.1 h
  rw [hw] at hv
  have hne : s - eval (prR 𝔇 y') 𝔇.U ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_sub] at hv; exact one_ne_zero (neg_eq_zero.1 hv)
  exact eq_inv_of_mul_eq_one_left (by linear_combination hv)

theorem ιd_mem_F {s : ℂ} {δ : ℝ} (hδ : 0 < δ) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    (hm : δ ≤ ‖s - eval y 𝔇.U‖) : ιd 𝔇 c₀ s δ y ∈ (𝔇.susp c₀ hc₀).F s := by
  have hne : s - eval y 𝔇.U ≠ 0 := by
    intro h; rw [h, norm_zero] at hm; linarith
  refine susp_F_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · simpa [ιd] using hy.1
  · simp only [ιd, prR_slift, slift_iv, slift_iw, chiD_eq hδ hm]
    rw [show s - (c₀ : ℂ) + c₀ - eval y 𝔇.U = s - eval y 𝔇.U by ring, inv_mul_cancel₀ hne,
      sub_self]
  · simpa [ιd] using hy.2
  · simp [ιd]

theorem ιd_prR {s : ℂ} {δ : ℝ} (hδ : 0 < δ) {y' : Fin 𝔇.N' → ℂ}
    (hy : y' ∈ (𝔇.susp c₀ hc₀).F s) (hm : δ ≤ ‖s - eval (prR 𝔇 y') 𝔇.U‖) :
    ιd 𝔇 c₀ s δ (prR 𝔇 y') = y' := by
  funext a
  induction a using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last =>
      have := iw_of_F hy
      simp only [ιd, slift_w]
      exact this.symm
    | cast i₀ =>
      simp only [ιd, slift_z, prR_apply, sι_left]
  | right j =>
    induction j using Fin.lastCases with
    | last =>
      have := iv_of_F hy
      simp only [ιd, slift, Fin.addCases_right, Fin.lastCases_last, chiD_eq hδ hm]
      exact this.symm
    | cast j₀ =>
      simp only [ιd, slift, Fin.addCases_right, Fin.lastCases_castSucc, prR_apply, sι_right]

theorem susp_z_castSucc (y' : Fin 𝔇.N' → ℂ) (i : Fin (𝔇.q + 1)) :
    (𝔇.susp c₀ hc₀).z y' (Fin.castSucc i) = 𝔇.z (prR 𝔇 y') i := by
  show y' (Fin.castAdd (𝔇.k + 1) (Fin.castSucc i)) = y' (𝔇.sι (Fin.castAdd 𝔇.k i))
  rw [sι_left]

theorem susp_z_last (y' : Fin 𝔇.N' → ℂ) :
    (𝔇.susp c₀ hc₀).z y' (Fin.last _) = y' 𝔇.iw := rfl

theorem mem_DF_of_DF {s : ℂ} (hs : s - c₀ ≠ 0 ∧ s - c₀ ≠ 1) {y' : Fin 𝔇.N' → ℂ}
    (h : y' ∈ (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s) : prR 𝔇 y' ∈ DF 𝔇 s := by
  have hY := mem_YF_of_F h.2
  obtain ⟨-, i, hi⟩ := h.1
  refine ⟨⟨hY.1, ?_⟩, hY.2⟩
  induction i using Fin.lastCases with
  | last =>
    rw [susp_z_last, iw_of_F h.2] at hi
    exact absurd hi (not_or.2 hs)
  | cast i₀ =>
    rw [susp_z_castSucc] at hi
    exact ⟨i₀, hi⟩

theorem ιd_mem_DF {s : ℂ} {δ : ℝ} (hδ : 0 < δ) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.D)
    (hm : δ ≤ ‖s - eval y 𝔇.U‖) :
    ιd 𝔇 c₀ s δ y ∈ (𝔇.susp c₀ hc₀).D ∩ (𝔇.susp c₀ hc₀).F s := by
  have hF := ιd_mem_F (hc₀ := hc₀) hδ hy.1 hm
  refine ⟨⟨hF.1, ?_⟩, hF⟩
  obtain ⟨i, hi⟩ := hy.2
  refine ⟨Fin.castSucc i, ?_⟩
  rw [susp_z_castSucc, prR_ιd]
  exact hi

/-! ## Tangent vectors -/

theorem polyD_rename (p : MvPolynomial (Fin 𝔇.N) ℂ) (y' w' : Fin 𝔇.N' → ℂ) :
    LerayCalc.polyD (rename 𝔇.sι p) y' w' = LerayCalc.polyD p (prR 𝔇 y') (prR 𝔇 w') := by
  have h1 := LerayCalc.hasFDerivAt_eval (rename 𝔇.sι p) y'
  have h2 : HasFDerivAt (fun y' => eval (prL 𝔇 y') p)
      ((LerayCalc.polyD p (prL 𝔇 y')).comp (prL 𝔇)) y' :=
    (LerayCalc.hasFDerivAt_eval p (prL 𝔇 y')).comp y' (prL 𝔇).hasFDerivAt
  have he : (fun y' => eval y' (rename 𝔇.sι p)) = fun y' => eval (prL 𝔇 y') p :=
    funext fun y' => by rw [eval_rename]; rfl
  rw [he] at h1
  exact congrArg (fun L : (Fin 𝔇.N' → ℂ) →L[ℂ] ℂ => L w') (h1.unique h2)

theorem tanP_prR {y' w' : Fin 𝔇.N' → ℂ} (h : TanP (Pf (𝔇.susp c₀ hc₀)) y' w') :
    TanP 𝔇.eqs (prR 𝔇 y') (prR 𝔇 w') := by
  intro i
  have := h (Sum.inl (Fin.castSucc i))
  simp only [Pf, Sum.elim_inl, seqs, Fin.lastCases_castSucc] at this
  rwa [polyD_rename] at this

/-! ## Forms -/

theorem zc_susp_castSucc (i : Fin (𝔇.q + 1)) :
    zc (𝔇.susp c₀ hc₀) (Fin.castSucc i) = 𝔇.sι (zc 𝔇 i) := by
  simp only [zc, sι_left]

theorem zc_susp_last : zc (𝔇.susp c₀ hc₀) (Fin.last _) = 𝔇.iw := rfl

theorem contDiffOn_pbF {q : ℕ} {ρ : Form q 𝔇.N} {W : Set (Fin 𝔇.N → ℂ)}
    (hρ : ContDiffOn ℝ ∞ ρ W) : ContDiffOn ℝ ∞ (pbF 𝔇 ρ) (prR 𝔇 ⁻¹' W) := by
  have h1 : ContDiffOn ℝ ∞ (fun y' => ρ (prR 𝔇 y')) (prR 𝔇 ⁻¹' W) :=
    hρ.comp (prR 𝔇).contDiff.contDiffOn fun y' hy' => hy'
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (prR 𝔇)).contDiff.comp_contDiffOn h1

/-- **A form on the complement pair pulls back to a form on the fibre pair of the
suspension.** -/
theorem fibForm_pb {q : ℕ} {s : ℂ} (hs : s - c₀ ≠ 0 ∧ s - c₀ ≠ 1) {ρ : Form q 𝔇.N}
    (hρ : CompForm 𝔇 s ρ) : FibForm (𝔇.susp c₀ hc₀) s (pbF 𝔇 ρ) := by
  obtain ⟨W, hW, hYW, hρs, hcl, hz⟩ := hρ
  refine ⟨prR 𝔇 ⁻¹' W, hW.preimage (prR 𝔇).continuous, fun y' hy' => hYW (mem_YF_of_F hy'),
    contDiffOn_pbF hρs, ?_, ?_⟩
  · intro y' hy' w' hw'
    have hWy : prR 𝔇 y' ∈ W := hYW (mem_YF_of_F hy')
    have hρd : DifferentiableAt ℝ ρ (prR 𝔇 y') :=
      ((hρs.differentiableOn (by simp)) _ hWy).differentiableAt (hW.mem_nhds hWy)
    have hpull := extDeriv_pullback (r := 2) hρd (prR 𝔇).contDiff.contDiffAt (by simp)
    have hfun : pbF 𝔇 ρ = fun x => (ρ (prR 𝔇 x)).compContinuousLinearMap (fderiv ℝ (prR 𝔇) x) :=
      funext fun x => by rw [ContinuousLinearMap.fderiv]; rfl
    rw [hfun, hpull, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.fderiv]
    exact hcl _ (mem_YF_of_F hy') _ fun j => tanP_prR (hw' j)
  · intro y' hy' k ε hε hyk w' hw'
    rw [pbF_apply]
    induction k using Fin.lastCases with
    | last =>
      rw [zc_susp_last, iw_of_F hy'.2] at hyk
      rcases hε with rfl | rfl
      · exact absurd hyk hs.1
      · exact absurd hyk hs.2
    | cast k₀ =>
      rw [zc_susp_castSucc] at hyk
      refine hz _ (mem_DF_of_DF hs hy') k₀ ε hε hyk _ fun j => ⟨tanP_prR (hw' j).1, ?_⟩
      have := (hw' j).2
      rw [zc_susp_castSucc] at this
      exact this

/-! ## Coefficients -/

/-- `dz_i ↦ dz_i`, `dz̄_i ↦ dz̄_i` in the suspension. -/
def lsel (𝔇 : CubeDatum) : Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1) → Fin (𝔇.q + 1 + 1) ⊕ Fin (𝔇.q + 1 + 1) :=
  Sum.map Fin.castSucc Fin.castSucc

theorem zco_lsel (x : Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) (w : Fin 𝔇.N' → ℂ) :
    zco (𝔇.susp c₀ hc₀) (lsel 𝔇 x) w = zco 𝔇 x (prR 𝔇 w) := by
  rcases x with i | i
  · show w (zc (𝔇.susp c₀ hc₀) (Fin.castSucc i)) = w (𝔇.sι (zc 𝔇 i))
    rw [zc_susp_castSucc]
  · show starRingEnd ℂ (w (zc (𝔇.susp c₀ hc₀) (Fin.castSucc i))) =
      starRingEnd ℂ (w (𝔇.sι (zc 𝔇 i)))
    rw [zc_susp_castSucc]

/-- **Semialgebraic `z`-coefficients pull back.** -/
theorem zCoeffs_pb {kp : Set ℝ} {sr : ℝ → ℂ} {J : Set ℝ} {q : ℕ} {ρ : ℝ → Form q 𝔇.N}
    (h : ZCoeffsC 𝔇 kp sr J ρ) :
    ZCoeffs (𝔇.susp c₀ hc₀) kp sr J (fun r => pbF 𝔇 (ρ r)) := by
  classical
  obtain ⟨a, ha, hρ⟩ := h
  refine ⟨fun sel' r y' => ∑ sel, if sel' = lsel 𝔇 ∘ sel then a sel r (prR 𝔇 y') else 0,
    fun sel' => SA.sum fun sel _ => ?_, ?_⟩
  · by_cases hs : sel' = lsel 𝔇 ∘ sel
    · simp only [hs, ite_true]
      have h1 := ha sel
      show SA kp fun p : ℝ × (Fin 𝔇.N' → ℂ) => a sel p.1 (fun m => p.2 (𝔇.sι m))
      sadef
    · simp only [hs, ite_false]
      sadef
  · intro r hr y' hy' w' hw'
    rw [pbF_apply, hρ r hr _ (mem_YF_of_F hy') _ fun j => tanP_prR (hw' j)]
    unfold zForm
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sel _ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Function.comp_apply, zco_lsel]

/-! ## Integrals -/

/-- **`∫_{ι_s Z} π^* ρ = ∫_Z ρ`.** -/
theorem fPer_pb_pushX {q : ℕ} (ρ : Form q 𝔇.N) (s : ℂ) (δ : ℝ) {Z : Chain q 𝔇.N}
    {S : Set (Fin 𝔇.N → ℂ)} (hZ : SuppIn Z S) :
    fPer (pbF 𝔇 ρ) (pushX (ιd 𝔇 c₀ s δ) Z) = fPer ρ Z := by
  rw [fPer_pushX, fPer_eq_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : DifferentiableAt ℝ (ιd 𝔇 c₀ s δ ∘ c) x :=
    ((contDiff_ιd c₀ s δ).comp (hZ c hc).1).differentiable (by simp) x
  show pbF 𝔇 ρ ((ιd 𝔇 c₀ s δ ∘ c) x) (fun j => fderiv ℝ (ιd 𝔇 c₀ s δ ∘ c) x (Pi.single j 1)) =
    ρ (c x) (fun j => fderiv ℝ c x (Pi.single j 1))
  rw [pbF_apply]
  have hc : prR 𝔇 ∘ (ιd 𝔇 c₀ s δ ∘ c) = c := by
    rw [← Function.comp_assoc, prR_comp_ιd]; rfl
  have hD : ∀ v, prR 𝔇 (fderiv ℝ (ιd 𝔇 c₀ s δ ∘ c) x v) = fderiv ℝ c x v := fun v => by
    rw [← ContinuousLinearMap.comp_apply, ← ((prR 𝔇).hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
      hc]
  simp only [Function.comp_apply, prR_ιd, hD]

end FormTransport

end SemialgMoments.ArithVar.VarN
