module

public import SemialgMoments.Families.FibStokesSA
public import SemialgMoments.Families.TriHypProof

/-!
# The single-chain core of the pairing

**`coreHyp 𝔇 : CoreHyp 𝔇`**. For `s ∉ K₀`, a continuous semialgebraic face-adapted relative cycle
`Z` of `(F_s, D ∩ F_s)` and a face retraction `π` near `Z`, the straight-line homotopy
`H_c(t, x) = π((1 - t) c(x) + t bern_n c(x))` (`homCubeW`) satisfies
`∂ H(Z) = π_* Z - π_* bern_n Z - H(∂Z)` (`bdry_homChainW`). Its cubes are smooth images of
continuous semialgebraic maps, so Stokes on the fibre (`fibPerC_bdryCube_eq_zero_sas`) kills
`∂ H(Z)`, and the cubes of `H(∂Z)` lie in single faces, where the residue density vanishes almost
everywhere (`integral_resDens_inFace_sas`). Since `π_* Z = Z` on the cube,
`fibPerC (π_* bern_n Z) = fibPerC Z = perVc Z`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop

open OAI.NumberTheory.Transcendence.Geo
open CubeDatum TrivChains TrivHyp SemialgMoments.Families.Bern FibStokes FibStokesSA ExplLift

local notation "Uℝ" => (Set.univ : Set ℝ)

section general

variable {q N : ℕ}

theorem sa_bw (n ν : ℕ) : SA Uℝ (bw n ν) := by
  have : bw n ν = fun x => (n.choose ν : ℝ) * x ^ ν * (1 - x) ^ (n - ν) := by
    funext x; simp [bw, bernsteinPolynomial]
  rw [this]; sadef

theorem sa_toRL_bern (n : ℕ) (c : Cub q N) : SA Uℝ fun x => toRL (bern n c x) := by
  have hb : ∀ ν, SA Uℝ (bw n ν) := sa_bw n
  have hW : ∀ k : Fin q → Fin (n + 1), SA Uℝ (W n k) := fun k => by
    unfold W; sadef
  have : (fun x => toRL (bern n c x)) =
      fun x => ∑ k : Fin q → Fin (n + 1), W n k x • toRL (c (gp n k)) := by
    funext x; simp [bern, map_sum, map_smul]
  rw [this]
  refine SA.pi fun l => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  sadef

theorem ofRL_conv (t : ℝ) (y y' : Fin N → ℂ) :
    ofRL ((1 - t) • toRL y + t • toRL y') = (1 - t) • y + t • y' := by
  simp [map_add, map_smul, ofRL_toRL]

theorem tail_mem_cube {v : Fin (q + 1) → ℝ} (hv : v ∈ cube (q + 1)) : Fin.tail v ∈ cube q :=
  ⟨fun i => hv.1 i.succ, fun i => hv.2 i.succ⟩

theorem sa_face_cub {c : Cub (q + 1) N} (hc : SA Uℝ c) (i : Fin (q + 1)) (b : Bool) :
    SA Uℝ (face i (ev b) c) :=
  hc.comp (Problem26.S4U.sa_face i (by cases b <;> simp [ev]))

end general

variable {𝔇 : CubeDatum}

/-- A cube lying in one face has zero residue integral, for smooth images of continuous
semialgebraic cubes (`s ∉ K₀`). -/
theorem integral_resDens_inFace_sas {s : ℂ} (hs : s ∉ K₀ 𝔇) {c : Cub 𝔇.q 𝔇.N}
    (hsa : Problem26.S4U.SAS 𝔇.q (𝔇.N + 𝔇.N) fun x => toRL (c x))
    (hF : ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s)
    (hface : InFace 𝔇 c) : ∫ x in cube 𝔇.q, resDens 𝔇 c x = 0 := by
  obtain ⟨i, ε, hε, hz⟩ := hface
  have D := (Problem26.S4U.tame_of_sas hsa).2.some
  have hd : ∀ᵐ x, x ∈ cube 𝔇.q → DifferentiableAt ℝ (fun x => toRL (c x)) x :=
    (ae_restrict_iff' measurableSet_Icc).1 D.ae_diff
  have hO : ∀ᵐ x, x ∈ cube 𝔇.q → x ∈ Problem26.S4.OCube 𝔇.q := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) (Problem26.S4.cube_compl_null _)
    simp only [Set.mem_ofPred_eq, not_imp] at hu
    exact hu
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hd, hO] with x hdx hOx hx
  have hxO := hOx hx
  have hev : ∀ᶠ x' in 𝓝 x, x' ∈ cube 𝔇.q :=
    Filter.eventually_of_mem ((Problem26.S4.isOpen_oCube _).mem_nhds hxO)
      (Problem26.S4.oCube_subset _)
  have hcd : DifferentiableAt ℝ c x := by
    have : c = fun x => ofRL (toRL (c x)) := funext fun x => (ofRL_toRL _).symm
    rw [this]; exact ofRL.differentiableAt.comp x (hdx hx)
  obtain ⟨m, hmi, hm⟩ := exists_grad_ne_of_face 𝔇 (hF x hx).1 (by rw [(hF x hx).2]; exact hs)
    (i := i) (by rw [hz x hx]; exact hε)
  refine resDens_eq_zero_of_deriv 𝔇 hcd (hev.mono fun x' hx' => hF x' hx') i (fun j => ?_) hmi hm
  have : (fun x' => 𝔇.z (c x') i) =ᶠ[𝓝 x] fun _ => ε := hev.mono fun x' hx' => hz x' hx'
  rw [this.fderiv_eq]; simp

theorem integral_resDens_congr_cube {φ ψ : Cub 𝔇.q 𝔇.N} (h : ∀ x ∈ cube 𝔇.q, φ x = ψ x) :
    ∫ x in cube 𝔇.q, resDens 𝔇 φ x = ∫ x in cube 𝔇.q, resDens 𝔇 ψ x := by
  set B : Set (Fin 𝔇.q → ℝ) :=
    Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube 𝔇.q := fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1.le, fun j => (hx j (mem_univ _)).2.le⟩
  have hset : B =ᵐ[volume] Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  rw [show cube 𝔇.q = Icc 0 1 from rfl, ← setIntegral_congr_set hset,
    ← setIntegral_congr_set hset]
  exact setIntegral_congr_fun hBo.measurableSet fun x hx =>
    resDens_congr 𝔇 (Filter.eventually_of_mem (hBo.mem_nhds hx) fun x' hx' => h x' (hBc hx'))

theorem perVc_eq_fibPerC (Z : Chain 𝔇.q 𝔇.N) : perVc 𝔇 Z = fibPerC 𝔇 Z := by
  unfold perVc fibPerC
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  congr 1
  have hVc : (Collapse.Vc : Set (Fin 𝔇.q → ℝ)) =
      Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j) := by
    ext x; simp [Collapse.Vc]
  have hset : (Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j)) =ᵐ[volume]
      Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  rw [hVc]
  exact setIntegral_congr_set hset

theorem fibPerC_push_eqOn {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} {Z : Chain 𝔇.q 𝔇.N}
    (h : ∀ c ∈ Z.support, ∀ x ∈ cube 𝔇.q, f (c x) = c x) :
    fibPerC 𝔇 (TrivChains.push f Z) = fibPerC 𝔇 Z := by
  have hp : TrivChains.push f Z = Finsupp.mapDomain (fun c => f ∘ c) Z := rfl
  rw [hp]
  unfold fibPerC
  rw [Finsupp.sum_mapDomain_index (f := fun c => f ∘ c) (s := Z)
    (h := fun c n => (n : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x) (by simp)
    (by intros; push_cast; ring)]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [integral_resDens_congr_cube (φ := f ∘ c) (ψ := c) fun x hx => h c hc x hx]

section htpy

variable (n : ℕ) {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)

/-- The straight-line homotopy from `c` to `bern_n c`, retracted by `π`. -/
abbrev hcube {p : ℕ} (c : Cub p 𝔇.N) : Cub (p + 1) 𝔇.N :=
  homCubeW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) (fun c x => toRL (bern n c x))
    (fun w => R.π (ofRL w)) c

variable {n R}

theorem hcube_props {p : ℕ} (hn : 0 < n) {c : Cub p 𝔇.N} (hsa : SA Uℝ c)
    (hc : ContinuousOn c (cube p))
    (hV : ∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • c x + t • bern n c x ∈ V) :
    Problem26.S4U.SAS (p + 1) (𝔇.N + 𝔇.N) (fun v => toRL (hcube n R c v)) ∧
      ContinuousOn (hcube n R c) (cube (p + 1)) ∧
      (∀ v ∈ cube (p + 1), hcube n R c v ∈ 𝔇.F s) ∧
      (InFace 𝔇 c → InFace 𝔇 (hcube n R c)) := by
  set h : (Fin (p + 1) → ℝ) → Fin (𝔇.N + 𝔇.N) → ℝ := fun v =>
    (1 - v 0) • toRL (c (Fin.tail v)) + v 0 • toRL (bern n c (Fin.tail v)) with hh
  have hhc : hcube n R c = fun v => R.π (ofRL (h v)) := rfl
  have h1 : SA Uℝ fun x => toRL (c x) := sa_toRL.comp hsa
  have h2 := sa_toRL_bern n c
  have hsah : SA Uℝ h := by
    refine SA.pi fun l => ?_
    simp only [hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.tail]
    sadef
  have hmaps : MapsTo Fin.tail (cube (p + 1)) (cube p) := fun v hv => tail_mem_cube hv
  have hct : ContinuousOn (Fin.tail : (Fin (p + 1) → ℝ) → Fin p → ℝ) (cube (p + 1)) :=
    (continuous_pi fun i => continuous_apply i.succ).continuousOn
  have hconth : ContinuousOn h (cube (p + 1)) := by
    refine ContinuousOn.add ?_ ?_
    · exact ((continuous_const.sub (continuous_apply 0)).continuousOn).smul
        (toRL.continuous.comp_continuousOn (hc.comp hct hmaps))
    · exact (continuous_apply 0).continuousOn.smul (toRL.continuous.comp_continuousOn
        ((contDiff_bern n c).continuous.comp_continuousOn hct))
  have hmemV : ∀ v ∈ cube (p + 1), ofRL (h v) ∈ V := fun v hv => by
    rw [hh, ofRL_conv]
    exact hV _ (tail_mem_cube hv) _ ⟨hv.1 0, hv.2 0⟩
  refine ⟨⟨𝔇.N + 𝔇.N, h, fun w => toRL (R.π (ofRL w)), hsah, hconth,
    toRL.contDiff.comp (R.smooth.comp ofRL.contDiff), rfl⟩, ?_, fun v hv => ?_, fun hf => ?_⟩
  · exact R.smooth.continuous.comp_continuousOn (ofRL.continuous.comp_continuousOn hconth)
  · rw [hhc]; exact R.mem _ (hmemV v hv)
  · obtain ⟨j, ε, hε, hcj, hbj⟩ := inFace_bern hf n hn
    refine ⟨j, ε, hε, fun v hv => ?_⟩
    rw [hhc]
    refine R.face _ (hmemV v hv) j ε hε ?_
    rw [hh, ofRL_conv]
    have e1 := hcj _ (tail_mem_cube hv)
    have e2 := hbj (Fin.tail v)
    simp only [CubeDatum.z] at e1 e2 ⊢
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e1, e2, ← add_smul]
    simp

/-- The chain identity of the homotopy, with the boundary term in faces. -/
theorem htpy {q : ℕ} (hn : 0 < n) (Z : Chain q 𝔇.N) (hsa : ∀ c ∈ Z.support, SA Uℝ c)
    (hZs : ∀ c ∈ Z.support, ContinuousOn c (cube q)) (hf : BdryInFaces 𝔇 q Z)
    (hV : ∀ c ∈ Z.support, ∀ x ∈ cube q, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • bern n c x ∈ V) :
    ∃ T : Chain q 𝔇.N,
      bdry (homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) (fun c x => toRL (bern n c x))
        (fun w => R.π (ofRL w)) Z) =
        TrivChains.push ((fun w => R.π (ofRL w)) ∘ fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) Z -
        opC (fun c => (fun w => R.π (ofRL w)) ∘ fun x => toRL (bern n c x)) Z - T ∧
      ∀ t ∈ T.support, Problem26.S4U.SAS q (𝔇.N + 𝔇.N) (fun x => toRL (t x)) ∧
        (∀ x ∈ cube q, t x ∈ 𝔇.F s) ∧ InFace 𝔇 t := by
  cases q with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    rw [sub_zero]
    exact bdry_homChainW0 (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
      (fun c x => toRL (bern n c x)) (fun w => R.π (ofRL w)) Z
  | succ p =>
    have hG : ∀ {p : ℕ} (c : Cub (p + 1) 𝔇.N) (i : Fin (p + 1)) (b : Bool),
        (fun x => (toRL (bern n c (Fin.insertNth i (ev b) x)) : Fin (𝔇.N + 𝔇.N) → ℝ)) =
          fun x => toRL (bern n (face i (ev b) c) x) := by
      intro p c i b; funext x; rw [← face_bern n hn c i b]; rfl
    refine ⟨homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) (fun c x => toRL (bern n c x))
      (fun w => R.π (ofRL w)) (bdry Z),
      bdry_homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
        (fun c x => toRL (bern n c x)) hG (fun w => R.π (ofRL w)) Z, ?_⟩
    · intro t ht
      obtain ⟨c', hc', rfl⟩ := mem_support_homChainW ht
      obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
      have hbf : bern n (face i (ev b) c) = face i (ev b) (bern n c) :=
        (face_bern n hn c i b).symm
      obtain ⟨H1, -, H3, H4⟩ := hcube_props (R := R) hn (sa_face_cub (hsa c hc) i b)
        (continuousOn_face (hZs c hc) i (ev_mem b)) (fun x hx t ht => by
          rw [hbf]
          exact hV c hc _ (insertNth_mem_cube i (ev_mem b) hx) t ht)
      exact ⟨H1, H3, H4 (hf _ hc')⟩

end htpy

/-- **The single-chain core of the pairing.** -/
theorem coreHyp (𝔇 : CubeDatum) : CoreHyp 𝔇 := by
  classical
  refine ⟨K₀ 𝔇, K₀_finite 𝔇, fun s hs Z hZ hZsa hZf V R hZV => ?_⟩
  have hZs : SuppInC Z (𝔇.F s) := hZ.supp
  -- the homotopy stays in `V`
  have hKc : IsCompact (chainImg Z) := isCompact_chainImg hZs
  have hKV : chainImg Z ⊆ V := by
    intro y hy
    simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    exact hZV c hc x hx
  obtain ⟨η, hη, hηV⟩ := hKc.exists_cthickening_subset_open R.isOpen hKV
  have hev : ∀ᶠ n in atTop, 0 < n ∧ ∀ c ∈ Z.support, ∀ x ∈ cube 𝔇.q, ∀ t ∈ Icc (0 : ℝ) 1,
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
  have hF : ∀ y ∈ 𝔇.F s, y ∈ 𝔇.Y ∧ MvPolynomial.eval y 𝔇.U = s := fun y hy => hy
  -- the four terms
  have hbd : fibPerC 𝔇 (bdry (homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
      (fun c x => toRL (bern n c x)) (fun w => R.π (ofRL w)) Z)) = 0 := by
    set e := homChainW (fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ))
      (fun c x => toRL (bern n c x)) (fun w => R.π (ofRL w)) Z
    have hb : bdry e = ∑ c ∈ e.support, e c • bdryCube c := by
      simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hb, fibPerC_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c₀, hc₀, rfl⟩ := mem_support_homChainW hc
    obtain ⟨H1, H2, H3, -⟩ := hcube_props (R := R) hn (hZsa c₀ hc₀) (hZs c₀ hc₀).1 (hV c₀ hc₀)
    rw [fibPerC_zsmul, fibPerC_bdryCube_eq_zero_sas s _ H1 H2 fun v hv =>
      ⟨(H3 v hv).1, (H3 v hv).2, gradSq_ne_zero_of 𝔇 (H3 v hv).1 (by rw [(H3 v hv).2]; exact hs)⟩,
      mul_zero]
  have hTz : fibPerC 𝔇 T = 0 := by
    unfold fibPerC Finsupp.sum
    exact Finset.sum_eq_zero fun t ht => by
      obtain ⟨H1, H2, H3⟩ := hT t ht
      show (T t : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 t x = 0
      rw [integral_resDens_inFace_sas hs H1 (fun x hx => H2 x hx) H3, mul_zero]
  have hA : fibPerC 𝔇 (TrivChains.push ((fun w => R.π (ofRL w)) ∘
      fun y => (toRL y : Fin (𝔇.N + 𝔇.N) → ℝ)) Z) = fibPerC 𝔇 Z := by
    refine fibPerC_push_eqOn fun c hc x hx => ?_
    simp only [Function.comp_apply, ofRL_toRL]
    exact R.id _ (hZV c hc x hx) ((hZs c hc).2 x hx)
  have hB : opC (fun c => (fun w => R.π (ofRL w)) ∘ fun x => toRL (bern n c x)) Z =
      TrivChains.push R.π (bernC n Z) := by
    show Finsupp.mapDomain _ Z = Finsupp.mapDomain _ (Finsupp.mapDomain _ Z)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext c x
    simp [ofRL_toRL]
  have h1 := congrArg (fibPerC 𝔇) hid
  rw [hbd, sub_eq_add_neg, sub_eq_add_neg, fibPerC_add, fibPerC_add, fibPerC_neg, fibPerC_neg,
    hTz, hA, hB] at h1
  rw [perVc_eq_fibPerC]
  linear_combination h1

end SemialgMoments.ArithVar.VarN.RayTop

namespace SemialgMoments.ArithVar.VarN.RayTop

/-- **The variation inclusion** from Lemma lift and the tube decomposition alone. -/
theorem varInclusion_all_of_lift_tube (hL : ∀ n, LiftHyp n)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_of_core_noOS hL hTube coreHyp

end SemialgMoments.ArithVar.VarN.RayTop
