module

public import SemialgMoments.New.ArithVarNLine

/-!
# The line datum: `LocSysHyp lineDatum`

For `lineDatum` (`Y = ℂ`, `U = z`, `b = 1`, `σ(x) = x`, `D = {0, 1}`), the period germs `Bper`
form a local system on `ℂ ∖ {0, 1}`: `locSysHyp_line`.

* The endpoint character `chiE G Z = Σ_c n_c (G(c(0)) - G(c(1)))` kills boundaries and chains in
  `D`, so it agrees on all chains homologous to `σ` relative to `D`.
* For one smooth path `γ` avoiding `s`, `exp ∫_0^1 γ'/(s - γ) = (s - γ(0))/(s - γ(1))`; hence
  `exp (per Z s) = s/(s-1)` for every admissible `Z` (`exp_per_eq`).
* `per Z` is continuous where `Z` avoids the fibres, so `per Z - L ∈ 2πiℤ` is locally constant
  for a local branch `L` of `log (s/(s-1))` (`per_eventuallyEq_branch`).
* Conversely `L + 2πin` is realised near any `s' ∉ {0, 1}` by a path from `0` to `1` avoiding `s'`
  plus a multiple of a circle around `s'` (`bper_branch`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

namespace LineLS

/-! ## Chains on the line -/

/-- The endpoint character of a `1`-chain in `ℂ¹`, with values in an additive group. -/
def chiE {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) : Chain 1 1 →+ A :=
  Finsupp.liftAddHom fun c => zmultiplesHom A (G (c fun _ => 0) - G (c fun _ => 1))

theorem chiE_single {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) (c : Cub 1 1) (n : ℤ) :
    chiE G (Finsupp.single c n) = n • (G (c fun _ => 0) - G (c fun _ => 1)) := by
  simp [chiE]

theorem bdry_single {q N : ℕ} (c : Cub (q + 1) N) (n : ℤ) :
    bdry (Finsupp.single c n) = n • bdryCube c := by
  simp [bdry]

theorem face0 {N : ℕ} (ε : ℝ) (c : Cub 2 N) : face 0 ε c = fun x => c ![ε, x 0] := by
  funext x
  simp only [face]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem face1 {N : ℕ} (ε : ℝ) (c : Cub 2 N) : face 1 ε c = fun x => c ![x 0, ε] := by
  funext x
  simp only [face]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem bdryCube_two {N : ℕ} (c : Cub 2 N) : bdryCube c =
    (Finsupp.single (fun x => c ![0, x 0]) 1 - Finsupp.single (fun x => c ![1, x 0]) 1) -
    (Finsupp.single (fun x => c ![x 0, 0]) 1 - Finsupp.single (fun x => c ![x 0, 1]) 1) := by
  rw [bdryCube, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  rw [face0, face0, face1, face1]
  abel

theorem chiE_bdry {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) (e : Chain 2 1) :
    chiE G (bdry e) = 0 := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single c n =>
    rw [bdry_single, map_zsmul, bdryCube_two]
    simp only [map_sub, chiE_single, one_smul]
    abel_nf

/-! ## `Y`, `D` and supports -/

theorem mem_Y (y : Fin 1 → ℂ) : y ∈ lineDatum.Y :=
  ⟨fun i => Fin.elim0 i, by
    change MvPolynomial.eval y (1 : MvPolynomial (Fin 1) ℂ) ≠ 0
    simp⟩

theorem mem_D_iff (y : Fin 1 → ℂ) : y ∈ lineDatum.D ↔ y 0 = 0 ∨ y 0 = 1 := by
  constructor
  · rintro ⟨-, i, hi⟩
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this
    exact hi
  · intro h
    exact ⟨mem_Y y, 0, h⟩

theorem suppIn_zero {q N : ℕ} (S : Set (Fin N → ℂ)) : SuppIn (0 : Chain q N) S := by
  intro c hc; simp at hc

theorem SuppIn.add {q N : ℕ} {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S)
    (h' : SuppIn Z' S) : SuppIn (Z + Z') S := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  exacts [h c hc, h' c hc]

theorem SuppIn.neg {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    SuppIn (-Z) S := by
  intro c hc
  rw [Finsupp.support_neg] at hc
  exact h c hc

theorem SuppIn.sub {q N : ℕ} {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S)
    (h' : SuppIn Z' S) : SuppIn (Z - Z') S := by
  rw [sub_eq_add_neg]; exact SuppIn.add h (SuppIn.neg h')

theorem SuppIn.zsmul {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) (n : ℤ) :
    SuppIn (n • Z) S := by
  intro c hc
  exact h c (Finsupp.support_smul hc)

theorem suppIn_single {q N : ℕ} {c : Cub q N} {S : Set (Fin N → ℂ)} (n : ℤ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hS : ∀ x ∈ cube q, c x ∈ S) :
    SuppIn (Finsupp.single c n) S := by
  intro c' hc'
  have := Finsupp.support_single_subset hc'
  rw [Finset.mem_singleton] at this
  subst this
  exact ⟨hc, hS⟩

theorem suppIn_Y {q : ℕ} {Z : Chain q 1} (h : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) :
    SuppIn Z lineDatum.Y := fun c hc => ⟨h c hc, fun _ _ => mem_Y _⟩

theorem zero_mem_cube : (fun _ => (0 : ℝ)) ∈ cube 1 :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

theorem one_mem_cube : (fun _ => (1 : ℝ)) ∈ cube 1 :=
  ⟨fun _ => zero_le_one, fun _ => le_rfl⟩

theorem const_mem_cube {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (fun _ => t) ∈ cube 1 :=
  ⟨fun _ => ht.1, fun _ => ht.2⟩

theorem endpoints_eq_of_D {c : Cub 1 1} (hc : Continuous c) (hD : ∀ x ∈ cube 1, c x ∈ lineDatum.D) :
    c (fun _ => 0) = c (fun _ => 1) := by
  have hpc : IsPreconnected (cube 1) := (convex_Icc (0 : Fin 1 → ℝ) 1).isPreconnected
  have hmaps : MapsTo (fun x => c x 0) (cube 1) ({0, 1} : Set ℂ) := by
    intro x hx
    rcases (mem_D_iff _).1 (hD x hx) with h | h
    · simp [h]
    · simp [h]
  have := hpc.constant_of_mapsTo (Set.Finite.isDiscrete (by simp))
    ((continuous_apply 0).comp hc).continuousOn hmaps zero_mem_cube one_mem_cube
  funext i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst this
  exact this

theorem chiE_D {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) {d : Chain 1 1}
    (hd : SuppIn d lineDatum.D) : chiE G d = 0 := by
  rw [chiE, Finsupp.liftAddHom_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  dsimp only
  rw [zmultiplesHom_apply, endpoints_eq_of_D (hd c hc).1.continuous (hd c hc).2, sub_self,
    smul_zero]

theorem chiE_eq_of {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A) (Z : Chain 1 1)
    (e : Chain 2 1) (d : Chain 1 1) (hd : SuppIn d lineDatum.D)
    (he : Z - Finsupp.single (fun x _ => (x 0 : ℂ)) 1 = bdry e + d) :
    chiE G Z = G (fun _ => 0) - G (fun _ => 1) := by
  have h1 := congrArg (chiE G) he
  rw [map_sub, map_add, chiE_bdry, chiE_D G hd, add_zero, sub_eq_zero, chiE_single, one_smul] at h1
  rw [h1]
  simp

theorem chiE_homRel {A : Type*} [AddCommGroup A] (G : (Fin 1 → ℂ) → A)
    {Z : Chain (lineDatum.q + 1) lineDatum.N} (h : lineDatum.HomRel Z lineDatum.σc) :
    chiE G Z = G (fun _ => 0) - G (fun _ => 1) := by
  obtain ⟨e, d, -, hd, he⟩ := h
  exact chiE_eq_of G Z e d hd he

/-! ## Periods of smooth paths -/

/-- The path of a `1`-cube. -/
def gam (c : Cub 1 1) (t : ℝ) : ℂ := c (fun _ => t) 0

theorem gam_contDiff {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    ContDiff ℝ (⊤ : ℕ∞) (gam c) :=
  (contDiff_apply ℝ ℂ (0 : Fin 1)).comp (hc.comp (contDiff_pi.2 fun _ => contDiff_id))

theorem perDens_line (c : Cub 1 1) (s : ℂ) (x : Fin 1 → ℝ) :
    lineDatum.perDens c s x = 1 / (s - c x 0) * fderiv ℝ (fun x' => c x' 0) x (Pi.single 0 1) := by
  change MvPolynomial.eval (c x) (1 : MvPolynomial (Fin 1) ℂ) /
      (s - MvPolynomial.eval (c x) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)) *
      (Matrix.of fun i j : Fin 1 =>
        fderiv ℝ (fun x' : Fin 1 → ℝ => c x' i) x (Pi.single j 1)).det = _
  rw [Matrix.det_unique]
  simp

theorem fderiv_eq_deriv_gam {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (t : ℝ) :
    fderiv ℝ (fun x' => c x' 0) (fun _ => t) (Pi.single 0 1) = deriv (gam c) t := by
  have hι : HasDerivAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => (1 : ℝ)) t :=
    hasDerivAt_pi.2 fun _ => hasDerivAt_id t
  have hl : DifferentiableAt ℝ (fun x' : Fin 1 → ℝ => c x' 0) (fun _ => t) :=
    ((contDiff_apply ℝ ℂ (0 : Fin 1)).comp hc).differentiable (by simp) _
  have := fderiv_comp_deriv t hl hι.differentiableAt
  rw [show gam c = (fun x' : Fin 1 → ℝ => c x' 0) ∘ (fun t : ℝ => fun _ : Fin 1 => t) from rfl,
    this, hι.deriv]
  congr 1
  funext i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst this
  simp

theorem perDens_gam {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ) (t : ℝ) :
    lineDatum.perDens c s (fun _ : Fin 1 => t) = deriv (gam c) t / (s - gam c t) := by
  refine (perDens_line c s (fun _ : Fin 1 => t)).trans ?_
  rw [fderiv_eq_deriv_gam hc]
  simp only [gam]
  ring

/-- The cube integral of the period density of a smooth `1`-cube, as an interval integral. -/
theorem integral_perDens {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ) :
    ∫ x in cube 1, lineDatum.perDens c s x =
      ∫ t in (0 : ℝ)..1, deriv (gam c) t / (s - gam c t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have := hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t : ℝ => deriv (gam c) t / (s - gam c t)) (Icc 0 1)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 = cube 1 := by
    ext x
    show _ ↔ x ∈ (Icc 0 1 : Set (Fin 1 → ℝ))
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_one]
    rfl
  rw [hpre] at this
  rw [← this]
  congr 1
  funext x
  have hx : x = fun _ => x 0 := by
    funext i
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this; rfl
  obtain ⟨t, rfl⟩ : ∃ t, x = fun _ => t := ⟨x 0, hx⟩
  exact perDens_gam hc s t

/-- **The exponential of the period of a path.** -/
theorem exp_integral {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) {s : ℂ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ s) :
    Complex.exp (∫ t in (0 : ℝ)..1, deriv γ t / (s - γ t)) = (s - γ 0) / (s - γ 1) := by
  set φ : ℝ → ℂ := fun t => deriv γ t / (s - γ t) with hφ
  set O : Set ℝ := {t | γ t ≠ s} with hO
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hOo : IsOpen O := isOpen_ne_fun hγc continuous_const
  have hIO : Icc (0 : ℝ) 1 ⊆ O := fun t ht => hs t ht
  have hφc : ContinuousOn φ O :=
    hdc.continuousOn.div (continuous_const.sub hγc).continuousOn
      fun t ht => sub_ne_zero.2 (Ne.symm ht)
  set G : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, φ t with hG
  have hGd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt G (φ u) u := by
    intro u hu
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hφc.mono (Subset.trans ?_ hIO)).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
    · exact hφc.stronglyMeasurableAtFilter hOo u (hIO hu)
    · exact hφc.continuousAt (hOo.mem_nhds (hIO hu))
  set h : ℝ → ℂ := fun u => Complex.exp (G u) * (s - γ u) with hh
  have hhd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 u := by
    intro u hu
    have h1 := ((hGd u hu).cexp).mul ((hasDerivAt_const u s).sub
      ((hγ.differentiable (by simp)) u).hasDerivAt)
    convert h1 using 1
    have hne : s - γ u ≠ 0 := sub_ne_zero.2 (Ne.symm (hs u hu))
    simp only [hφ, Pi.sub_apply]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun u hu => (hhd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hhd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simp only [hh, hG, intervalIntegral.integral_same, Complex.exp_zero, one_mul] at hconst
  have hne : s - γ 1 ≠ 0 := sub_ne_zero.2 (Ne.symm (hs 1 ⟨zero_le_one, le_rfl⟩))
  rw [eq_div_iff hne]
  exact hconst

/-- **Continuity of the period of a path** off the path. -/
theorem continuousAt_integral {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) {s₁ : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ ball s₁ ε, γ t ≠ s) :
    ContinuousAt (fun s => ∫ t in (0 : ℝ)..1, deriv γ t / (s - γ t)) s₁ := by
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdc.continuousOn (s := Icc 0 1))
  have hdist : ∀ s ∈ ball s₁ (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1, ε / 2 ≤ ‖s - γ t‖ := by
    intro s hs' t ht
    have h1 : γ t ∉ ball s₁ ε := fun h => hs t ht (γ t) h rfl
    rw [mem_ball, not_lt] at h1
    rw [mem_ball] at hs'
    rw [← dist_eq_norm]
    linarith [dist_triangle (γ t) s s₁, dist_comm s (γ t)]
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hball : ball s₁ (ε / 2) ∈ 𝓝 s₁ := ball_mem_nhds _ (by linarith)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M / (ε / 2))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hball] with s hs'
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine (hdc.continuousOn.div (continuous_const.sub hγc : Continuous fun t => s - γ t).continuousOn
      fun t ht => ?_).mono hsub
    have := hdist s hs' t ht
    intro h0
    simp only [Pi.sub_apply] at h0
    rw [h0, norm_zero] at this
    linarith
  · filter_upwards [hball] with s hs'
    refine Eventually.of_forall fun t ht => ?_
    have h1 := hdist s hs' t (hsub ht)
    rw [norm_div]
    have hpos : 0 < ε / 2 := by linarith
    calc ‖deriv γ t‖ / ‖s - γ t‖ ≤ M / ‖s - γ t‖ :=
          div_le_div_of_nonneg_right (hM t (hsub ht)) (norm_nonneg _)
      _ ≤ M / (ε / 2) :=
          div_le_div_of_nonneg_left ((norm_nonneg _).trans (hM t (hsub ht))) hpos h1
  · refine Eventually.of_forall fun t ht => ?_
    have hne : s₁ - γ t ≠ 0 :=
      sub_ne_zero.2 (Ne.symm (hs t (hsub ht) s₁ (mem_ball_self hε)))
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne

/-! ## Periods of chains -/

theorem evalU (y : Fin 1 → ℂ) : MvPolynomial.eval y lineDatum.U = y 0 := by
  change MvPolynomial.eval y (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = _
  simp

theorem avoids_iff (Z : Chain 1 1) (s : ℂ) : lineDatum.Avoids Z s ↔
    ∀ᶠ s' in 𝓝 s, ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s' := by
  constructor
  · intro h
    filter_upwards [h] with s' hs' c hc x hx h'
    exact hs' c hc x hx ((evalU (c x)).trans h')
  · intro h
    filter_upwards [h] with s' hs' c hc x hx h'
    exact hs' c hc x hx ((evalU (c x)).symm.trans h')

theorem per_eq (Z : Chain 1 1) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) (s : ℂ) :
    lineDatum.per Z s =
      ∑ c ∈ Z.support, (Z c : ℂ) * ∫ t in (0 : ℝ)..1, deriv (gam c) t / (s - gam c t) := by
  show (∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube 1, lineDatum.perDens c s x) = _
  exact Finset.sum_congr rfl fun c hc => by rw [integral_perDens (hZ c hc)]

theorem exp_per_cube {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) {s : ℂ}
    (hs : ∀ x ∈ cube 1, c x 0 ≠ s) :
    Complex.exp (∫ t in (0 : ℝ)..1, deriv (gam c) t / (s - gam c t)) =
      (s - c (fun _ => 0) 0) / (s - c (fun _ => 1) 0) :=
  exp_integral (gam_contDiff hc) fun _ ht => hs _ (const_mem_cube ht)

/-- `s - w` as a unit (`1` if `w = s`). -/
def uu (s w : ℂ) : ℂˣ := if h : w = s then 1 else Units.mk0 (s - w) (sub_ne_zero.2 (Ne.symm h))

theorem uu_val {s w : ℂ} (h : w ≠ s) : (uu s w : ℂ) = s - w := by simp [uu, h]

/-- The potential of the endpoint character computing `exp ∘ per`. -/
def Gs (s : ℂ) (p : Fin 1 → ℂ) : Additive ℂˣ := Additive.ofMul (uu s (p 0))

theorem exp_per_chi (Z : Chain 1 1) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) {s : ℂ}
    (hs : ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s) :
    Complex.exp (lineDatum.per Z s) = ((Additive.toMul (chiE (Gs s) Z) : ℂˣ) : ℂ) := by
  rw [per_eq Z hZ, Complex.exp_sum, chiE, Finsupp.liftAddHom_apply, Finsupp.sum, toMul_sum,
    Units.coe_prod]
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [zmultiplesHom_apply, toMul_zsmul, toMul_sub, Units.val_zpow_eq_zpow_val,
    Complex.exp_int_mul, exp_per_cube (hZ c hc) (hs c hc), Units.val_div_eq_div_val]
  simp only [Gs, toMul_ofMul]
  rw [uu_val (hs c hc _ zero_mem_cube), uu_val (hs c hc _ one_mem_cube)]

/-- **`exp ∘ per = s/(s-1)`** for every chain homologous to `σ` avoiding `s`. -/
theorem exp_per_eq (Z : Chain 1 1) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hH : lineDatum.HomRel Z lineDatum.σc) {s : ℂ}
    (hs : ∀ c ∈ Z.support, ∀ x ∈ cube 1, c x 0 ≠ s) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Complex.exp (lineDatum.per Z s) = s / (s - 1) := by
  rw [exp_per_chi Z hZ hs, chiE_homRel (Gs s) hH, toMul_sub, Units.val_div_eq_div_val]
  simp only [Gs, toMul_ofMul]
  rw [uu_val (Ne.symm h0), uu_val (Ne.symm h1), sub_zero]

theorem continuousAt_per (Z : Chain 1 1) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) {s₁ : ℂ}
    (hA : lineDatum.Avoids Z s₁) : ContinuousAt (lineDatum.per Z) s₁ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((avoids_iff Z s₁).1 hA)
  have hfun : lineDatum.per Z = fun s =>
      ∑ c ∈ Z.support, (Z c : ℂ) * ∫ t in (0 : ℝ)..1, deriv (gam c) t / (s - gam c t) :=
    funext (per_eq Z hZ)
  rw [hfun]
  exact tendsto_finsetSum _ fun c hc => continuousAt_const.mul
    (continuousAt_integral (gam_contDiff (hZ c hc)) hε
      fun t ht s hs => hball s hs c hc _ (const_mem_cube ht))

/-- **Periods are branches of `log (s/(s-1))`.**  If `L` is continuous at `s₁ ∉ {0, 1}` with
`exp ∘ L = s/(s-1)` near `s₁`, then the period of every admissible chain avoiding `s₁` is
`L + 2πin` near `s₁`. -/
theorem per_eventuallyEq_branch (Z : Chain 1 1) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hH : lineDatum.HomRel Z lineDatum.σc) {s₁ : ℂ} (hA : lineDatum.Avoids Z s₁)
    (h0 : s₁ ≠ 0) (h1 : s₁ ≠ 1) {L : ℂ → ℂ} (hL : ContinuousAt L s₁)
    (hLe : ∀ᶠ s in 𝓝 s₁, Complex.exp (L s) = s / (s - 1)) :
    ∃ n : ℤ, lineDatum.per Z =ᶠ[𝓝 s₁] fun s => L s + n * (2 * Real.pi * Complex.I) := by
  set g : ℂ → ℂ := fun s => lineDatum.per Z s - L s with hg
  have hgc : ContinuousAt g s₁ := (continuousAt_per Z hZ hA).sub hL
  have hexp : ∀ᶠ s in 𝓝 s₁, Complex.exp (g s) = 1 := by
    filter_upwards [(avoids_iff Z s₁).1 hA, hLe, continuousAt_id.eventually_ne h0,
      continuousAt_id.eventually_ne h1] with s hs hLs hs0 hs1
    rw [hg, Complex.exp_sub, exp_per_eq Z hZ hH hs hs0 hs1, hLs]
    exact div_self (div_ne_zero hs0 (sub_ne_zero.2 hs1))
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp.self_of_nhds
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnear : ∀ᶠ s in 𝓝 s₁, ‖g s - g s₁‖ < 2 * Real.pi := by
    have := hgc.sub_const (g s₁)
    have h' := this.norm
    simp only [sub_self, norm_zero] at h'
    exact h'.eventually (gt_mem_nhds hpi)
  refine ⟨n, ?_⟩
  filter_upwards [hexp, hnear] with s hs hsn
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hs
  have hmn : m = n := by
    rw [hm, hn, ← sub_mul, ← Int.cast_sub, norm_mul, Complex.norm_intCast] at hsn
    have hn2 : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [hn2] at hsn
    have : |((m - n : ℤ) : ℝ)| < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have : |m - n| < 1 := by exact_mod_cast this
    rw [abs_lt] at this
    omega
  have : lineDatum.per Z s = g s + L s := by rw [hg]; ring
  rw [this, hm, hmn]
  ring

theorem per_add (Z₁ Z₂ : Chain 1 1) (s : ℂ) :
    lineDatum.per (Z₁ + Z₂) s = lineDatum.per Z₁ s + lineDatum.per Z₂ s :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem per_single {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (k : ℤ) (s : ℂ) :
    lineDatum.per (Finsupp.single c k) s =
      k * ∫ t in (0 : ℝ)..1, deriv (gam c) t / (s - gam c t) := by
  refine (Finsupp.sum_single_index (by simp)).trans ?_
  show (k : ℂ) * ∫ x in cube 1, lineDatum.perDens c s x = _
  rw [integral_perDens hc]

theorem smooth_single {c : Cub 1 1} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (k : ℤ) :
    ∀ c' ∈ (Finsupp.single c k).support, ContDiff ℝ (⊤ : ℕ∞) c' := by
  intro c' hc'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact hc

theorem avoids_single {c : Cub 1 1} {s : ℂ} (h : ∀ᶠ s' in 𝓝 s, ∀ x ∈ cube 1, c x 0 ≠ s') (k : ℤ) :
    lineDatum.Avoids (Finsupp.single c k) s := by
  refine (avoids_iff _ s).2 ?_
  filter_upwards [h] with s' hs' c' hc'
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact hs'

theorem avoids_add {Z₁ Z₂ : Chain 1 1} {s : ℂ} (h₁ : lineDatum.Avoids Z₁ s)
    (h₂ : lineDatum.Avoids Z₂ s) : lineDatum.Avoids (Z₁ + Z₂) s := by
  classical
  refine (avoids_iff _ s).2 ?_
  filter_upwards [(avoids_iff _ s).1 h₁, (avoids_iff _ s).1 h₂] with s' hs₁ hs₂ c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  exacts [hs₁ c hc, hs₂ c hc]

/-! ## Explicit chains -/

/-- The `1`-cube of a path `γ : ℝ → ℂ`. -/
def cubOf (γ : ℝ → ℂ) : Cub 1 1 := fun x _ => γ (x 0)

theorem cubOf_contDiff {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    ContDiff ℝ (⊤ : ℕ∞) (cubOf γ) :=
  contDiff_pi.2 fun _ => hγ.comp (contDiff_apply ℝ ℝ (0 : Fin 1))

theorem coord_contDiff {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Fin n → ℝ => ((x i : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)

theorem mem_D_zero : (fun _ => (0 : ℂ)) ∈ lineDatum.D := (mem_D_iff _).2 (Or.inl rfl)

theorem mem_D_one : (fun _ => (1 : ℂ)) ∈ lineDatum.D := (mem_D_iff _).2 (Or.inr rfl)

/-- A smooth path from `0` to `1` is homologous to `σ` relative to `{0, 1}` (straight-line
homotopy). -/
theorem homRel_cubOf {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (h0 : γ 0 = 0) (h1 : γ 1 = 1) :
    ∃ (e : Chain 2 1) (d : Chain 1 1), SuppIn e lineDatum.Y ∧ SuppIn d lineDatum.D ∧
      Finsupp.single (cubOf γ) 1 - Finsupp.single (fun x _ => (x 0 : ℂ)) 1 = bdry e + d := by
  set H : Cub 2 1 := fun x _ => (1 - (x 1 : ℂ)) * (x 0 : ℂ) + (x 1 : ℂ) * γ (x 0) with hH
  have hHc : ContDiff ℝ (⊤ : ℕ∞) H := by
    refine contDiff_pi.2 fun _ => ?_
    exact ((contDiff_const.sub (coord_contDiff 1)).mul (coord_contDiff 0)).add
      ((coord_contDiff 1).mul (hγ.comp (contDiff_apply ℝ ℝ 0)))
  have e00 : (fun x : Fin 1 → ℝ => H ![0, x 0]) = fun _ _ => 0 := by
    funext x i; simp [hH, h0]
  have e01 : (fun x : Fin 1 → ℝ => H ![1, x 0]) = fun _ _ => 1 := by
    funext x i; simp [hH, h1]
  have e10 : (fun x : Fin 1 → ℝ => H ![x 0, 0]) = fun x _ => (x 0 : ℂ) := by
    funext x i; simp [hH]
  have e11 : (fun x : Fin 1 → ℝ => H ![x 0, 1]) = cubOf γ := by
    funext x i; simp [hH, cubOf]
  refine ⟨Finsupp.single H 1, Finsupp.single (fun _ _ => 1) 1 - Finsupp.single (fun _ _ => 0) 1,
    suppIn_single 1 hHc fun _ _ => mem_Y _, ?_, ?_⟩
  · exact SuppIn.sub (suppIn_single 1 contDiff_const fun _ _ => mem_D_one)
      (suppIn_single 1 contDiff_const fun _ _ => mem_D_zero)
  · rw [bdry_single, one_smul, bdryCube_two, e00, e01, e10, e11]
    abel

/-- A smooth path from `0` to `1` avoiding a neighbourhood of `s' ∉ {0, 1}`. -/
theorem path_line {s' : ℂ} (h0 : s' ≠ 0) (h1 : s' ≠ 1) :
    ∃ γ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) γ ∧ γ 0 = 0 ∧ γ 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ s' := by
  by_cases hR : ∃ t ∈ Icc (0 : ℝ) 1, (t : ℂ) = s'
  · obtain ⟨t₀, ht₀, rfl⟩ := hR
    have ht0 : t₀ ≠ 0 := fun h => h0 (by simp [h])
    have ht1 : t₀ ≠ 1 := fun h => h1 (by simp [h])
    refine ⟨fun t => (t : ℂ) + (Real.sin (Real.pi * t) : ℂ) * Complex.I, ?_, by simp, by simp, ?_⟩
    · exact Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)
    · intro t ht h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
        add_zero, zero_add] at hre him
      subst hre
      have : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
        (by nlinarith [Real.pi_pos, lt_of_le_of_ne ht.2 ht1])
      linarith
  · push Not at hR
    exact ⟨fun t => (t : ℂ), Complex.ofRealCLM.contDiff, by simp, by simp, hR⟩

theorem eventually_avoid_cubOf {γ : ℝ → ℂ} (hγ : Continuous γ) {s' : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ s') : ∀ᶠ s in 𝓝 s', ∀ x ∈ cube 1, cubOf γ x 0 ≠ s := by
  have hK : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image hγ).isClosed
  have hs' : s' ∉ γ '' Icc 0 1 := by
    rintro ⟨t, ht, he⟩; exact h t ht he
  filter_upwards [hK.isOpen_compl.mem_nhds hs'] with s hs x hx he
  exact hs ⟨x 0, ⟨hx.1 0, hx.2 0⟩, he⟩

/-- The loop `t ↦ s' + e^{2πit}`. -/
def loopγ (s' : ℂ) (t : ℝ) : ℂ := circleMap s' 1 (2 * Real.pi * t)

theorem loopγ_contDiff (s' : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (loopγ s') :=
  (contDiff_circleMap s' 1).comp (contDiff_const.mul contDiff_id)

theorem loopγ_one (s' : ℂ) : loopγ s' 1 = loopγ s' 0 := by
  simp only [loopγ, mul_one, mul_zero]
  exact (periodic_circleMap s' 1).eq

theorem norm_loopγ_sub (s' : ℂ) (t : ℝ) : ‖loopγ s' t - s'‖ = 1 := by
  rw [loopγ, circleMap_sub_center, norm_circleMap_zero, abs_one]

/-- The loop is a boundary relative to `{0, 1}` (contract it to `0`). -/
theorem homRel_loop (s' : ℂ) :
    ∃ (e : Chain 2 1) (d : Chain 1 1), SuppIn e lineDatum.Y ∧ SuppIn d lineDatum.D ∧
      Finsupp.single (cubOf (loopγ s')) 1 = bdry e + d := by
  set E : Cub 2 1 := fun x _ => (1 - (x 1 : ℂ)) * loopγ s' (x 0) with hE
  have hEc : ContDiff ℝ (⊤ : ℕ∞) E := by
    refine contDiff_pi.2 fun _ => ?_
    exact (contDiff_const.sub (coord_contDiff 1)).mul
      ((loopγ_contDiff s').comp (contDiff_apply ℝ ℝ 0))
  have e0 : (fun x : Fin 1 → ℝ => E ![1, x 0]) = fun x : Fin 1 → ℝ => E ![0, x 0] := by
    funext x i; simp [hE, loopγ_one]
  have e10 : (fun x : Fin 1 → ℝ => E ![x 0, 0]) = cubOf (loopγ s') := by
    funext x i; simp [hE, cubOf]
  have e11 : (fun x : Fin 1 → ℝ => E ![x 0, 1]) = fun _ _ => 0 := by
    funext x i; simp [hE]
  refine ⟨Finsupp.single E (-1), Finsupp.single (fun _ _ => 0) 1,
    suppIn_single (-1) hEc fun _ _ => mem_Y _,
    suppIn_single 1 contDiff_const fun _ _ => mem_D_zero, ?_⟩
  rw [bdry_single, bdryCube_two, e0, e10, e11]
  simp only [sub_self, neg_smul, one_smul, sub_eq_add_neg]
  abel

theorem hasDerivAt_loopγ (s' : ℂ) (t : ℝ) :
    HasDerivAt (loopγ s') ((2 * Real.pi : ℝ) • (circleMap 0 1 (2 * Real.pi * t) * Complex.I)) t := by
  have h := (hasDerivAt_circleMap s' 1 (2 * Real.pi * t)).scomp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  rw [mul_one] at h
  exact h

/-- The period of the loop is `-2πi` inside it. -/
theorem integral_loop {s' s : ℂ} (hs : s ∈ ball s' 1) :
    ∫ t in (0 : ℝ)..1, deriv (gam (cubOf (loopγ s'))) t / (s - gam (cubOf (loopγ s')) t) =
      -(2 * Real.pi * Complex.I) := by
  show ∫ t in (0 : ℝ)..1, deriv (loopγ s') t / (s - loopγ s' t) = _
  set f : ℝ → ℂ := fun θ => -(deriv (circleMap s' 1) θ • (circleMap s' 1 θ - s)⁻¹) with hf
  have hne : ∀ t, loopγ s' t - s ≠ 0 := by
    intro t h
    have := norm_loopγ_sub s' t
    rw [mem_ball, dist_eq_norm] at hs
    have h2 : loopγ s' t = s := sub_eq_zero.1 h
    rw [h2] at this
    linarith
  have hpt : ∀ t, deriv (loopγ s') t / (s - loopγ s' t) = (2 * Real.pi) • f (2 * Real.pi * t) := by
    intro t
    rw [(hasDerivAt_loopγ s' t).deriv]
    have h3 := hne t
    simp only [hf, deriv_circleMap, smul_eq_mul, Complex.real_smul, loopγ] at h3 ⊢
    rw [show s - circleMap s' 1 (2 * Real.pi * t) = -(circleMap s' 1 (2 * Real.pi * t) - s) by ring]
    field_simp
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left f hπ, smul_smul, mul_inv_cancel₀ hπ, one_smul,
    mul_zero, mul_one, hf, intervalIntegral.integral_neg]
  have := circleIntegral.integral_sub_inv_of_mem_ball hs
  rw [circleIntegral] at this
  rw [this]

/-! ## Realising the branches -/

/-- Combining the relative homologies of a path and of a multiple of a loop. -/
theorem homRel_path_loop {P ℓ : Cub 1 1} (k : ℤ) {eP eℓ : Chain 2 1} {dP dℓ : Chain 1 1}
    (heP : SuppIn eP lineDatum.Y) (hdP : SuppIn dP lineDatum.D)
    (heℓ : SuppIn eℓ lineDatum.Y) (hdℓ : SuppIn dℓ lineDatum.D)
    (hP : Finsupp.single P 1 - Finsupp.single (fun x _ => (x 0 : ℂ)) 1 = bdry eP + dP)
    (hℓ : Finsupp.single ℓ 1 = bdry eℓ + dℓ) :
    lineDatum.HomRel (Finsupp.single P 1 + Finsupp.single ℓ k) lineDatum.σc := by
  refine ⟨eP + k • eℓ, dP + k • dℓ, SuppIn.add heP (SuppIn.zsmul heℓ k),
    SuppIn.add hdP (SuppIn.zsmul hdℓ k), ?_⟩
  have key : (Finsupp.single P 1 + Finsupp.single ℓ k : Chain 1 1) -
      Finsupp.single (fun x _ => (x 0 : ℂ)) 1 = bdry (eP + k • eℓ) + (dP + k • dℓ) := by
    rw [map_add, map_zsmul, show (Finsupp.single ℓ k : Chain 1 1) = k • Finsupp.single ℓ 1 from
      (Finsupp.smul_single_one ℓ k).symm, hℓ, eq_add_of_sub_eq hP]
    simp only [smul_add]
    abel
  exact key

/-- **Every branch `L + 2πin` of `log (s/(s-1))` is a period germ** at every `s' ∉ {0, 1}`. -/
theorem bper_branch {s' : ℂ} (h0 : s' ≠ 0) (h1 : s' ≠ 1) {L : ℂ → ℂ} (hL : ContinuousAt L s')
    (hLe : ∀ᶠ s in 𝓝 s', Complex.exp (L s) = s / (s - 1)) (n : ℤ) :
    lineDatum.Bper s' fun s => L s + n * (2 * Real.pi * Complex.I) := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγs⟩ := path_line h0 h1
  obtain ⟨eP, dP, heP, hdP, hP⟩ := homRel_cubOf hγ hγ0 hγ1
  obtain ⟨eℓ, dℓ, heℓ, hdℓ, hℓ⟩ := homRel_loop s'
  have hPc := cubOf_contDiff hγ
  have hℓc := cubOf_contDiff (loopγ_contDiff s')
  have hPav := eventually_avoid_cubOf hγ.continuous hγs
  have hℓav : ∀ᶠ s in 𝓝 s', ∀ x ∈ cube 1, cubOf (loopγ s') x 0 ≠ s := by
    filter_upwards [ball_mem_nhds s' one_pos] with s hs x _ he
    have := norm_loopγ_sub s' (x 0)
    rw [mem_ball, dist_eq_norm] at hs
    change loopγ s' (x 0) = s at he
    rw [he] at this
    linarith
  have hHP : lineDatum.HomRel (Finsupp.single (cubOf γ) 1) lineDatum.σc := ⟨eP, dP, heP, hdP, hP⟩
  obtain ⟨m, hm⟩ := per_eventuallyEq_branch _ (smooth_single hPc 1) hHP (avoids_single hPav 1)
    h0 h1 hL hLe
  refine ⟨Finsupp.single (cubOf γ) 1 + Finsupp.single (cubOf (loopγ s')) (m - n),
    SuppIn.add (suppIn_single 1 hPc fun _ _ => mem_Y _)
      (suppIn_single _ hℓc fun _ _ => mem_Y _),
    homRel_path_loop (m - n) heP hdP heℓ hdℓ hP hℓ,
    avoids_add (avoids_single hPav 1) (avoids_single hℓav (m - n)), ?_⟩
  filter_upwards [hm, ball_mem_nhds s' one_pos] with s hs hsb
  refine Eq.trans ?_ (per_add _ _ s).symm
  have hl : lineDatum.per (Finsupp.single (cubOf (loopγ s')) (m - n)) s =
      ((m - n : ℤ) : ℂ) * -(2 * Real.pi * Complex.I) :=
    (per_single hℓc (m - n) s).trans (by rw [integral_loop hsb])
  refine Eq.trans ?_ (congrArg₂ (· + ·) hs.symm hl.symm)
  push_cast
  ring

/-- `s/(s-1)`. -/
def wf (s : ℂ) : ℂ := s / (s - 1)

/-- A branch of `log (s/(s-1))` near `s₀`. -/
def Lb (s₀ s : ℂ) : ℂ := Complex.log (wf s / wf s₀) + Complex.log (wf s₀)

theorem wf_ne_zero {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : wf s ≠ 0 :=
  div_ne_zero h0 (sub_ne_zero.2 h1)

theorem branch_ball {s₀ : ℂ} (h0 : s₀ ≠ 0) (h1 : s₀ ≠ 1) :
    ∃ r > 0, ∀ s ∈ ball s₀ r, s ≠ 0 ∧ s ≠ 1 ∧ wf s / wf s₀ ∈ Complex.slitPlane := by
  have hc : ContinuousAt (fun s => wf s / wf s₀) s₀ :=
    (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 h1)).div
      continuousAt_const (wf_ne_zero h0 h1)
  have hmem : wf s₀ / wf s₀ ∈ Complex.slitPlane := by
    rw [div_self (wf_ne_zero h0 h1)]; exact Complex.one_mem_slitPlane
  exact Metric.eventually_nhds_iff_ball.1 ((continuousAt_id.eventually_ne h0).and
    ((continuousAt_id.eventually_ne h1).and (hc.eventually (Complex.isOpen_slitPlane.mem_nhds hmem))))
    |>.imp fun r ⟨hr, h⟩ => ⟨hr, fun s hs => h s hs⟩

theorem Lb_analyticAt {s₀ s : ℂ} (h0 : s₀ ≠ 0) (h1 : s₀ ≠ 1) (hs1 : s ≠ 1)
    (hsl : wf s / wf s₀ ∈ Complex.slitPlane) : AnalyticAt ℂ (Lb s₀) s := by
  have hw : AnalyticAt ℂ (fun s => wf s / wf s₀) s := by
    have : AnalyticAt ℂ (fun s : ℂ => s / (s - 1)) s :=
      analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hs1)
    exact this.div analyticAt_const (wf_ne_zero h0 h1)
  exact (hw.clog hsl).add analyticAt_const

theorem exp_Lb {s₀ s : ℂ} (h0 : s₀ ≠ 0) (h1 : s₀ ≠ 1)
    (hsl : wf s / wf s₀ ∈ Complex.slitPlane) : Complex.exp (Lb s₀ s) = s / (s - 1) := by
  rw [Lb, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hsl),
    Complex.exp_log (wf_ne_zero h0 h1), div_mul_cancel₀ _ (wf_ne_zero h0 h1), wf]

end LineLS

open LineLS in
/-- **`LocSysHyp` for the line datum**, with `E = {0, 1}`: the period germs of chains homologous
to `σ` relative to `{0, 1}` form a local system on `ℂ ∖ {0, 1}` (the branches of
`log (s/(s-1))`). -/
theorem locSysHyp_line : LocSysHyp lineDatum := by
  refine ⟨{0, 1}, by simp, ⟨?_, ?_⟩⟩
  · rintro s f g ⟨Z, hZY, hH, hA, hf⟩ hfg
    exact ⟨Z, hZY, hH, hA, hfg.symm.trans hf⟩
  · intro s₀ hs₀
    have h0 : s₀ ≠ 0 := fun h => hs₀ (by simp [h])
    have h1 : s₀ ≠ 1 := fun h => hs₀ (by simp [h])
    obtain ⟨r, hr, hball⟩ := branch_ball h0 h1
    refine ⟨r, hr, fun s hs f hf => ?_⟩
    obtain ⟨Z, hZY, hH, hA, hfe⟩ := hf
    have hLc : ∀ s' ∈ ball s₀ r, ContinuousAt (Lb s₀) s' := fun s' hs' =>
      (Lb_analyticAt h0 h1 (hball s' hs').2.1 (hball s' hs').2.2).continuousAt
    have hLe : ∀ s' ∈ ball s₀ r, ∀ᶠ z in 𝓝 s', Complex.exp (Lb s₀ z) = z / (z - 1) := by
      intro s' hs'
      filter_upwards [isOpen_ball.mem_nhds hs'] with z hz
      exact exp_Lb h0 h1 (hball z hz).2.2
    obtain ⟨n, hn⟩ := per_eventuallyEq_branch Z (fun c hc => (hZY c hc).1) hH hA
      (hball s hs).1 (hball s hs).2.1 (hLc s hs) (hLe s hs)
    refine ⟨fun z => Lb s₀ z + n * (2 * Real.pi * Complex.I), ?_, (hfe.trans hn).symm, ?_⟩
    · intro z hz
      exact (Lb_analyticAt h0 h1 (hball z hz).2.1 (hball z hz).2.2).add analyticAt_const
    · intro s' hs'
      exact bper_branch (hball s' hs').1 (hball s' hs').2.1 (hLc s' hs') (hLe s' hs') n

end SemialgMoments.ArithVar.VarN
