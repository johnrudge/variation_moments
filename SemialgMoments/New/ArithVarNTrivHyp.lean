module

public import SemialgMoments.New.ArithVarNTrivChains
public import SemialgMoments.New.ArithVarNTrivPer
public import SemialgMoments.New.ArithVarNLerayStokes
public import SemialgMoments.New.ArithVarNMain

/-!
# `LocSysHyp` from local triviality (the Thom–Ehresmann isotopy)

`LocTrivHyp 𝔇` is the classical geometric input of the paper's Section 8.3: off a finite set `E`,
`U : (Y, D) → ℂ` is locally trivial on compacta, in the form of an explicit isotopy.  For
`s₀ ∉ E` there is a radius `r > 0` such that for every compact `K ⊆ Y` there is a family of maps
`φ_a : ℂ^N → ℂ^N` (`a ∈ ℂ`), jointly smooth in `(a, y)`, with `φ_{s₀} = id`, which for
`a ∈ B(s₀, r)` maps `K` into `Y`, `K ∩ D` into `D`, and is fibre-preserving over the translation
`u ↦ u + (a - s₀)` of the disc `B(s₀, r)`:
`U(φ_a y) = u + (a - s₀) ↔ U(y) = u` for `y ∈ K`, `u ∈ B(s₀, r)`.

(This is what one gets by integrating `ρ(U) · ξ`, where `ξ` is a smooth lift of `∂/∂u`,
tangent to the strata `Y ∩ {z_i ∈ {0,1}, i ∈ I}` near `K ∩ U⁻¹(B̄(s₀, 4r))`, which exists when
`B̄(s₀, 4r)` avoids the critical values of `U` on all strata, and `ρ` is a cutoff equal to `1`
on `B(s₀, 3r)`: then `U ∘ φ_a = ψ_a ∘ U` with `ψ_a` a diffeomorphism of `ℂ` which is the
translation by `a - s₀` on `B(s₀, 2r)`.)

Main result: `locSysHyp_of_locTriv : LocTrivHyp 𝔇 → LocSysHyp 𝔇`.

Proof: a branch at `s ∈ B(s₀, r/2)` given by a chain `Z` is continued to
`f'(s') = per (φ_{s' - s + s₀ *} Z) s'`.  Two push-forwards along the isotopy are related by the
prism `P` over the segment of parameters, `∂P Z = φ_{a₁*} Z - φ_{a₂*} Z - P(∂Z)`
(`TrivChains.bdry_prism`), where `P Z` lies in `Y ∖ F_{s'}` (fibre preservation + avoidance) and
`P(∂Z)` in `D` (`∂Z ⊆ D` because `Z` is homologous to the standard cube rel `D`, using
`∂∂ = 0`); so the periods agree (Stokes, and periods of chains in `D` vanish), the continuation is
locally the period of a fixed chain, hence holomorphic (`TrivPer.analyticAt_per`), and the pushed
chains stay homologous to the standard cube.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set

namespace SemialgMoments.ArithVar.VarN

open CubeDatum TrivChains

/-- **Local triviality on compacta off a finite set** (Thom–Ehresmann isotopy, paper Section 8.3).
-/
def LocTrivHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
    ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
      ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
        ∀ u ∈ ball s₀ r,
          (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)

namespace TrivHyp

/-! ## Generic chain lemmas -/

theorem suppIn_add {q N : ℕ} {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S)
    (h' : SuppIn Z' S) : SuppIn (Z + Z') S := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  exacts [h c hc, h' c hc]

theorem suppIn_mono {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppIn Z S)
    (hST : S ⊆ T) : SuppIn Z T := fun c hc => ⟨(h c hc).1, fun x hx => hST ((h c hc).2 x hx)⟩

theorem suppIn_push {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppIn Z S)
    {f : (Fin N → ℂ) → (Fin N → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfST : ∀ y ∈ S, f y ∈ T) :
    SuppIn (push f Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  exact ⟨hf.comp (h c hc).1, fun x hx => hfST _ ((h c hc).2 x hx)⟩

theorem suppIn_prism {q N : ℕ} {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppIn Z S)
    {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin N → ℂ) => H p.1 p.2)
    (hHST : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ T) : SuppIn (prism H Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  refine ⟨contDiff_prismCube hH (h c hc).1, fun v hv => ?_⟩
  exact hHST _ (zero_mem_Icc_of_cube hv) _ ((h c hc).2 _ (tail_mem_cube hv))

/-- The boundary of a chain lies in `D` when the chain is homologous to the standard cube
relative to `D`. -/
theorem suppIn_bdry_of_homRel (𝔇 : CubeDatum) {Z : Chain (𝔇.q + 1) 𝔇.N}
    (h : 𝔇.HomRel Z 𝔇.σc) : SuppIn (bdry Z) 𝔇.D := by
  obtain ⟨e, d, -, hd, hZ⟩ := h
  have hb : bdry Z = bdry 𝔇.σc + bdry d := by
    have := congrArg bdry hZ
    rw [map_sub, map_add, bdry_bdry, zero_add] at this
    rw [← this]; abel
  rw [hb]
  refine suppIn_add ?_ ?_
  · refine suppIn_bdry (fun c hc => ?_) (fun c hc i b x hx => ?_)
    · rw [CubeDatum.σc, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc
      subst hc; exact 𝔇.σ_smooth
    · rw [CubeDatum.σc, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc
      subst hc
      have hm := insertNth_mem_cube i (ev_mem b) hx
      refine ⟨𝔇.σ_mem _ hm, i, ?_⟩
      simp only [CubeDatum.z, face]
      rw [𝔇.σ_z _ hm i, Fin.insertNth_apply_same]
      cases b <;> simp [ev]
  · exact suppIn_bdry (fun c hc => (hd c hc).1)
      (fun c hc i b x hx => (hd c hc).2 _ (insertNth_mem_cube i (ev_mem b) hx))

/-! ## The isotopy -/

variable {𝔇 : CubeDatum}

/-- The homotopy along the segment of parameters from `a₁` to `a₂`. -/
def hom (φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (a₁ a₂ : ℂ) :
    ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
  fun t => φ (a₁ + (t : ℂ) * (a₂ - a₁))

theorem hom_zero (φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (a₁ a₂ : ℂ) :
    hom φ a₁ a₂ 0 = φ a₁ := by simp [hom]

theorem hom_one (φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (a₁ a₂ : ℂ) :
    hom φ a₁ a₂ 1 = φ a₂ := by simp [hom]

theorem seg_mem {s₀ a₁ a₂ : ℂ} {r : ℝ} (h₁ : a₁ ∈ ball s₀ r) (h₂ : a₂ ∈ ball s₀ r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a₁ + (t : ℂ) * (a₂ - a₁) ∈ ball s₀ r := by
  have := (convex_ball s₀ r).add_smul_sub_mem h₁ h₂ ht
  simpa [Complex.real_smul] using this

theorem contDiff_hom {φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2)) (a₁ a₂ : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => hom φ a₁ a₂ p.1 p.2 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => a₁ + (p.1 : ℂ) * (a₂ - a₁) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact hsm.comp (h1.prodMk contDiff_snd)

theorem contDiff_slice {φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2)) (a : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (φ a) :=
  hsm.comp (contDiff_const.prodMk contDiff_id)

/-- The data of one isotopy, over a compact set `K`. -/
structure Iso (𝔇 : CubeDatum) (s₀ : ℂ) (r : ℝ) (K : Set (Fin 𝔇.N → ℂ)) where
  φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2)
  init : φ s₀ = id
  memY : ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y
  memD : ∀ a ∈ ball s₀ r, ∀ y ∈ K, y ∈ 𝔇.D → φ a y ∈ 𝔇.D
  fib : ∀ a ∈ ball s₀ r, ∀ y ∈ K, ∀ u ∈ ball s₀ r,
    (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)

variable {s₀ : ℂ} {r : ℝ} {K : Set (Fin 𝔇.N → ℂ)}

/-- Avoidance is transported: `φ_a y ∉ F_{s''}` as soon as `y ∉ F_{s'' - a + s₀}`. -/
theorem Iso.avoid (I : Iso 𝔇 s₀ r K) {a : ℂ} (ha : a ∈ ball s₀ r) {y : Fin 𝔇.N → ℂ} (hy : y ∈ K)
    {s'' : ℂ} (hu : s'' - a + s₀ ∈ ball s₀ r)
    (hne : MvPolynomial.eval y 𝔇.U ≠ s'' - a + s₀) :
    MvPolynomial.eval (I.φ a y) 𝔇.U ≠ s'' := by
  intro h
  refine hne ((I.fib a ha y hy _ hu).1 ?_)
  rw [h]; ring

/-- **Homotopy invariance of the period along the isotopy.** -/
theorem Iso.per_push_eq (I : Iso 𝔇 s₀ r K) {Z : Chain (𝔇.q + 1) 𝔇.N} {S : Set (Fin 𝔇.N → ℂ)}
    (hSK : S ⊆ K) (hZ : SuppIn Z S) (hbd : SuppIn (bdry Z) (K ∩ 𝔇.D))
    {a₁ a₂ : ℂ} (h₁ : a₁ ∈ ball s₀ r) (h₂ : a₂ ∈ ball s₀ r) {s'' : ℂ}
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S,
      MvPolynomial.eval (I.φ (a₁ + (t : ℂ) * (a₂ - a₁)) y) 𝔇.U ≠ s'') :
    𝔇.per (push (I.φ a₁) Z) s'' = 𝔇.per (push (I.φ a₂) Z) s'' := by
  have hb := bdry_prism (hom I.φ a₁ a₂) Z
  rw [hom_zero, hom_one] at hb
  have hH := contDiff_hom I.smooth a₁ a₂
  have hP : SuppIn (prism (hom I.φ a₁ a₂) Z) (𝔇.Y ∩ {y | MvPolynomial.eval y 𝔇.U ≠ s''}) :=
    suppIn_prism hZ hH fun t ht y hy =>
      ⟨I.memY _ (seg_mem h₁ h₂ ht) y (hSK hy), hav t ht y hy⟩
  have hQ : SuppIn (prism (hom I.φ a₁ a₂) (bdry Z)) 𝔇.D :=
    suppIn_prism hbd hH fun t ht y hy => I.memD _ (seg_mem h₁ h₂ ht) y hy.1 hy.2
  have hs : 𝔇.per (bdry (prism (hom I.φ a₁ a₂) Z)) s'' = 0 :=
    LerayStokes.per_bdry_eq_zero 𝔇 _ s'' fun c hc => ⟨(hP c hc).1, fun x hx => (hP c hc).2 x hx⟩
  have hd := LerayFaces.per_eq_zero_of_suppIn_D 𝔇 _ hQ s''
  rw [hb, per_sub, per_sub, hd, sub_zero, sub_eq_zero] at hs
  exact hs

/-! ## Local systems from local triviality -/

/-- The compact set swept by a chain. -/
def swept {q N : ℕ} (Z : Chain q N) : Set (Fin N → ℂ) := ⋃ c ∈ Z.support, c '' cube q

theorem isCompact_swept {q N : ℕ} {Z : Chain q N} (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c) :
    IsCompact (swept Z) :=
  Z.support.isCompact_biUnion fun c hc =>
    (isCompact_Icc : IsCompact (cube q)).image (hZ c hc).continuous

theorem mem_swept {q N : ℕ} {Z : Chain q N} {c : Cub q N} (hc : c ∈ Z.support) {x : Fin q → ℝ}
    (hx : x ∈ cube q) : c x ∈ swept Z :=
  mem_biUnion hc (mem_image_of_mem c hx)

theorem bdry_mem_swept {q N : ℕ} {Z : Chain (q + 1) N} {c' : Cub q N} (hc' : c' ∈ (bdry Z).support)
    {x : Fin q → ℝ} (hx : x ∈ cube q) : c' x ∈ swept Z := by
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  exact mem_swept hc (insertNth_mem_cube i (ev_mem b) hx)

/-- **`LocSysHyp` from local triviality.** -/
theorem locSysHyp_of_locTriv {𝔇 : CubeDatum} (hT : LocTrivHyp 𝔇) : LocSysHyp 𝔇 := by
  obtain ⟨E, hE, hT⟩ := hT
  refine ⟨E, hE, ⟨fun ⟨Z, h1, h2, h3, hf⟩ hfg => ⟨Z, h1, h2, h3, hfg.symm.trans hf⟩, ?_⟩⟩
  intro s₀ hs₀
  obtain ⟨r, hr, hK⟩ := hT s₀ hs₀
  refine ⟨r / 2, half_pos hr, fun s hs f ⟨Z, hZY, hZrel, hZav, hfZ⟩ => ?_⟩
  -- the compact set and the isotopy
  have hZs : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => (hZY c hc).1
  set K := swept Z with hKdef
  have hKY : K ⊆ 𝔇.Y := by
    intro y hy
    obtain ⟨c, hc, x, hx, rfl⟩ := mem_iUnion₂.1 hy
    exact (hZY c hc).2 x hx
  obtain ⟨φ, hsm, hinit, hprop⟩ := hK K (isCompact_swept hZs) hKY
  let I : Iso 𝔇 s₀ r K := ⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy => (hprop a ha y hy).2.1, fun a ha y hy => (hprop a ha y hy).2.2⟩
  -- the avoidance radius
  obtain ⟨δ, hδ, hδZ⟩ := Metric.eventually_nhds_iff_ball.1 hZav
  set S : Set (Fin 𝔇.N → ℂ) := K ∩ {y | ∀ u ∈ ball s δ, MvPolynomial.eval y 𝔇.U ≠ u} with hSdef
  have hZS : SuppIn Z S := fun c hc =>
    ⟨hZs c hc, fun x hx => ⟨mem_swept hc hx, fun u hu => hδZ u hu c hc x hx⟩⟩
  have hbd : SuppIn (bdry Z) (K ∩ 𝔇.D) := fun c hc =>
    ⟨(suppIn_bdry_of_homRel 𝔇 hZrel c hc).1,
      fun x hx => ⟨bdry_mem_swept hc hx, (suppIn_bdry_of_homRel 𝔇 hZrel c hc).2 x hx⟩⟩
  have hsr : dist s s₀ < r / 2 := hs
  set a : ℂ → ℂ := fun s' => s' - s + s₀ with hadef
  have ha : ∀ s' ∈ ball s₀ (r / 2), a s' ∈ ball s₀ r := by
    intro s' hs'
    have h' : dist s' s₀ < r / 2 := hs'
    rw [mem_ball]
    calc dist (a s') s₀ = dist s' s := by simp only [hadef, dist_eq_norm, add_sub_cancel_right]
      _ ≤ dist s' s₀ + dist s s₀ := dist_triangle_right _ _ _
      _ < r := by linarith
  set f' : ℂ → ℂ := fun s' => 𝔇.per (push (φ (a s')) Z) s' with hf'def
  -- local form of the continuation
  have hL : ∀ s₁ ∈ ball s₀ (r / 2), f' =ᶠ[𝓝 s₁] 𝔇.per (push (φ (a s₁)) Z) := by
    intro s₁ hs₁
    have hs₁' : dist s₁ s₀ < r / 2 := hs₁
    set ρ := min δ (r / 2 - dist s₁ s₀) with hρ
    have hρ0 : 0 < ρ := lt_min hδ (by linarith)
    filter_upwards [ball_mem_nhds s₁ hρ0] with s' hs'
    have hs'1 : dist s' s₁ < ρ := hs'
    have hs'2 : dist s' s₀ < r / 2 := by
      have := dist_triangle s' s₁ s₀
      have := min_le_right δ (r / 2 - dist s₁ s₀)
      linarith
    refine I.per_push_eq inter_subset_left hZS hbd (ha s' hs'2) (ha s₁ hs₁) fun t ht y hy => ?_
    have hseg := seg_mem (ha s' hs'2) (ha s₁ hs₁) ht
    have hu : s' - (a s' + (t : ℂ) * (a s₁ - a s')) + s₀ = s + (t : ℂ) * (s' - s₁) := by
      simp only [hadef]; ring
    have hnorm : ‖(t : ℂ) * (s' - s₁)‖ ≤ dist s' s₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    refine I.avoid hseg hy.1 ?_ ?_
    · rw [hu, mem_ball, dist_eq_norm]
      have : s + (t : ℂ) * (s' - s₁) - s₀ = (s - s₀) + (t : ℂ) * (s' - s₁) := by ring
      rw [this]
      calc ‖(s - s₀) + (t : ℂ) * (s' - s₁)‖ ≤ ‖s - s₀‖ + ‖(t : ℂ) * (s' - s₁)‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by
          rw [← dist_eq_norm]
          have := min_le_right δ (r / 2 - dist s₁ s₀)
          have : dist s' s₁ < r / 2 := by linarith [dist_nonneg (x := s₁) (y := s₀)]
          exact add_lt_add_of_lt_of_le hsr (by linarith)
        _ = r := by ring
    · rw [hu]
      refine hy.2 _ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt hnorm (lt_of_lt_of_le hs'1 (min_le_left _ _))
  -- the pushed chain at `s₁` avoids `F_{s''}` for `s''` near `s₁`
  have hpushS : ∀ s₁ ∈ ball s₀ (r / 2), ∀ s'' ∈ ball s₁ (min δ (r / 2)),
      ∀ c ∈ (push (φ (a s₁)) Z).support, ∀ x ∈ cube (𝔇.q + 1),
        MvPolynomial.eval (c x) 𝔇.U ≠ s'' := by
    intro s₁ hs₁ s'' hs'' c' hc' x hx
    obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
    have hy := (hZS c hc).2 x hx
    have hs''1 : dist s'' s₁ < min δ (r / 2) := hs''
    have hu : s'' - a s₁ + s₀ = s + (s'' - s₁) := by simp only [hadef]; ring
    refine I.avoid (ha s₁ hs₁) hy.1 ?_ ?_
    · rw [hu, mem_ball, dist_eq_norm]
      have : s + (s'' - s₁) - s₀ = (s - s₀) + (s'' - s₁) := by ring
      rw [this]
      calc ‖(s - s₀) + (s'' - s₁)‖ ≤ ‖s - s₀‖ + ‖s'' - s₁‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact add_lt_add hsr (lt_of_lt_of_le hs''1 (min_le_right _ _))
        _ = r := by ring
    · rw [hu]
      refine hy.2 _ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact lt_of_lt_of_le hs''1 (min_le_left _ _)
  have hmin : 0 < min δ (r / 2) := lt_min hδ (half_pos hr)
  have hpushSmooth : ∀ s₁ : ℂ, ∀ c ∈ (push (φ (a s₁)) Z).support, ContDiff ℝ (⊤ : ℕ∞) c := by
    intro s₁ c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
    exact (contDiff_slice hsm _).comp (hZs c hc)
  refine ⟨f', ?_, ?_, ?_⟩
  · -- holomorphy
    intro s₁ hs₁
    refine AnalyticAt.congr ?_ (hL s₁ hs₁).symm
    exact TrivPer.analyticAt_per _ (hpushSmooth s₁)
      (hpushS s₁ hs₁ s₁ (mem_ball_self hmin))
  · -- the germ at `s`
    have h1 := hL s hs
    have has : a s = s₀ := by simp only [hadef]; ring
    rw [has, hinit, push_id] at h1
    exact h1.trans hfZ.symm
  · -- the germs are branches
    intro s' hs'
    refine ⟨push (φ (a s')) Z, ?_, ?_, ?_, hL s' hs'⟩
    · exact suppIn_push hZS (contDiff_slice hsm _) fun y hy => I.memY _ (ha s' hs') y hy.1
    · -- homologous to the standard cube
      obtain ⟨e, d, he, hd, hZd⟩ := hZrel
      have hH := contDiff_hom hsm s₀ (a s')
      have hb := bdry_prism (hom φ s₀ (a s')) Z
      rw [hom_zero, hom_one, hinit, push_id] at hb
      have hs₀b : s₀ ∈ ball s₀ r := mem_ball_self hr
      refine ⟨e - prism (hom φ s₀ (a s')) Z, d - prism (hom φ s₀ (a s')) (bdry Z),
        suppIn_sub he (suppIn_prism hZS hH fun t ht y hy => I.memY _
          (seg_mem hs₀b (ha s' hs') ht) y hy.1),
        suppIn_sub hd (suppIn_prism hbd hH fun t ht y hy =>
          I.memD _ (seg_mem hs₀b (ha s' hs') ht) y hy.1 hy.2), ?_⟩
      rw [map_sub, hb]
      have : push (φ (a s')) Z - 𝔇.σc = (Z - 𝔇.σc) - (Z - push (φ (a s')) Z) := by abel
      rw [this, hZd]
      abel
    · -- avoidance near `s'`
      filter_upwards [ball_mem_nhds s' hmin] with s'' hs''
      exact hpushS s' hs' s'' hs''

end TrivHyp

end SemialgMoments.ArithVar.VarN
