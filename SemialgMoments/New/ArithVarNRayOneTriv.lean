module

public import SemialgMoments.New.ArithVarNRayOneAn

/-!
# Transport of plane paths from a base point of the ray

Data: a family of plane curves `P(r, x, w) = 0` over `ℚ̄` (`FamOK P D B r₂`), an end-point
polynomial `E ∈ ℚ̄[r][x]` and an algebraic base point `x₀` with `E(r, x₀) = 0`.

* `root_analytic`: a continuous root of a family of polynomials which is regular at `r₀` is near
  `r₀` the restriction of a holomorphic function;
* `exists_config_triv`: a shear isotopy `h_r` (`0 < r < ε`) of `ℂ`, the identity at a base point
  `rs`, fixing `x₀` and carrying the zeros of `B(rs, ·)` and of `E(rs, ·)` onto those of
  `B(r, ·)`, `E(r, ·)` (from `Two.exists_shear`), with continuous enumerations of the zeros of
  `E` and of the sheets over `x₀`;
* `exists_code`, `vtx`: polygons with Gaussian-rational inner vertices are coded by lists;
* `transport_point`: a path at `r` from `x₀` to a zero of `E`, avoiding the zeros of `B`, has the
  period of the transport `h_r ∘ π` (lifted to the curve) of a coded polygon `π` at `rs`;
* `exists_family`: the transported, lifted polygon of a code is a jointly continuous family over
  `(0, ε)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Polynomial unitInterval
open OAI.NumberTheory.Transcendence Problem26

namespace SemialgMoments.ArithVar.VarN.RayOne

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl
open SemialgMoments.ArithVar.Two

/-! ## Analytic roots -/

/-- A continuous root of `p(r, ·)` (`r` real) at a regular point `r₀` is near `r₀` the
restriction of a holomorphic function. -/
theorem root_analytic {p : ℂ[X][X]} {k : ℝ → ℂ} {r₀ : ℝ} (hreg : (r₀ : ℂ) ∈ Regular p)
    (hk : ContinuousAt k r₀) (hroot : ∀ᶠ r : ℝ in 𝓝 r₀, (spec p (r : ℂ)).eval (k r) = 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ r₀ ∧ ∀ᶠ r in 𝓝 r₀, k r = φ r := by
  set Bl := localBranches hreg with hBl
  obtain ⟨j, hj⟩ := Bl.exists_eq Bl.center_mem hroot.self_of_nhds
  refine ⟨Bl.φ j, Bl.analytic j _ Bl.center_mem, ?_⟩
  have hcofR : ∀ i, ContinuousAt (fun r : ℝ => Bl.φ i r) r₀ := fun i =>
    ((Bl.continuousOn i).continuousAt (isOpen_ball.mem_nhds Bl.center_mem)).comp
      Complex.continuous_ofReal.continuousAt
  have hne : ∀ᶠ r in 𝓝 r₀, ∀ i, i ≠ j → k r ≠ Bl.φ i r := by
    refine eventually_all.mpr fun i => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hc : ContinuousAt (fun r : ℝ => k r - Bl.φ i r) r₀ := hk.sub (hcofR i)
      have hne0 : k r₀ - Bl.φ i r₀ ≠ 0 := by
        rw [hj]; exact sub_ne_zero.mpr fun h => hij (Bl.inj _ Bl.center_mem h).symm
      filter_upwards [hc.eventually_ne hne0] with z hz _ using sub_ne_zero.mp hz
  have hball : ∀ᶠ r : ℝ in 𝓝 r₀, (r : ℂ) ∈ ball (r₀ : ℂ) Bl.ε :=
    (Complex.continuous_ofReal.tendsto r₀).eventually (isOpen_ball.mem_nhds Bl.center_mem)
  filter_upwards [hne, hroot, hball] with r hz hr hb
  obtain ⟨i, hi⟩ := Bl.exists_eq hb hr
  by_cases hij : i = j
  · rw [hi, hij]
  · exact absurd hi (hz i hij)

/-! ## Polygonal paths depend only on their vertices -/

theorem polyPath_congr {N : ℕ} {v v' : ℕ → ℂ} (h : ∀ i ≤ N, v i = v' i) :
    polyPath N v = polyPath N v' := by
  funext t
  simp only [polyPath]
  rw [h 0 (Nat.zero_le _)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [h i hi'.le, h (i + 1) hi']


/-! ## The fibre polynomial over the base point -/

/-- `P(r, x₀, w) ∈ ℚ̄[r][w]`. -/
def Pat (P : KZ.Qbar[X][X][X]) (x₀ : KZ.Qbar) : KZ.Qbar[X][X] := P.map (evalRingHom (C x₀))

theorem bev_Pat (P : KZ.Qbar[X][X][X]) (x₀ : KZ.Qbar) (z w : ℂ) :
    bev (Pat P x₀) z w = Two.evC P ((z, (x₀ : ℂ)), w) := by
  simp only [bev, Pat, Two.evC, spec, spec3C, eval₂_map]
  rw [eval_map, eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_eval₂RingHom,
    coe_mapRingHom]
  rw [eval_map]
  rw [eval, ← coe_eval₂RingHom (algebraMap KZ.Qbar ℂ) z, hom_eval₂]
  congr 1
  · simp


theorem specR_Pat_ne_zero {P D : KZ.Qbar[X][X][X]} {B : KZ.Qbar[X][X]} {r₂ : ℝ}
    (hfam : FamOK P D B r₂) {x₀ : KZ.Qbar} {r : ℝ} (hr : r ∈ Ioc 0 r₂)
    (hx₀ : bev B (r : ℂ) (x₀ : ℂ) ≠ 0) : specR (Pat P x₀) r ≠ 0 := by
  have hreg := ((hfam r hr).2 _ hx₀).1
  have hne := spec_ne_zero hreg.1
  intro h0
  apply hne
  refine Polynomial.funext fun w => ?_
  have := congrArg (fun p => p.eval w) h0
  simp only [eval_specR, bev_Pat, eval_zero] at this
  rw [eval_zero, ← this]
  rfl

/-- The roots of `P(r, x₀, ·)`. -/
theorem ev3_Pat (P : KZ.Qbar[X][X][X]) (x₀ : KZ.Qbar) (r : ℝ) (w : ℂ) :
    ev3 P r (x₀ : ℂ) w = bev (Pat P x₀) (r : ℂ) w := by
  rw [bev_Pat]; rfl

/-! ## The configuration trivialisation -/

/-- **Trivialisation of the configuration** (zeros of `B`, zeros of `E`, the base point `x₀`, and
the sheets over `x₀`). -/
theorem exists_config_triv {P D : KZ.Qbar[X][X][X]} {B E : KZ.Qbar[X][X]} {x₀ : KZ.Qbar} {r₂ : ℝ}
    (hr₂ : 0 < r₂) (hfam : FamOK P D B r₂) (hE : ∀ r ∈ Ioc (0 : ℝ) r₂, specR E r ≠ 0)
    (hx₀ : ∀ r ∈ Ioc (0 : ℝ) r₂, bev B (r : ℂ) (x₀ : ℂ) ≠ 0) :
    ∃ (ε rs : ℝ) (h hinv : ℝ → ℂ → ℂ) (ME M₀ : ℕ),
      0 < ε ∧ ε ≤ r₂ ∧ 0 < rs ∧ rs < ε ∧
      ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℂ => hinv q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ioo 0 ε, ∀ w, hinv r (h r w) = w ∧ h r (hinv r w) = w) ∧
      (∀ w, h rs w = w) ∧
      (∀ r ∈ Ioo 0 ε, h r (x₀ : ℂ) = x₀) ∧
      (∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) (h r x) = 0 ↔ bev B (rs : ℂ) x = 0) ∧
      (∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev E (r : ℂ) x = 0 ↔ ∃ k < ME, x = sigma E k r) ∧
      (∀ k < ME, ContinuousOn (sigma E k) (Ioo 0 ε)) ∧
      (∀ r ∈ Ioo 0 ε, ∀ k < ME, h r (sigma E k rs) = sigma E k r) ∧
      (∀ r ∈ Ioo 0 ε, ∀ w : ℂ, ev3 P r (x₀ : ℂ) w = 0 ↔ ∃ m < M₀, w = sigma (Pat P x₀) m r) ∧
      (∀ m < M₀, ContinuousOn (sigma (Pat P x₀) m) (Ioo 0 ε)) := by
  classical
  obtain ⟨εB, hεB, hεBr₂, MB, hBc, hBr⟩ := exists_roots_enum B hr₂ (fun r hr => (hfam r hr).1)
  obtain ⟨εE, hεE, hεEr₂, ME, hEc, hEr⟩ := exists_roots_enum E hr₂ hE
  obtain ⟨ε0, hε0, hε0r₂, M₀, h0c, h0r⟩ := exists_roots_enum (Pat P x₀) hr₂
    (fun r hr => specR_Pat_ne_zero hfam hr (hx₀ r hr))
  set ε₃ := min εB (min εE ε0) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min hεB (lt_min hεE hε0)
  have hε₃B : ε₃ ≤ εB := min_le_left _ _
  have hε₃E : ε₃ ≤ εE := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃0' : ε₃ ≤ ε0 := (min_le_right _ _).trans (min_le_right _ _)
  set z : Fin (MB + ME + 1) → ℝ → ℂ := fun a =>
    if (a : ℕ) < MB then sigma B a else if (a : ℕ) < MB + ME then sigma E (a - MB)
      else fun _ => (x₀ : ℂ) with hzdef
  have hz : ∀ a, Geo.SA ∅ (z a) := by
    intro a
    simp only [hzdef]
    split_ifs
    exacts [sa_sigma B a, sa_sigma E _, sa_qbar x₀.2]
  have hzc : ∀ a, ContinuousOn (z a) (Ioo 0 ε₃) := by
    intro a
    simp only [hzdef]
    split_ifs with h1 h2
    · exact (hBc a h1).mono (Ioo_subset_Ioo_right hε₃B)
    · exact (hEc _ (by omega)).mono (Ioo_subset_Ioo_right hε₃E)
    · exact continuousOn_const
  have hdich : ∀ a b, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ r ∈ Ioo 0 ε, z a r = z b r) ∨ (∀ r ∈ Ioo 0 ε, z a r ≠ z b r) := by
    intro a b
    have ha := hz a
    have hb := hz b
    have hp : Geo.SA ∅ (fun r => z a r = z b r) := by sadef
    obtain ⟨δ, hδ, -, hδp⟩ := germ_dichotomy hp one_pos
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    rcases hδp with h | h
    · exact Or.inl fun r hr => h r ⟨hr.1, hr.2.trans_le hε.2⟩
    · exact Or.inr fun r hr => h r ⟨hr.1, hr.2.trans_le hε.2⟩
  obtain ⟨ε₄, hall, hε₄⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b => hdich a b).and
    (Ioc_mem_nhdsGT hε₃0)).exists
  obtain ⟨ε, rs, h, hinv, lam, Nd, hε, hεle, hrs, hrsε, -, -, -, hhc, hinvc, hhinv, hz',
    hid, -, -, -⟩ :=
    exists_shear z hz hε₄.1 (fun a => (hzc a).mono (Ioo_subset_Ioo_right hε₄.2)) hall
  have hε3 : ε ≤ ε₃ := hεle.trans hε₄.2
  have hrsI : rs ∈ Ioo 0 ε := ⟨hrs, hrsε⟩
  have hsigB : ∀ r ∈ Ioo 0 ε, ∀ k < MB, h r (sigma B k rs) = sigma B k r := by
    intro r hr k hk
    have := hz' r hr ⟨k, by omega⟩
    simpa [hzdef, hk] using this
  have hsigE : ∀ r ∈ Ioo 0 ε, ∀ k < ME, h r (sigma E k rs) = sigma E k r := by
    intro r hr k hk
    have := hz' r hr ⟨MB + k, by omega⟩
    have h1 : ¬ MB + k < MB := by omega
    have h2 : MB + k < MB + ME := by omega
    simpa [hzdef, h1, h2] using this
  have hfix : ∀ r ∈ Ioo 0 ε, h r (x₀ : ℂ) = x₀ := by
    intro r hr
    have := hz' r hr ⟨MB + ME, by omega⟩
    simpa [hzdef] using this
  have hmem : ∀ r ∈ Ioo 0 ε, ∀ ε' : ℝ, ε₃ ≤ ε' → ε' ≤ r₂ → r ∈ Ioo 0 ε' ∧ r ∈ Ioc 0 r₂ :=
    fun r hr ε' h1 h2 => ⟨⟨hr.1, hr.2.trans_le (hε3.trans h1)⟩,
      ⟨hr.1, (hr.2.trans_le (hε3.trans (h1.trans h2))).le⟩⟩
  have hrootB : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) x = 0 ↔ ∃ k < MB, x = sigma B k r := by
    intro r hr
    have hr1 : r ∈ Ioo 0 εB := ⟨hr.1, hr.2.trans_le (hε3.trans hε₃B)⟩
    have hrr : r ∈ Ioc 0 r₂ := ⟨hr1.1, (hr1.2.trans_le hεBr₂).le⟩
    exact (roots_eq_sigma (rootsAt_finite (hfam r hrr).1).1 (hBr r hr1).1 (hBr r hr1).2).1
  have hrootE : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev E (r : ℂ) x = 0 ↔ ∃ k < ME, x = sigma E k r := by
    intro r hr
    have hr1 : r ∈ Ioo 0 εE := ⟨hr.1, hr.2.trans_le (hε3.trans hε₃E)⟩
    have hrr : r ∈ Ioc 0 r₂ := ⟨hr1.1, (hr1.2.trans_le hεEr₂).le⟩
    exact (roots_eq_sigma (rootsAt_finite (hE r hrr)).1 (hEr r hr1).1 (hEr r hr1).2).1
  have hroot0 : ∀ r ∈ Ioo 0 ε, ∀ w : ℂ, ev3 P r (x₀ : ℂ) w = 0 ↔
      ∃ m < M₀, w = sigma (Pat P x₀) m r := by
    intro r hr w
    have hr1 : r ∈ Ioo 0 ε0 := ⟨hr.1, hr.2.trans_le (hε3.trans hε₃0')⟩
    have hrr : r ∈ Ioc 0 r₂ := ⟨hr1.1, (hr1.2.trans_le hε0r₂).le⟩
    rw [ev3_Pat]
    exact (roots_eq_sigma (rootsAt_finite (specR_Pat_ne_zero hfam hrr (hx₀ r hrr))).1
      (h0r r hr1).1 (h0r r hr1).2).1 w
  refine ⟨ε, rs, h, hinv, ME, M₀, hε, hε3.trans (hε₃B.trans hεBr₂), hrs, hrsε, hhc, hinvc, hhinv,
    hid, hfix, fun r hr x => ?_, hrootE,
    fun k hk => (hEc k hk).mono (Ioo_subset_Ioo_right (hε3.trans hε₃E)), hsigE, hroot0,
    fun m hm => (h0c m hm).mono (Ioo_subset_Ioo_right (hε3.trans hε₃0'))⟩
  rw [hrootB r hr, hrootB rs hrsI]
  constructor
  · rintro ⟨k, hk, e⟩
    refine ⟨k, hk, ?_⟩
    rw [← hsigB r hr k hk] at e
    have := congrArg (hinv r) e
    rwa [(hhinv r hr _).1, (hhinv r hr _).1] at this
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, hsigB r hr k hk⟩


/-! ## Codes of polygons -/

/-- The vertices coded by `(x₀, e, l)`: `x₀`, the Gaussian rationals `l`, then `e`. -/
def vtx (x₀ e : ℂ) (l : List (ℚ × ℚ)) (i : ℕ) : ℂ :=
  if i = 0 then x₀ else if i = l.length + 1 then e else
    ((l.getD (i - 1) (0, 0)).1 : ℂ) + ((l.getD (i - 1) (0, 0)).2 : ℂ) * Complex.I

/-- Every polygon with Gaussian-rational inner vertices is coded. -/
theorem exists_code {Np : ℕ} {v : ℕ → ℂ} (hNp : 0 < Np)
    (hvg : ∀ i, 0 < i → i < Np → ∃ a b : ℚ, v i = (a : ℂ) + (b : ℂ) * Complex.I) :
    ∃ l : List (ℚ × ℚ), l.length + 1 = Np ∧ polyPath Np v = polyPath Np (vtx (v 0) (v Np) l) := by
  classical
  choose a b hab using hvg
  refine ⟨List.ofFn (fun j : Fin (Np - 1) => (a (j + 1) (by omega) (by omega),
    b (j + 1) (by omega) (by omega))), by simp; omega, polyPath_congr fun i hi => ?_⟩
  simp only [vtx]
  split_ifs with h0 h1
  · rw [h0]
  · simp at h1; rw [show Np = i by omega]
  · simp only [List.length_ofFn] at h1
    have hi0 : 0 < i := Nat.pos_of_ne_zero h0
    have hiN : i < Np := by omega
    have hlt : i - 1 < (List.ofFn (fun j : Fin (Np - 1) => (a (j + 1) (by omega) (by omega),
        b (j + 1) (by omega) (by omega)))).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
    simp only
    have e : (i - 1 : ℕ) + 1 = i := by omega
    rw [hab i hi0 hiN]
    congr 2 <;> simp only [e]

/-! ## Transport of a single path to a coded family -/

/-- **Transport of a path at `r` to the base point.**  A path at `r` on the curve, avoiding the
zeros of `B`, from `x₀` to a zero of `E`, has the period of the transported polygon of some code
(with any lift `θ` starting at the same sheet). -/
theorem transport_point {P N D : KZ.Qbar[X][X][X]} {B E : KZ.Qbar[X][X]} {x₀ : KZ.Qbar}
    {r₂ ε rs : ℝ} (hfam : FamOK P D B r₂) (hεr₂ : ε ≤ r₂) (hrs : rs ∈ Ioo 0 ε)
    {h hinv : ℝ → ℂ → ℂ} {ME : ℕ}
    (hhc : ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo 0 ε ×ˢ univ))
    (hinvc : ContinuousOn (fun q : ℝ × ℂ => hinv q.1 q.2) (Ioo 0 ε ×ˢ univ))
    (hhinv : ∀ r ∈ Ioo 0 ε, ∀ w, hinv r (h r w) = w ∧ h r (hinv r w) = w)
    (hfix : ∀ r ∈ Ioo 0 ε, h r (x₀ : ℂ) = x₀)
    (hB : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) (h r x) = 0 ↔ bev B (rs : ℂ) x = 0)
    (hrootE : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev E (r : ℂ) x = 0 ↔ ∃ k < ME, x = sigma E k r)
    (hsigE : ∀ r ∈ Ioo 0 ε, ∀ k < ME, h r (sigma E k rs) = sigma E k r)
    {r : ℝ} (hr : r ∈ Ioo 0 ε) {γ : I → ℂ × ℂ} (hγ : Continuous γ)
    (hon : ∀ τ, ev3 P r (γ τ).1 (γ τ).2 = 0 ∧ bev B (r : ℂ) (γ τ).1 ≠ 0)
    (h0 : (γ 0).1 = x₀) (h1 : bev E (r : ℂ) (γ 1).1 = 0) :
    ∃ (k : ℕ) (l : List (ℚ × ℚ)), k < ME ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        bev B (rs : ℂ) (polyPath (l.length + 1) (vtx x₀ (sigma E k rs) l) τ) ≠ 0) ∧
      ∀ θ : I → ℂ, Continuous θ →
        (∀ t : I, ev3 P r (h r (polyPath (l.length + 1) (vtx x₀ (sigma E k rs) l) t)) (θ t) = 0) →
        θ 0 = (γ 0).2 →
        per (spec3 P r) (Rfun N D r) γ = per (spec3 P r) (Rfun N D r)
          (fun t => (h r (polyPath (l.length + 1) (vtx x₀ (sigma E k rs) l) t), θ t)) := by
  have hrr : r ∈ Ioc 0 r₂ := ⟨hr.1, (hr.2.trans_le hεr₂).le⟩
  have hhr : Continuous (h r) :=
    hhc.comp_continuous (f := fun w : ℂ => (r, w)) (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  have hinvr : Continuous (hinv r) :=
    hinvc.comp_continuous (f := fun w : ℂ => (r, w)) (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  -- pull back to the base point
  set γ' : I → ℂ := fun t => hinv r (γ t).1 with hγ'
  have hγ'c : Continuous γ' := hinvr.comp hγ.fst
  set U : Set ℂ := {x | bev B (rs : ℂ) x ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun (Two.continuous_bev B rs) continuous_const
  have hγ'U : ∀ t, γ' t ∈ U := fun t => by
    simp only [hUdef, mem_ofPred_eq, hγ', Ne]
    rw [← hB r hr, (hhinv r hr _).2]
    exact (hon t).2
  obtain ⟨Np, v, hNp, hv0, hvN, hvg, H₀, hH₀, hH0, hH1, hHs0, hHs1, hHU⟩ :=
    exists_poly_homotopy hU hγ'c hγ'U
  -- the end points
  have hx₀' : γ' 0 = x₀ := by
    simp only [hγ', h0]
    have := (hhinv r hr (x₀ : ℂ)).1
    rwa [hfix r hr] at this
  obtain ⟨k, hk, hke⟩ := (hrootE r hr _).1 h1
  have hend : γ' 1 = sigma E k rs := by
    simp only [hγ', hke]
    rw [← hsigE r hr k hk, (hhinv r hr _).1]
  obtain ⟨l, hl, hpoly⟩ := exists_code hNp hvg
  rw [hv0, hvN, hx₀', hend] at hpoly
  refine ⟨k, l, hk, ?_, ?_⟩
  · rw [hl, ← hpoly]
    intro τ hτ
    have := hHU (1, ⟨τ, hτ⟩); rwa [hH1] at this
  rw [hl, ← hpoly]
  intro θ hθ hθr hθ0
  set G : Set ℂ := {x | bev B (r : ℂ) x ≠ 0} with hGdef
  have hG : ∀ x ∈ G, x ∈ Regular (spec3 P r) ∧ ∀ w, (spec (spec3 P r) x).eval w = 0 →
      AnalyticAt ℂ (fun q : ℂ × ℂ => Rfun N D r q.1 q.2) (x, w) := by
    intro x hx
    refine ⟨((hfam r hrr).2 x hx).1, fun w hw => ?_⟩
    exact analyticAt_rfun N D r (q := (x, w)) (((hfam r hrr).2 x hx).2 w hw)
  have hπ : Continuous (fun t : I => polyPath Np v t) :=
    (continuous_polyPath Np v).comp continuous_subtype_val
  have hpB : ∀ t : I, bev B (r : ℂ) (h r (polyPath Np v t)) ≠ 0 := fun t => by
    rw [Ne, hB r hr, ← hH1]; exact hHU _
  have hγend : ∀ t : I, h r (γ' t) = (γ t).1 := fun t => (hhinv r hr _).2
  refine per_eq_of_homotopy hγ ((hhr.comp hπ).prodMk hθ)
    (fun t => onCurve_of_fam hfam hrr (hon t).2 (hon t).1)
    (fun t => onCurve_of_fam hfam hrr (hpB t) (hθr t)) ?_ G hG (fun q => h r (H₀ q))
    (hhr.comp hH₀) (fun t => by rw [hH0, hγend]) (fun t => by rw [hH1])
    (fun s => by rw [hHs0, hγend]) (fun s => by rw [hHs1, hγend]) (fun q => ?_)
  · refine Prod.ext ?_ hθ0.symm
    show (γ 0).1 = h r (polyPath Np v ((0 : I) : ℝ))
    rw [Set.Icc.coe_zero, polyPath_zero, hv0, hγend]
  · simp only [hGdef, mem_ofPred_eq, Ne]
    rw [hB r hr]; exact hHU q


/-! ## The transported families -/

/-- **The family of a code.**  A polygon `π` at the base point avoiding the zeros of `B(rs, ·)`,
starting at `x₀`, transported by `h_r` and lifted to the curves starting on the sheet `σ_m` over
`x₀`. -/
theorem exists_family {P D : KZ.Qbar[X][X][X]} {B : KZ.Qbar[X][X]} {x₀ : KZ.Qbar}
    {r₂ ε rs : ℝ} (hfam : FamOK P D B r₂) (hεr₂ : ε ≤ r₂)
    {h : ℝ → ℂ → ℂ}
    (hhc : ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo 0 ε ×ˢ univ))
    (hfix : ∀ r ∈ Ioo 0 ε, h r (x₀ : ℂ) = x₀)
    (hB : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) (h r x) = 0 ↔ bev B (rs : ℂ) x = 0)
    {π : ℝ → ℂ} (hπ : Continuous π) (hπ0 : π 0 = x₀)
    (hπB : ∀ τ ∈ Icc (0 : ℝ) 1, bev B (rs : ℂ) (π τ) ≠ 0)
    {w₀ : ℝ → ℂ} (hw₀ : ContinuousOn w₀ (Ioo 0 ε))
    (hw₀r : ∀ r ∈ Ioo 0 ε, ev3 P r (x₀ : ℂ) (w₀ r) = 0) :
    ∃ c : ℝ → I → ℂ × ℂ, ContinuousOn (fun q : ℝ × I => c q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ioo 0 ε, ∀ τ : I, (c r τ).1 = h r (π τ) ∧ ev3 P r (c r τ).1 (c r τ).2 = 0) ∧
      ∀ r ∈ Ioo 0 ε, (c r 0).2 = w₀ r := by
  classical
  set x : ℝ → ℝ → ℂ := fun r τ => h r (π τ) with hxdef
  have hxc : ContinuousOn (fun q : ℝ × ℝ => x q.1 q.2) (Ioo 0 ε ×ˢ Icc 0 1) :=
    hhc.comp (f := fun q : ℝ × ℝ => (q.1, π q.2))
      (continuous_fst.prodMk (hπ.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have hreg : ∀ r ∈ Ioo 0 ε, ∀ τ ∈ Icc (0 : ℝ) 1, x r τ ∈ Regular (spec3 P r) := by
    intro r hr τ hτ
    have hrr : r ∈ Ioc 0 r₂ := ⟨hr.1, (hr.2.trans_le hεr₂).le⟩
    refine ((hfam r hrr).2 _ ?_).1
    rw [Ne, hB r hr]; exact hπB τ hτ
  have hx0 : ∀ r ∈ Ioo 0 ε, x r 0 = x₀ := fun r hr => by simp only [hxdef, hπ0, hfix r hr]
  obtain ⟨θ₁, hθ₁, hθr, hθ0⟩ := exists_continuous_lift P x hxc hreg w₀ hw₀
    (fun r hr => by rw [hx0 r hr]; exact hw₀r r hr)
  refine ⟨fun r τ => (h r (π τ), if hr : r ∈ Ioo 0 ε then θ₁ (τ, ⟨r, hr⟩) else 0), ?_,
    fun r hr τ => ⟨rfl, ?_⟩, fun r hr => ?_⟩
  · refine ContinuousOn.prodMk ?_ ?_
    · exact hhc.comp (f := fun q : ℝ × I => (q.1, π q.2))
        (continuous_fst.prodMk (hπ.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
        fun q hq => ⟨hq.1, mem_univ _⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (Ioo 0 ε ×ˢ (univ : Set I)).domRestrict
          (fun q : ℝ × I => if hr : q.1 ∈ Ioo 0 ε then θ₁ (q.2, ⟨q.1, hr⟩) else 0) =
          fun p => θ₁ (p.1.2, ⟨p.1.1, p.2.1⟩) := by
        funext p
        exact dite_eq_left p.2.1
      rw [e]
      exact hθ₁.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
  · simp only [dite_eq_left hr]
    exact hθr (τ, ⟨r, hr⟩)
  · simp only [dite_eq_left hr]
    exact hθ0 ⟨r, hr⟩

end SemialgMoments.ArithVar.VarN.RayOne
