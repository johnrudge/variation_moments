module

public import SemialgMoments.New.ArithVarTwoDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate
public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Semialgebraic lifts of families of paths to algebraic curves

`exists_sa_lift`: a jointly continuous root `θ(r, τ)` of `P(r, x(r, τ), w) = 0`
(`P ∈ ℚ̄[r][x][w]`) along a semialgebraic family of paths `x(r, τ)` in the regular locus, with a
given continuous initial value `θ(r, 0) = w₀(r)`, exists and is semialgebraic (over `∅`) on an
initial interval `r ∈ (0, ε')`.

* `sa_of_locallyConst`: a relatively clopen subset of a semialgebraic set is semialgebraic
  (BCR Thm 2.4.4 in the form needed here), from the OAI triangulation theorem: the set is a finite
  union of open simplices, each convex and so connected.
* `exists_local_graph`: the implicit function theorem for `P = 0` at a point with `∂P/∂w ≠ 0`,
  jointly in `(r, x)` (complexifying `r`).
* `isLocalHomeomorph_Esm`: hence the projection of `{P = 0, ∂P/∂w ≠ 0}` to `(r, x)` is a local
  homeomorphism.
* `exists_continuous_lift`: the fibrewise lifts (`Monodromy.liftPath`) are jointly continuous,
  by Mathlib's `IsLocalHomeomorph.continuous_lift`.
* `exists_sa_lift`: the graph of the lift is relatively clopen in the semialgebraic set
  `{P(r, x(r, τ), w) = 0}`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

/-! ## Relatively clopen subsets of semialgebraic sets -/

section Clopen

open Geo Geo.Cut

/-- An open face of the simplex is preconnected. -/
theorem isPreconnected_openFace {V : Type} [Fintype V] (F : Set V) :
    IsPreconnected {w : barycentricSimplex V | face w = F} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  apply Convex.isPreconnected
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨⟨a • u.val + b • v.val, ?_, ?_⟩, ?_, rfl⟩
  · intro i
    have := u.property.1 i; have := v.property.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, u.property.2, v.property.2, mul_one, hab]
  · simp only [mem_ofPred_eq] at hu hv
    ext i
    simp only [face, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hu' : 0 < u.val i ↔ i ∈ F := by rw [← hu]; rfl
    have hv' : 0 < v.val i ↔ i ∈ F := by rw [← hv]; rfl
    have u0 := u.property.1 i; have v0 := v.property.1 i
    constructor
    · intro h
      by_contra hi
      have e1 : u.val i = 0 := le_antisymm (not_lt.mp (fun h' => hi (hu'.mp h'))) u0
      have e2 : v.val i = 0 := le_antisymm (not_lt.mp (fun h' => hi (hv'.mp h'))) v0
      rw [e1, e2] at h; simp at h
    · intro hi
      have hui := hu'.mpr hi; have hvi := hv'.mpr hi
      rcases ha.lt_or_eq with ha | ha
      · have : 0 < a * u.val i := mul_pos ha hui
        have : 0 ≤ b * v.val i := mul_nonneg hb v0
        linarith
      · subst ha
        have hb1 : b = 1 := by linarith
        subst hb1; simpa

/-- **A relatively clopen subset of a semialgebraic set is semialgebraic** (from the
triangulation theorem: the set is a finite union of open simplices, each connected). -/
theorem sa_of_locallyConst [SA.QE] {X : Type} [TopologicalSpace X] [SACoord X] [SASpace ∅ X]
    {Z G : Set X} (hZ : SA ∅ (· ∈ Z)) (hGZ : G ⊆ Z)
    (hloc : ∀ z ∈ Z, ∀ᶠ z' in 𝓝 z, z' ∈ Z → (z' ∈ G ↔ z ∈ G)) : SA ∅ (· ∈ G) := by
  classical
  obtain ⟨V, _, _, f, K, hemb, hfsa, -, hreg⟩ :=
    triangulation (k := ∅) (B := Unit) (fun _ => Z) (fun _ => hZ)
  obtain ⟨A, hA⟩ := hreg ()
  let T : Set (Set V) := {F | ∃ z ∈ G, face (f z) = F}
  have key : ∀ x, x ∈ G ↔ x ∈ Z ∧ ∃ F ∈ T.toFinset, ∀ i, (0 < (f x).val i ↔ i ∈ F) := by
    intro x
    constructor
    · intro hx
      exact ⟨hGZ hx, face (f x), by simpa [T] using ⟨x, hx, rfl⟩, fun i => Iff.rfl⟩
    · rintro ⟨hxZ, F, hF, hxF⟩
      simp only [T, Set.mem_toFinset, mem_ofPred_eq] at hF
      obtain ⟨z, hzG, hzF⟩ := hF
      have hxF' : face (f x) = F := Set.ext hxF
      let O : Set (barycentricSimplex V) := {w | face w = F}
      have hOreg : O ⊆ f '' Z := by
        intro w hw
        have hfz : f z ∈ f '' Z := ⟨z, hGZ hzG, rfl⟩
        rw [hA] at hfz ⊢
        simp only [region, mem_ofPred_eq] at hfz ⊢
        simp only [O, mem_ofPred_eq] at hw
        rw [hw, ← hzF]; exact hfz
      let S : Set X := f ⁻¹' O
      have hSZ : S ⊆ Z := by
        intro y hy
        obtain ⟨y', hy', e⟩ := hOreg hy
        rwa [← hemb.injective e]
      have hS : IsPreconnected S := by
        rw [← hemb.isInducing.isPreconnected_image]
        have : f '' S = O := image_preimage_eq_of_subset (hOreg.trans (image_subset_range _ _))
        rw [this]; exact isPreconnected_openFace F
      have hc : ContinuousOn (fun y => decide (y ∈ G)) S := by
        intro y hy
        have h := hloc y (hSZ hy)
        rw [ContinuousWithinAt, nhds_discrete]
        refine tendsto_pure.mpr ?_
        filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y' h1 h2
        simp [h1 (hSZ h2)]
      have := hS.constant hc (x := x) (y := z) (by simp [S, O, hxF'])
        (by simp [S, O, hzF])
      simpa [hzG] using this
  refine SA.congr' (p := fun x => x ∈ Z ∧ ∃ F ∈ T.toFinset, ∀ i, (0 < (f x).val i ↔ i ∈ F))
    ?_ fun x => (key x).symm
  refine hZ.and (SA.exists_mem_finset fun F _ => SA.forall_finite fun i => ?_)
  exact (SA.lt SA.real_zero ((hfsa.val.app i))).iff SA.prop_const

end Clopen

/-! ## Local graphs give local homeomorphisms -/

section Graph

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

/-- If near each of its points a set `E ⊆ Y × W` is the graph of a continuous function, then the
projection `E → Y` is a local homeomorphism. -/
theorem isLocalHomeomorph_of_graph {E : Set (Y × W)}
    (h : ∀ e ∈ E, ∃ N : Set (Y × W), IsOpen N ∧ e ∈ N ∧ ∃ M : Set Y, IsOpen M ∧
      ∃ g : Y → W, ContinuousOn g M ∧ (∀ e' ∈ E, e' ∈ N → e'.1 ∈ M ∧ g e'.1 = e'.2) ∧
        ∀ y ∈ M, (y, g y) ∈ N → (y, g y) ∈ E) :
    IsLocalHomeomorph (fun e : E => e.val.1) := by
  classical
  intro e₀
  obtain ⟨N, hN, he₀N, M, hM, g, hg, hgr, hgE⟩ := h e₀.val e₀.property
  have hgc : ContinuousOn (fun y => (y, g y)) M := continuousOn_id.prodMk hg
  let inv : Y → E := fun y => if hy : (y, g y) ∈ E then ⟨(y, g y), hy⟩ else e₀
  have hinv : ∀ y, (y, g y) ∈ E → (inv y).val = (y, g y) := fun y hy => by
    simp only [inv, dite_eq_left hy]
  refine ⟨{ toFun := fun e : E => e.val.1
            invFun := inv
            source := {e : E | e.val ∈ N}
            target := {y | y ∈ M ∧ (y, g y) ∈ N}
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hN.preimage continuous_subtype_val
            open_target := hgc.isOpen_inter_preimage hM hN
            continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
            continuousOn_invFun := ?_ }, he₀N, rfl⟩
  · intro e he
    obtain ⟨h1, h2⟩ := hgr e.val e.property he
    refine ⟨h1, ?_⟩
    simp only [mem_ofPred_eq] at he ⊢
    rw [h2]; exact he
  · rintro y ⟨hyM, hyN⟩
    simp only [mem_ofPred_eq]
    rw [hinv y (hgE y hyM hyN)]; exact hyN
  · intro e he
    obtain ⟨-, h2⟩ := hgr e.val e.property he
    have : (e.val.1, g e.val.1) = e.val := by rw [h2]
    apply Subtype.ext
    rw [hinv _ (this ▸ e.property), this]
  · rintro y ⟨hyM, hyN⟩
    show (inv y).val.1 = y
    rw [hinv y (hgE y hyM hyN)]
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hgc.mono fun y hy => hy.1).congr fun y ⟨hyM, hyN⟩ => ?_
    simp only [Function.comp_apply]
    rw [hinv y (hgE y hyM hyN)]

end Graph

/-! ## The implicit function theorem for `P(r, x, w) = 0`, jointly in `(r, x)` -/

section Implicit

/-- The specialisation at a complex parameter `r`. -/
def spec3C (P : KZ.Qbar[X][X][X]) (r : ℂ) : ℂ[X][X] :=
  P.map (Polynomial.mapRingHom (eval₂RingHom (algebraMap KZ.Qbar ℂ) r))

/-- `P(r, x, w)` for complex `r`. -/
def evC (P : KZ.Qbar[X][X][X]) (v : (ℂ × ℂ) × ℂ) : ℂ := (spec (spec3C P v.1.1) v.1.2).eval v.2

/-- The complexification `((r, x), w) ↦ ((r, x), w)`. -/
def cplx (e : (ℝ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (((e.1.1 : ℂ), e.1.2), e.2)

lemma continuous_cplx : Continuous cplx := by unfold cplx; fun_prop

lemma ev3_eq_evC (P : KZ.Qbar[X][X][X]) (e : (ℝ × ℂ) × ℂ) :
    ev3 P e.1.1 e.1.2 e.2 = evC P (cplx e) := rfl

lemma evC_eq_sum (P : KZ.Qbar[X][X][X]) (v : (ℂ × ℂ) × ℂ) :
    evC P v = ∑ n ∈ Finset.range (P.natDegree + 1),
      (spec ((P.coeff n).map (Polynomial.mapRingHom (algebraMap KZ.Qbar ℂ))) v.1.1).eval v.1.2 *
        v.2 ^ n := by
  unfold evC
  have hdeg : (spec (spec3C P v.1.1) v.1.2).natDegree < P.natDegree + 1 :=
    Nat.lt_succ_of_le ((natDegree_map_le).trans natDegree_map_le)
  rw [eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  simp only [spec, spec3C, coeff_map, Polynomial.coe_mapRingHom, coe_evalRingHom]
  rw [Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => by simp [eval_map]

lemma analyticAt_evC (P : KZ.Qbar[X][X][X]) (v : (ℂ × ℂ) × ℂ) : AnalyticAt ℂ (evC P) v := by
  rw [show evC P = fun v => _ from funext (evC_eq_sum P)]
  refine Finset.analyticAt_fun_sum _ fun n _ => ?_
  exact ((analyticAt_spec_eval (p := (P.coeff n).map
    (Polynomial.mapRingHom (algebraMap KZ.Qbar ℂ))) v.1).comp analyticAt_fst).mul
    (analyticAt_snd.pow n)

lemma continuous_ev3 (P : KZ.Qbar[X][X][X]) :
    Continuous (fun e : (ℝ × ℂ) × ℂ => ev3 P e.1.1 e.1.2 e.2) :=
  (continuous_iff_continuousAt.mpr fun v => (analyticAt_evC P v).continuousAt).comp
    continuous_cplx

lemma derivative_spec_spec3C (P : KZ.Qbar[X][X][X]) (r x : ℂ) :
    (spec (spec3C P r) x).derivative = spec (spec3C (derivative P) r) x := by
  simp only [spec, spec3C, derivative_map]

/-- Local structure of `P = 0` at a point where `∂P/∂w ≠ 0`: near it, the zero set is the graph of
a function of `(r, x)` continuous on an open set. -/
theorem exists_local_graph (P : KZ.Qbar[X][X][X]) (e₀ : (ℝ × ℂ) × ℂ)
    (h0 : ev3 P e₀.1.1 e₀.1.2 e₀.2 = 0) (hd : ev3 (derivative P) e₀.1.1 e₀.1.2 e₀.2 ≠ 0) :
    ∃ N : Set ((ℝ × ℂ) × ℂ), IsOpen N ∧ e₀ ∈ N ∧ ∃ M : Set (ℝ × ℂ), IsOpen M ∧
      ∃ g : ℝ × ℂ → ℂ, ContinuousOn g M ∧
        (∀ e ∈ N, ev3 P e.1.1 e.1.2 e.2 = 0 → e.1 ∈ M ∧ g e.1 = e.2) ∧
        ∀ y ∈ M, (y, g y) ∈ N →
          ev3 P y.1 y.2 (g y) = 0 ∧ ev3 (derivative P) y.1 y.2 (g y) ≠ 0 := by
  set u := cplx e₀ with hu
  have ha : AnalyticAt ℂ (evC P) u := analyticAt_evC P u
  have hder : HasDerivAt (fun t => evC P (u.1, t))
      ((spec (spec3C P u.1.1) u.1.2).derivative.eval u.2) u.2 :=
    (spec (spec3C P u.1.1) u.1.2).hasDerivAt u.2
  have hd' : (spec (spec3C P u.1.1) u.1.2).derivative.eval u.2 ≠ 0 := by
    rw [derivative_spec_spec3C]; exact hd
  have hi : (fderiv ℂ (evC P) u ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    rw [((ha.differentiableAt.hasFDerivAt.comp u.2
      (hasFDerivAt_prodMk_right u.1 u.2)).unique hder.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hd'), rfl⟩
  have hc : ContDiffAt ℂ 1 (evC P) u := ha.contDiffAt
  have pn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction pn hi
  have hψ : ∀ᶠ z in 𝓝 u.1, ContinuousAt ψ z :=
    ((hc.contDiffAt_implicitFunction pn hi).eventually (by simp)).mono
      fun _ h => h.continuousAt
  have hiff := hc.eventually_apply_eq_iff_implicitFunction pn hi
  have hu0 : evC P u = 0 := h0
  have hdc : ∀ᶠ v in 𝓝 u, evC (derivative P) v ≠ 0 :=
    (analyticAt_evC (derivative P) u).continuousAt.eventually_ne hd
  obtain ⟨M', hM'1, hM'o, hM'u⟩ := eventually_nhds_iff.mp hψ
  obtain ⟨N', hN'1, hN'o, hN'u⟩ := eventually_nhds_iff.mp (hiff.and hdc)
  let ι₁ : ℝ × ℂ → ℂ × ℂ := fun y => ((y.1 : ℂ), y.2)
  have hι₁ : Continuous ι₁ := by fun_prop
  refine ⟨cplx ⁻¹' (N' ∩ Prod.fst ⁻¹' M'),
    (hN'o.inter (hM'o.preimage continuous_fst)).preimage continuous_cplx, ⟨hN'u, hM'u⟩,
    ι₁ ⁻¹' M', hM'o.preimage hι₁, fun y => ψ (ι₁ y), ?_, ?_, ?_⟩
  · intro y hy
    exact ((hM'1 _ hy).comp hι₁.continuousAt).continuousWithinAt
  · rintro e ⟨heN, heM⟩ he0
    refine ⟨heM, ?_⟩
    have := ((hN'1 _ heN).1).mp (by rw [hu0]; exact he0)
    exact this
  · rintro y hyM ⟨hyN, -⟩
    have h1 := hN'1 _ hyN
    refine ⟨?_, h1.2⟩
    have : evC P (cplx (y, ψ (ι₁ y))) = evC P u := h1.1.mpr rfl
    rw [hu0] at this; exact this

end Implicit

/-! ## The smooth part of the surface and definability -/

section Smooth

/-- The part of the surface `P(r, x, w) = 0` where `∂P/∂w ≠ 0`. -/
def Esm (P : KZ.Qbar[X][X][X]) : Set ((ℝ × ℂ) × ℂ) :=
  {e | ev3 P e.1.1 e.1.2 e.2 = 0 ∧ ev3 (derivative P) e.1.1 e.1.2 e.2 ≠ 0}

/-- The projection `(r, x, w) ↦ (r, x)` of the smooth part is a local homeomorphism. -/
theorem isLocalHomeomorph_Esm (P : KZ.Qbar[X][X][X]) :
    IsLocalHomeomorph (fun e : Esm P => e.val.1) := by
  refine isLocalHomeomorph_of_graph fun e he => ?_
  obtain ⟨N, hN, heN, M, hM, g, hg, h1, h2⟩ := exists_local_graph P e he.1 he.2
  exact ⟨N, hN, heN, M, hM, g, hg, fun e' he' heN' => h1 e' heN' he'.1,
    fun y hy hyN => h2 y hy hyN⟩

lemma ev3_derivative_ne_zero {P : KZ.Qbar[X][X][X]} {r : ℝ} {x w : ℂ}
    (hx : x ∈ Regular (spec3 P r)) (hw : ev3 P r x w = 0) : ev3 (derivative P) r x w ≠ 0 := by
  have e : ev3 (derivative P) r x w = (spec (spec3 P r) x).derivative.eval w := by
    rw [show spec3 P r = spec3C P r from rfl, derivative_spec_spec3C]; rfl
  rw [e]
  exact hx.2.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := w) hw

lemma spec_map_eval (Q : KZ.Qbar[X][X]) (r x : ℂ) :
    (spec (Q.map (Polynomial.mapRingHom (algebraMap KZ.Qbar ℂ))) r).eval x = bev Q r x := by
  rw [spec, Polynomial.map_map, eval_map, bev]
  congr 1
  exact RingHom.ext fun q => by simp [eval_map]

theorem sa_ev3 (P : KZ.Qbar[X][X][X]) {X : Type*} [Geo.SACoord X] {a : X → ℝ} {b c : X → ℂ}
    (ha : Geo.SA ∅ a) (hb : Geo.SA ∅ b) (hc : Geo.SA ∅ c) :
    Geo.SA ∅ (fun z => ev3 P (a z) (b z) (c z)) := by
  have e : (fun z => ev3 P (a z) (b z) (c z)) = fun z => ∑ n ∈ Finset.range (P.natDegree + 1),
      bev (P.coeff n) (a z) (b z) * c z ^ n := by
    funext z
    rw [ev3_eq_evC P ((a z, b z), c z), evC_eq_sum]
    simp only [cplx, spec_map_eval]
  rw [e]
  exact Geo.SA.sum fun n _ => (sa_bev _ ha.ofReal hb).mul (hc.pow n)

end Smooth

/-! ## Jointly continuous lifts -/

section Lift

/-- **Joint continuity of the lift.**  Lifting, for each `r`, the path `τ ↦ x r τ` in the regular
locus to the curve `P(r, ·, ·) = 0` from `w₀ r` gives a jointly continuous function of `(r, τ)`
(homotopy lifting for the local homeomorphism `Esm P → ℝ × ℂ`). -/
theorem exists_continuous_lift (P : KZ.Qbar[X][X][X]) {ε : ℝ} (x : ℝ → ℝ → ℂ)
    (hxc : ContinuousOn (fun q : ℝ × ℝ => x q.1 q.2) (Set.Ioo 0 ε ×ˢ Set.Icc 0 1))
    (hreg : ∀ r ∈ Set.Ioo 0 ε, ∀ τ ∈ Set.Icc (0:ℝ) 1, x r τ ∈ Monodromy.Regular (spec3 P r))
    (w₀ : ℝ → ℂ) (hw₀ : ContinuousOn w₀ (Set.Ioo 0 ε))
    (hw₀r : ∀ r ∈ Set.Ioo 0 ε, ev3 P r (x r 0) (w₀ r) = 0) :
    ∃ θ₁ : I × Set.Ioo (0:ℝ) ε → ℂ, Continuous θ₁ ∧
      (∀ p, ev3 P p.2 (x p.2 p.1) (θ₁ p) = 0) ∧ ∀ r, θ₁ (0, r) = w₀ r := by
  have hxτ : ∀ r ∈ Ioo 0 ε, ContinuousOn (x r) (Icc 0 1) := fun r hr =>
    hxc.comp (continuousOn_const.prodMk continuousOn_id) (fun τ hτ => ⟨hr, hτ⟩)
  let γ : ∀ r : Ioo (0:ℝ) ε, C(I, Regular (spec3 P r)) := fun r =>
    ⟨fun τ => ⟨x r τ, hreg r r.2 τ τ.2⟩,
      ((hxτ r r.2).comp_continuous continuous_subtype_val fun τ => τ.2).subtype_mk _⟩
  let e : ∀ r : Ioo (0:ℝ) ε, Curve (spec3 P r) := fun r =>
    ⟨(x r 0, w₀ r), hreg r r.2 0 ⟨le_rfl, zero_le_one⟩, hw₀r r r.2⟩
  have h0 : ∀ r, γ r 0 = (e r).proj := fun r => rfl
  let L := fun r => liftPath (γ r) (e r) (h0 r)
  let θ₁ : I × Ioo (0:ℝ) ε → ℂ := fun p => (L p.2 p.1).w
  have hz : ∀ p : I × Ioo (0:ℝ) ε, (L p.2 p.1).z = x p.2 p.1 := fun p =>
    liftPath_z (γ p.2) (e p.2) (h0 p.2) p.1
  have hroot : ∀ p : I × Ioo (0:ℝ) ε, ev3 P p.2 (x p.2 p.1) (θ₁ p) = 0 := by
    intro p
    have := (L p.2 p.1).root
    rw [hz p] at this
    exact this
  have hθ0 : ∀ r, θ₁ (0, r) = w₀ r := fun r => by
    simp only [θ₁, L, liftPath_zero]; rfl
  let gg : I × Ioo (0:ℝ) ε → Esm P := fun p =>
    ⟨((p.2.val, x p.2 p.1), θ₁ p), hroot p,
      ev3_derivative_ne_zero (hreg _ p.2.2 _ p.1.2) (hroot p)⟩
  let f : C(I × Ioo (0:ℝ) ε, ℝ × ℂ) :=
    ⟨fun p => (p.2.val, x p.2 p.1), (continuous_subtype_val.comp continuous_snd).prodMk
      (hxc.comp_continuous (f := fun p : I × Ioo (0:ℝ) ε => ((p.2 : ℝ), (p.1 : ℝ)))
        (by fun_prop) fun p => ⟨p.2.2, p.1.2⟩)⟩
  have cont0 : Continuous (fun r => gg (0, r)) := by
    refine continuous_induced_rng.mpr ?_
    have hw : Continuous (fun r : Ioo (0:ℝ) ε => w₀ r) :=
      hw₀.comp_continuous continuous_subtype_val fun r => r.2
    have hx0 : Continuous (fun r : Ioo (0:ℝ) ε => x r 0) :=
      hxc.comp_continuous (f := fun r : Ioo (0:ℝ) ε => ((r : ℝ), (0:ℝ))) (by fun_prop)
        fun r => ⟨r.2, le_rfl, zero_le_one⟩
    refine ((continuous_subtype_val.prodMk hx0).prodMk hw).congr fun r => ?_
    simp only [Function.comp_apply, gg, hθ0]; rfl
  have contA : ∀ r, Continuous (fun τ => gg (τ, r)) := by
    intro r
    refine continuous_induced_rng.mpr ?_
    have h1 : Continuous (fun τ : I => θ₁ (τ, r)) :=
      Curve.continuous_w.comp (L r).continuous
    have h2 : Continuous (fun τ : I => x r τ) :=
      (hxτ r r.2).comp_continuous continuous_subtype_val fun τ => τ.2
    exact ((continuous_const (y := (r : ℝ))).prodMk h2).prodMk h1
  have hsep : IsSeparatedMap (fun e : Esm P => e.val.1) := T2Space.isSeparatedMap _
  have hg : Continuous gg :=
    IsLocalHomeomorph.continuous_lift (isLocalHomeomorph_Esm P) hsep f (g := gg) rfl
      cont0 contA
  refine ⟨θ₁, ?_, hroot, hθ0⟩
  exact (continuous_snd.comp (continuous_subtype_val (p := (· ∈ Esm P)))).comp hg

end Lift

/-! ## The semialgebraic lift -/

section Main

/-- **Semialgebraic lifting.**  Let `x(r, τ)` be a semialgebraic family of paths, jointly
continuous on `(0, ε) × [0, 1]`, in the regular locus of the curves `P(r, ·, ·) = 0`
(`P ∈ ℚ̄[r][x][w]`), and let `w₀` be a continuous root at `τ = 0`.  Then on a possibly shorter
interval `(0, ε')` there is a semialgebraic, jointly continuous root `θ(r, τ)` over the family with
`θ(r, 0) = w₀(r)` (for each `r`, the lift of the path `τ ↦ x r τ` starting at `w₀ r`).

Proof: homotopy lifting for the local homeomorphism `{∂P/∂w ≠ 0, P = 0} → ℝ × ℂ` gives joint
continuity; the graph of `θ` is then relatively clopen in the semialgebraic set
`{(r, τ, w) : P(r, x(r, τ), w) = 0}` and so semialgebraic by triangulation. -/
theorem exists_sa_lift (P : KZ.Qbar[X][X][X]) {ε : ℝ} (hε : 0 < ε) (x : ℝ → ℝ → ℂ)
    (hxsa : Geo.SA ∅ (fun q : ℝ × ℝ => x q.1 q.2))
    (hxc : ContinuousOn (fun q : ℝ × ℝ => x q.1 q.2) (Set.Ioo 0 ε ×ˢ Set.Icc 0 1))
    (hreg : ∀ r ∈ Set.Ioo 0 ε, ∀ τ ∈ Set.Icc (0:ℝ) 1, x r τ ∈ Monodromy.Regular (spec3 P r))
    (w₀ : ℝ → ℂ) (hw₀ : ContinuousOn w₀ (Set.Ioo 0 ε))
    (hw₀r : ∀ r ∈ Set.Ioo 0 ε, ev3 P r (x r 0) (w₀ r) = 0) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∃ θ : ℝ → ℝ → ℂ, Geo.SA ∅ (fun q : ℝ × ℝ => θ q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × ℝ => θ q.1 q.2) (Set.Ioo 0 ε' ×ˢ Set.Icc 0 1) ∧
      (∀ r ∈ Set.Ioo 0 ε', ∀ τ ∈ Set.Icc (0:ℝ) 1, ev3 P r (x r τ) (θ r τ) = 0) ∧
      ∀ r ∈ Set.Ioo 0 ε', θ r 0 = w₀ r := by
  classical
  have : Geo.SA.QE := @Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)
  obtain ⟨θ₁, hθc, hθr, hθ0⟩ := exists_continuous_lift P x hxc hreg w₀ hw₀ hw₀r
  obtain ⟨ρ, hq0, hqε⟩ := exists_rat_btwn hε
  set ε' : ℝ := (ρ : ℝ) with hε'
  let D : Set (ℝ × ℝ) := Ioo 0 ε' ×ˢ Icc 0 1
  have hDε : ∀ {p : ℝ × ℝ}, p ∈ D → p.1 ∈ Ioo 0 ε := fun hp => ⟨hp.1.1, hp.1.2.trans hqε⟩
  let θ : ℝ → ℝ → ℂ := fun r τ =>
    if h : (r, τ) ∈ D then θ₁ (⟨τ, h.2⟩, ⟨r, hDε h⟩) else 0
  let Θ : ℝ × ℝ → ℂ := fun p => θ p.1 p.2
  have hΘ : ∀ p (h : p ∈ D), Θ p = θ₁ (⟨p.2, h.2⟩, ⟨p.1, hDε h⟩) := fun p h => by
    simp only [Θ, θ, dite_eq_left h]
  have hΘr : ∀ p ∈ D, ev3 P p.1 (x p.1 p.2) (Θ p) = 0 := fun p h => by
    rw [hΘ p h]; exact hθr _
  have hΘc : ContinuousOn Θ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous (fun p : D => θ₁ (⟨p.1.2, p.2.2⟩, ⟨p.1.1, hDε p.2⟩)) :=
      hθc.comp (by fun_prop)
    exact this.congr fun p => (hΘ p.1 p.2).symm
  have hxD : ContinuousOn (fun p : ℝ × ℝ => x p.1 p.2) D :=
    hxc.mono fun p hp => ⟨hDε hp, hp.2⟩
  refine ⟨ε', by exact_mod_cast hq0, hqε.le, θ, ?_, hΘc, fun r hr τ hτ => hΘr (r, τ) ⟨hr, hτ⟩,
    fun r hr => ?_⟩
  rotate_left
  · have h : ((r, (0:ℝ)) : ℝ × ℝ) ∈ D := ⟨hr, le_rfl, zero_le_one⟩
    have := hΘ (r, 0) h
    simp only [Θ] at this
    rw [this]
    convert hθ0 ⟨r, hDε h⟩ using 2
  -- semialgebraicity
  let Z : Set ((ℝ × ℝ) × ℂ) := {z | z.1 ∈ D ∧ ev3 P z.1.1 (x z.1.1 z.1.2) z.2 = 0}
  let G : Set ((ℝ × ℝ) × ℂ) := {z | z ∈ Z ∧ z.2 = Θ z.1}
  have hZ : Geo.SA ∅ (· ∈ Z) := by
    have hq : Geo.SA ∅ (fun _ : (ℝ × ℝ) × ℂ => ε') := Geo.SA.ratCast ρ
    have hx : Geo.SA ∅ (fun z : (ℝ × ℝ) × ℂ => x z.1.1 z.1.2) :=
      hxsa.comp (Geo.SA.self.fst)
    have he : Geo.SA ∅ (fun z : (ℝ × ℝ) × ℂ => ev3 P z.1.1 (x z.1.1 z.1.2) z.2) :=
      sa_ev3 P Geo.SA.self.fst.fst hx Geo.SA.self.snd
    simp only [Z, D, mem_prod, mem_Ioo, mem_Icc, mem_ofPred_eq]
    sadef
  have hGZ : G ⊆ Z := fun z hz => hz.1
  have hreg' : ∀ z ∈ Z, ev3 (derivative P) z.1.1 (x z.1.1 z.1.2) z.2 ≠ 0 := fun z hz =>
    ev3_derivative_ne_zero (hreg _ (hDε hz.1) _ hz.1.2) hz.2
  have hloc : ∀ z ∈ Z, ∀ᶠ z' in 𝓝 z, z' ∈ Z → (z' ∈ G ↔ z ∈ G) := by
    intro z hz
    rw [← eventually_nhdsWithin_iff]
    have hfst : Tendsto Prod.fst (𝓝[Z] z) (𝓝[D] z.1) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z' hz' => hz'.1
    have hΘz : Tendsto (fun z' : (ℝ × ℝ) × ℂ => Θ z'.1) (𝓝[Z] z) (𝓝 (Θ z.1)) :=
      (hΘc z.1 hz.1).tendsto.comp hfst
    have hxz : Tendsto (fun z' : (ℝ × ℝ) × ℂ => x z'.1.1 z'.1.2) (𝓝[Z] z)
        (𝓝 (x z.1.1 z.1.2)) :=
      (hxD z.1 hz.1).tendsto.comp hfst
    by_cases hzG : z ∈ G
    · -- near a point of the graph, the surface is the graph
      let ζ : (ℝ × ℝ) × ℂ → (ℝ × ℂ) × ℂ := fun z' => ((z'.1.1, x z'.1.1 z'.1.2), z'.2)
      let ξ : (ℝ × ℝ) × ℂ → (ℝ × ℂ) × ℂ := fun z' => ((z'.1.1, x z'.1.1 z'.1.2), Θ z'.1)
      have hζ : Tendsto ζ (𝓝[Z] z) (𝓝 (ζ z)) :=
        ((continuous_fst.comp continuous_fst).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.prodMk_nhds hxz).prodMk_nhds
          (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hξ : Tendsto ξ (𝓝[Z] z) (𝓝 (ζ z)) := by
        have : ξ z = ζ z := by simp only [ξ, ζ, hzG.2]
        rw [← this]
        exact ((continuous_fst.comp continuous_fst).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.prodMk_nhds hxz).prodMk_nhds hΘz
      have hζE : ζ z ∈ Esm P := ⟨hz.2, hreg' z hz⟩
      obtain ⟨Φ, hΦs, hΦ⟩ := isLocalHomeomorph_Esm P ⟨ζ z, hζE⟩
      obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp Φ.open_source
      have hzU : ζ z ∈ U := by
        have : (⟨ζ z, hζE⟩ : Esm P) ∈ Subtype.val ⁻¹' U := hU ▸ hΦs
        exact this
      filter_upwards [hζ (hUo.mem_nhds hzU), hξ (hUo.mem_nhds hzU), self_mem_nhdsWithin]
        with z' h1 h2 h3
      have hz'G : z' ∈ G := by
        refine ⟨h3, ?_⟩
        have hζ' : ζ z' ∈ Esm P := ⟨h3.2, hreg' z' h3⟩
        have hξ' : ξ z' ∈ Esm P := ⟨hΘr z'.1 h3.1,
          ev3_derivative_ne_zero (hreg _ (hDε h3.1) _ h3.1.2) (hΘr z'.1 h3.1)⟩
        have m1 : (⟨ζ z', hζ'⟩ : Esm P) ∈ Φ.source := by rw [← hU]; exact h1
        have m2 : (⟨ξ z', hξ'⟩ : Esm P) ∈ Φ.source := by rw [← hU]; exact h2
        have := Φ.injOn m1 m2 (by
          have e1 := congrFun hΦ ⟨ζ z', hζ'⟩
          have e2 := congrFun hΦ ⟨ξ z', hξ'⟩
          rw [← e1, ← e2])
        exact congrArg (fun e : Esm P => e.val.2) this
      exact iff_of_true hz'G hzG
    · have hne : z.2 - Θ z.1 ≠ 0 := sub_ne_zero.mpr fun h => hzG ⟨hz, h⟩
      have ht : Tendsto (fun z' : (ℝ × ℝ) × ℂ => z'.2 - Θ z'.1) (𝓝[Z] z) (𝓝 (z.2 - Θ z.1)) :=
        (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hΘz
      filter_upwards [ht.eventually_ne hne] with z' h1
      exact iff_of_false (fun h => h1 (sub_eq_zero.mpr h.2)) hzG
  have hG := sa_of_locallyConst hZ hGZ hloc
  rw [Geo.SA.graph_iff]
  have hD : Geo.SA ∅ (fun t : (ℝ × ℝ) × ℂ => t.1 ∈ D) := by
    have hq : Geo.SA ∅ (fun _ : (ℝ × ℝ) × ℂ => ε') := Geo.SA.ratCast ρ
    simp only [D, mem_prod, mem_Ioo, mem_Icc]
    sadef
  refine (hG.or (hD.not.and (Geo.SA.self.snd.eq Geo.SA.zero))).congr' fun t => ?_
  change t ∈ G ∨ (t.1 ∉ D ∧ t.2 = 0) ↔ Θ t.1 = t.2
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h.2.symm
    · simp only [Θ, θ, dite_eq_right h1, h2]
  · intro h
    by_cases hD : t.1 ∈ D
    · exact Or.inl ⟨⟨hD, h ▸ hΘr t.1 hD⟩, h.symm⟩
    · refine Or.inr ⟨hD, ?_⟩
      rw [← h]; simp only [Θ, θ, dite_eq_right hD]

end Main

end SemialgMoments.ArithVar.Two

