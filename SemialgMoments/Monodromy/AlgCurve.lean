module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-!
# The Riemann surface of an algebraic function, as a covering space

For `p(z, w) ∈ ℂ[z][w]` this file constructs the classical unramified covering attached to the
algebraic function `w(z)` defined by `p(z, w) = 0`:

* `Regular p`: the points `z` where the leading coefficient does not vanish and the specialised
  polynomial `p(z, ·)` has simple roots.  It is open (`isOpen_regular`).
* `exists_local_branches`: around a regular point there are `deg_w p` holomorphic functions with
  pairwise distinct values, which are exactly the roots of `p(z, ·)`.
* `Curve p`: the set of `(z, w)` with `z` regular and `p(z, w) = 0`, and
  `Curve.proj : Curve p → Regular p`.
* `isCoveringMap_proj`: the projection is a covering map, with fibres of cardinality `deg_w p`.

Analytic continuation of a branch along a path in `Regular p` is then *path lifting*, and the
monodromy theorem is Mathlib's homotopy lifting theorem.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology Metric Set

namespace SemialgMoments.Monodromy

variable (p : ℂ[X][X])

/-- The specialisation `p(z, ·)`. -/
def spec (z : ℂ) : ℂ[X] := p.map (evalRingHom z)

variable {p}

lemma spec_eval (z w : ℂ) :
    (spec p z).eval w = ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n).eval z * w ^ n := by
  rw [spec, eval_map, eval₂_eq_sum_range]; rfl

lemma leadingCoeff_spec {z : ℂ} (hz : p.leadingCoeff.eval z ≠ 0) :
    (spec p z).leadingCoeff = p.leadingCoeff.eval z :=
  leadingCoeff_map_of_leadingCoeff_ne_zero _ hz

lemma natDegree_spec {z : ℂ} (hz : p.leadingCoeff.eval z ≠ 0) :
    (spec p z).natDegree = p.natDegree :=
  natDegree_map_of_leadingCoeff_ne_zero _ hz

lemma spec_ne_zero {z : ℂ} (hz : p.leadingCoeff.eval z ≠ 0) : spec p z ≠ 0 := by
  intro h
  have := leadingCoeff_spec hz
  rw [h, leadingCoeff_zero] at this
  exact hz this.symm

lemma analyticAt_spec_eval (x : ℂ × ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => (spec p x.1).eval x.2) x := by
  simp only [spec_eval]
  refine Finset.analyticAt_fun_sum _ fun n _ => ?_
  exact ((AnalyticOnNhd.eval_polynomial (p.coeff n) x.1 trivial).comp
    (f := Prod.fst) (x := x) analyticAt_fst).mul (analyticAt_snd.pow n)

variable (p) in
/-- The regular locus of `p`: the leading coefficient does not vanish and `p(z, ·)` has only
simple roots. -/
def Regular : Set ℂ := {z | p.leadingCoeff.eval z ≠ 0 ∧ (spec p z).Separable}

/-- Analytic implicit function theorem for a simple root. -/
lemma exists_analytic_root {z₀ w₀ : ℂ} (h0 : (spec p z₀).eval w₀ = 0)
    (hd : (spec p z₀).derivative.eval w₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = w₀ ∧ ∀ᶠ z in 𝓝 z₀, (spec p z).eval (g z) = 0 := by
  set f : ℂ × ℂ → ℂ := fun x => (spec p x.1).eval x.2 with hf
  have h : AnalyticAt ℂ f (z₀, w₀) := analyticAt_spec_eval _
  have hder : HasDerivAt (fun t => f (z₀, t)) ((spec p z₀).derivative.eval w₀) w₀ :=
    (spec p z₀).hasDerivAt w₀
  have hi : (fderiv ℂ f (z₀, w₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp w₀
      (hasFDerivAt_prodMk_right z₀ w₀)).unique hder.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hd), rfl⟩
  have hc := h.contDiffAt (n := ⊤)
  have pn : ((⊤ : WithTop ℕ∞)) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans h0⟩

/-- **Local structure at a regular point.**  Around a regular point there are `deg_w p`
holomorphic root functions with pairwise distinct values. -/
theorem exists_local_branches {z₀ : ℂ} (hz : z₀ ∈ Regular p) :
    ∃ (ε : ℝ) (φ : Fin p.natDegree → ℂ → ℂ), 0 < ε ∧
      (∀ j, AnalyticOnNhd ℂ (φ j) (ball z₀ ε)) ∧
      (∀ z ∈ ball z₀ ε, p.leadingCoeff.eval z ≠ 0) ∧
      (∀ z ∈ ball z₀ ε, ∀ j, (spec p z).eval (φ j z) = 0) ∧
      (∀ z ∈ ball z₀ ε, Function.Injective fun j => φ j z) := by
  obtain ⟨hlead, hsep⟩ := hz
  have hne := spec_ne_zero hlead
  have hnodup : (spec p z₀).roots.Nodup := nodup_roots hsep
  have hcard : (spec p z₀).roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits (spec p z₀)).natDegree_eq_card_roots, natDegree_spec hlead]
  let en := Finset.equivFinOfCardEq hcard
  let w : Fin p.natDegree → ℂ := fun j => (en.symm j).1
  have hw : ∀ j, (spec p z₀).eval (w j) = 0 := fun j =>
    ((mem_roots hne).mp (Multiset.mem_toFinset.mp (en.symm j).2))
  have hwinj : Function.Injective w := fun i j h => en.symm.injective (Subtype.ext h)
  have hwd : ∀ j, (spec p z₀).derivative.eval (w j) ≠ 0 := fun j =>
    hsep.eval₂_derivative_ne_zero _ (by simpa using hw j)
  choose g hg hg0 hgroot using fun j => exists_analytic_root (hw j) (hwd j)
  have hlead' : ∀ᶠ z in 𝓝 z₀, p.leadingCoeff.eval z ≠ 0 :=
    (p.leadingCoeff.continuous.continuousAt).eventually_ne hlead
  have hdist : ∀ᶠ z in 𝓝 z₀, ∀ i j, i ≠ j → g i z ≠ g j z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have : ContinuousAt (fun z => g i z - g j z) z₀ :=
        (hg i).continuousAt.sub (hg j).continuousAt
      have hne0 : g i z₀ - g j z₀ ≠ 0 := by
        rw [hg0, hg0]; exact sub_ne_zero.mpr fun h => hij (hwinj h)
      filter_upwards [this.eventually_ne hne0] with z hz _ using sub_ne_zero.mp hz
  have hall := ((eventually_all.mpr fun j => (hg j).eventually_analyticAt).and
    (hlead'.and ((eventually_all.mpr hgroot).and hdist)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨ε, g, hε, fun j z hz => (hball z hz).1 j, fun z hz => (hball z hz).2.1,
    fun z hz => (hball z hz).2.2.1, fun z hz i j h => ?_⟩
  by_contra hij
  exact (hball z hz).2.2.2 i j hij h

variable (p) in
/-- Local branch data at `z₀`: `deg_w p` holomorphic root functions on a disc, with pairwise
distinct values. -/
structure LocalBranches (z₀ : ℂ) where
  /-- radius of the disc -/
  ε : ℝ
  /-- the branches -/
  φ : Fin p.natDegree → ℂ → ℂ
  pos : 0 < ε
  analytic : ∀ j, AnalyticOnNhd ℂ (φ j) (ball z₀ ε)
  lead : ∀ z ∈ ball z₀ ε, p.leadingCoeff.eval z ≠ 0
  root : ∀ z ∈ ball z₀ ε, ∀ j, (spec p z).eval (φ j z) = 0
  inj : ∀ z ∈ ball z₀ ε, Function.Injective fun j => φ j z

/-- A choice of local branches at a regular point. -/
def localBranches {z₀ : ℂ} (hz : z₀ ∈ Regular p) : LocalBranches p z₀ :=
  let h := exists_local_branches hz
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.2.2.2.2⟩

namespace LocalBranches

variable {z₀ : ℂ} (B : LocalBranches p z₀)

lemma center_mem : z₀ ∈ ball z₀ B.ε := mem_ball_self B.pos

lemma roots_toFinset {z : ℂ} (hz : z ∈ ball z₀ B.ε) :
    (spec p z).roots.toFinset = Finset.univ.image (fun j => B.φ j z) ∧ (spec p z).roots.Nodup := by
  have hne := spec_ne_zero (B.lead z hz)
  have hsub : Finset.univ.image (fun j => B.φ j z) ⊆ (spec p z).roots.toFinset := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (B.root z hz j))
  have hcardT : (Finset.univ.image (fun j => B.φ j z)).card = p.natDegree := by
    rw [Finset.card_image_of_injective _ (B.inj z hz), Finset.card_univ, Fintype.card_fin]
  have h1 : (spec p z).roots.toFinset.card ≤ (spec p z).roots.card := Multiset.toFinset_card_le _
  have h2 : (spec p z).roots.card ≤ p.natDegree :=
    (card_roots' _).trans_eq (natDegree_spec (B.lead z hz))
  have h3 := Finset.card_le_card hsub
  refine ⟨(Finset.eq_of_subset_of_card_le hsub (by omega)).symm, ?_⟩
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)

/-- Every root of `p(z, ·)` near `z₀` is the value of one of the local branches. -/
lemma exists_eq {z : ℂ} (hz : z ∈ ball z₀ B.ε) {w : ℂ} (hw : (spec p z).eval w = 0) :
    ∃ j, w = B.φ j z := by
  have hne := spec_ne_zero (B.lead z hz)
  have : w ∈ (spec p z).roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hw)
  rw [(B.roots_toFinset hz).1] at this
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp this
  exact ⟨j, rfl⟩

lemma regular {z : ℂ} (hz : z ∈ ball z₀ B.ε) : z ∈ Regular p :=
  ⟨B.lead z hz, (nodup_roots_iff_of_splits (spec_ne_zero (B.lead z hz))
    (IsAlgClosed.splits _)).mp (B.roots_toFinset hz).2⟩

lemma continuousOn (j : Fin p.natDegree) : ContinuousOn (B.φ j) (ball z₀ B.ε) :=
  (B.analytic j).continuousOn

end LocalBranches

variable (p) in
/-- The regular locus is open. -/
theorem isOpen_regular : IsOpen (Regular p) :=
  isOpen_iff_mem_nhds.mpr fun _ hz =>
    mem_of_superset (ball_mem_nhds _ (localBranches hz).pos) fun _ h => (localBranches hz).regular h

variable (p) in
/-- The affine curve `p(z, w) = 0` over the regular locus. -/
abbrev Curve : Type := {x : ℂ × ℂ // x.1 ∈ Regular p ∧ (spec p x.1).eval x.2 = 0}

namespace Curve

/-- The base point `z`. -/
def z (e : Curve p) : ℂ := e.1.1

/-- The value `w`. -/
def w (e : Curve p) : ℂ := e.1.2

/-- The projection to the regular locus. -/
def proj (e : Curve p) : Regular p := ⟨e.1.1, e.2.1⟩

lemma continuous_z : Continuous (z : Curve p → ℂ) := continuous_fst.comp continuous_subtype_val

lemma continuous_w : Continuous (w : Curve p → ℂ) := continuous_snd.comp continuous_subtype_val

lemma continuous_proj : Continuous (proj : Curve p → Regular p) :=
  continuous_z.subtype_mk _

@[simp] lemma coe_proj (e : Curve p) : (proj e : ℂ) = e.z := rfl

lemma root (e : Curve p) : (spec p e.z).eval e.w = 0 := e.2.2

@[ext] lemma ext {e e' : Curve p} (hz : e.z = e'.z) (hw : e.w = e'.w) : e = e' :=
  Subtype.ext (Prod.ext hz hw)

end Curve

namespace LocalBranches

variable {z₀ : ℂ} (B : LocalBranches p z₀)

/-- The `j`-th sheet of the curve over the disc. -/
def sheet (j : Fin p.natDegree) : Set (Curve p) := {e | e.z ∈ ball z₀ B.ε ∧ e.w = B.φ j e.z}

lemma sheet_eq (j : Fin p.natDegree) :
    B.sheet j = ⋂ i : Fin p.natDegree, if i = j then Curve.z ⁻¹' ball z₀ B.ε else
      Curve.z ⁻¹' ball z₀ B.ε ∩ (fun e : Curve p => e.w - B.φ i e.z) ⁻¹' {0}ᶜ := by
  ext e
  simp only [sheet, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨hz, hw⟩ i
    split_ifs with hij
    · exact hz
    · refine ⟨hz, ?_⟩
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, sub_eq_zero]
      rw [hw]
      exact fun h => hij (B.inj _ hz h).symm
  · intro h
    have hz : e.z ∈ ball z₀ B.ε := by simpa using h j
    refine ⟨hz, ?_⟩
    obtain ⟨i, hi⟩ := B.exists_eq hz e.root
    by_cases hij : i = j
    · rw [hi, hij]
    · have := h i
      rw [ite_eq_right hij] at this
      exact absurd (sub_eq_zero.mpr hi) this.2

lemma isOpen_sheet (j : Fin p.natDegree) : IsOpen (B.sheet j) := by
  rw [sheet_eq]
  have hO : IsOpen (Curve.z (p := p) ⁻¹' ball z₀ B.ε) := isOpen_ball.preimage Curve.continuous_z
  refine isOpen_iInter_of_finite fun i => ?_
  split_ifs
  · exact hO
  · refine ContinuousOn.isOpen_inter_preimage ?_ hO isOpen_compl_singleton
    exact Curve.continuous_w.continuousOn.sub
      ((B.continuousOn i).comp Curve.continuous_z.continuousOn fun _ h => h)

/-- The section of the projection along the `j`-th sheet. -/
def sec (j : Fin p.natDegree) (z : {z : Regular p // (z : ℂ) ∈ ball z₀ B.ε}) : Curve p :=
  ⟨((z : Regular p), B.φ j z.1), z.1.2, B.root _ z.2 j⟩

lemma continuous_sec (j : Fin p.natDegree) : Continuous (B.sec j) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun z : {z : Regular p // (z : ℂ) ∈ ball z₀ B.ε} => ((z : Regular p) : ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact h1.prodMk ((B.continuousOn j).comp_continuous h1 fun z => z.2)

lemma sec_mem_sheet (j : Fin p.natDegree) (z) : B.sec j z ∈ B.sheet j := ⟨z.2, rfl⟩

lemma proj_sec (j : Fin p.natDegree) (z) : (B.sec j z).proj = z.1 := rfl

/-- The trivialisation of the projection over the disc. -/
def trivialization [Nonempty (Fin p.natDegree)] [Nonempty (Regular p → Curve p)] :
    Bundle.Trivialization (Fin p.natDegree) (Curve.proj (p := p)) := by
  have hV : IsOpen {z : Regular p | (z : ℂ) ∈ ball z₀ B.ε} :=
    isOpen_ball.preimage continuous_subtype_val
  refine IsOpen.trivializationDiscrete (f := Curve.proj (p := p)) B.sheet
    {z : Regular p | (z : ℂ) ∈ ball z₀ B.ε} hV ?_ ?_ ?_ ?_ ?_
  · intro j W hW
    constructor
    · exact fun h => (h.preimage Curve.continuous_proj).inter (B.isOpen_sheet j)
    · intro h
      have : W = Subtype.val '' ((B.sec j) ⁻¹' (Curve.proj ⁻¹' W ∩ B.sheet j)) := by
        ext z
        constructor
        · intro hz
          exact ⟨⟨z, hW hz⟩, ⟨hz, B.sec_mem_sheet j _⟩, rfl⟩
        · rintro ⟨z', hz', rfl⟩
          exact hz'.1
      rw [this]
      exact hV.isOpenMap_subtype_val _ (h.preimage (B.continuous_sec j))
  · intro j e he e' he' h
    have hz : e.z = e'.z := congrArg Subtype.val h
    exact Curve.ext hz (by rw [he.2, he'.2, hz])
  · intro j z hz
    exact ⟨B.sec j ⟨z, hz⟩, B.sec_mem_sheet j _, rfl⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun e hi hj => hij (B.inj _ hi.1 ?_)
    change B.φ i e.z = B.φ j e.z
    rw [← hi.2, ← hj.2]
  · intro e he
    obtain ⟨j, hj⟩ := B.exists_eq he e.root
    exact mem_iUnion.mpr ⟨j, he, hj⟩

lemma mem_baseSet_trivialization [Nonempty (Fin p.natDegree)] [Nonempty (Regular p → Curve p)]
    (h : z₀ ∈ Regular p) : (⟨z₀, h⟩ : ↥(Regular p)) ∈ B.trivialization.baseSet :=
  B.center_mem

end LocalBranches

variable (p) in
/-- **The Riemann surface of an algebraic function is a covering of the regular locus.** -/
theorem isCoveringMap_proj : IsCoveringMap (Curve.proj (p := p)) := by
  rcases isEmpty_or_nonempty (Curve p) with h | ⟨⟨e₀⟩⟩
  · exact IsCoveringMap.of_isEmpty _
  have hd : Nonempty (Fin p.natDegree) := by
    obtain ⟨j, -⟩ := (localBranches e₀.2.1).exists_eq (localBranches e₀.2.1).center_mem e₀.root
    exact ⟨j⟩
  obtain ⟨j⟩ := hd
  have hs : Nonempty (Regular p → Curve p) :=
    ⟨fun x => ⟨(x, (localBranches x.2).φ j x), x.2,
      (localBranches x.2).root _ (localBranches x.2).center_mem j⟩⟩
  have : Nonempty (Fin p.natDegree) := ⟨j⟩
  exact IsCoveringMap.mk _ (fun _ => Fin p.natDegree)
    (fun x => (localBranches x.2).trivialization)
    (fun x => (localBranches x.2).mem_baseSet_trivialization x.2)

end SemialgMoments.Monodromy
