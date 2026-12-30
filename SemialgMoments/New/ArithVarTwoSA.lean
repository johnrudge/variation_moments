module

public import SemialgMoments.New.ArithVarTwoConfig
public import SemialgMoments.New.OneVarStructureSA
public import SemialgMoments.New.ArithVarTwoLift

/-!
# Semialgebraicity of the integrands

* `sa_ev3`, `sa_rfun`: `P(r, x, w)` and `N/D` are semialgebraic in semialgebraic arguments;
* `analyticAt_rfun`: `N/D` is holomorphic in `(x, w)` where `D ≠ 0`;
* `sa_deriv₂`: the derivative in the second variable of a semialgebraic function of two real
  variables is semialgebraic;
* `sa_polyPath`: a polygonal path with semialgebraic (constant) vertices is semialgebraic.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem ev3_eq_sum (P : KZ.Qbar[X][X][X]) (r : ℝ) (x w : ℂ) :
    ev3 P r x w = ∑ i ∈ Finset.range (P.natDegree + 1),
      (∑ j ∈ Finset.range ((P.coeff i).natDegree + 1),
        ((P.coeff i).coeff j).eval₂ (algebraMap KZ.Qbar ℂ) (r : ℂ) * x ^ j) * w ^ i := by
  simp only [ev3, spec, spec3]
  rw [eval_eq_sum_range' (n := P.natDegree + 1)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom, eval_map,
      eval₂_eq_sum_range]
    rfl
  · calc ((P.map (Polynomial.mapRingHom (eval₂RingHom (algebraMap KZ.Qbar ℂ) (r : ℂ)))).map
          (evalRingHom x)).natDegree ≤ P.natDegree :=
          natDegree_map_le.trans natDegree_map_le
      _ < P.natDegree + 1 := Nat.lt_succ_self _

theorem sa_eval₂_qbar (c : KZ.Qbar[X]) {X : Type*} [Geo.SACoord X] {f : X → ℂ}
    (hf : Geo.SA ∅ f) : Geo.SA ∅ (fun y => c.eval₂ (algebraMap KZ.Qbar ℂ) (f y)) := by
  have e : (fun y => c.eval₂ (algebraMap KZ.Qbar ℂ) (f y)) = fun y =>
      ∑ k ∈ Finset.range (c.natDegree + 1), algebraMap KZ.Qbar ℂ (c.coeff k) * f y ^ k := by
    funext y; rw [eval₂_eq_sum_range]
  rw [e]
  exact Geo.SA.sum fun k _ => Geo.SA.mul (sa_qbar (c.coeff k).2) (Geo.SA.pow hf k)

-- `sa_ev3` is in `ArithVarTwoLift`.

theorem sa_rfun (N D : KZ.Qbar[X][X][X]) {X : Type*} [Geo.SACoord X] {fr : X → ℝ}
    {fx fw : X → ℂ} (hr : Geo.SA ∅ fr) (hx : Geo.SA ∅ fx) (hw : Geo.SA ∅ fw) :
    Geo.SA ∅ (fun y => Rfun N D (fr y) (fx y) (fw y)) :=
  Geo.SA.div (sa_ev3 N hr hx hw) (sa_ev3 D hr hx hw)

theorem analyticAt_ev3 (P : KZ.Qbar[X][X][X]) (r : ℝ) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => ev3 P r q.1 q.2) q :=
  analyticAt_spec_eval (p := spec3 P r) q

theorem analyticAt_rfun (N D : KZ.Qbar[X][X][X]) (r : ℝ) {q : ℂ × ℂ} (hD : ev3 D r q.1 q.2 ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => Rfun N D r q.1 q.2) q :=
  (analyticAt_ev3 N r q).div (analyticAt_ev3 D r q) hD

/-- The derivative in the second variable of a semialgebraic function is semialgebraic. -/
theorem sa_deriv₂ {F : ℝ → ℝ → ℂ} (hF : Geo.SA ∅ (fun q : ℝ × ℝ => F q.1 q.2)) :
    Geo.SA ∅ (fun q : ℝ × ℝ => deriv (F q.1) q.2) := by
  rw [Geo.SA.graph_iff]
  let HD : ℝ × ℝ → ℂ → Prop := fun x y => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, |t| < δ → ‖F x.1 (x.2 + t) - F x.1 x.2 - (t : ℂ) * y‖ ≤ ε * |t|
  have hHD : ∀ x y, HD x y ↔ HasDerivAt (F x.1) y x.2 := by
    intro x y
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    simp only [HD, Metric.eventually_nhds_iff, dist_zero_right, Real.norm_eq_abs,
      Complex.real_smul, gt_iff_lt]
  have hF' : Geo.SA ∅ (fun q : (ℝ × ℝ) × ℝ => F q.1.1 (q.1.2 + q.2)) := by
    have : Geo.SA ∅ (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 + q.2)) := by sadef
    exact hF.comp this
  have hF0 : Geo.SA ∅ (fun q : ℝ × ℝ => F q.1 q.2) := hF
  have key : Geo.SA ∅ (fun p : (ℝ × ℝ) × ℂ => ((∃ y' : ℂ, HD p.1 y') ∧ HD p.1 p.2) ∨
      ((¬ ∃ y' : ℂ, HD p.1 y') ∧ p.2 = 0)) := by
    simp only [HD]; sadef
  refine key.congr fun p => propext ?_
  simp only [hHD]
  by_cases hdf : DifferentiableAt ℝ (F p.1.1) p.1.2
  · have h1 : ∃ y', HasDerivAt (F p.1.1) y' p.1.2 := ⟨_, hdf.hasDerivAt⟩
    simp only [h1, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun h => h.deriv, fun h => h ▸ hdf.hasDerivAt⟩
  · have h1 : ¬ ∃ y', HasDerivAt (F p.1.1) y' p.1.2 := fun ⟨y', hy⟩ => hdf hy.differentiableAt
    simp only [h1, false_and, not_false_eq_true, true_and, false_or,
      deriv_zero_of_not_differentiableAt hdf]
    exact eq_comm

theorem sa_clampI {X : Type*} [Geo.SACoord X] {f : X → ℝ} (hf : Geo.SA ∅ f) :
    Geo.SA ∅ (fun y => clampI (f y)) := by
  unfold clampI; sadef

/-- A polygonal path with semialgebraic vertices is semialgebraic. -/
theorem sa_polyPath {X : Type*} [Geo.SACoord X] (N : ℕ) (v : ℕ → ℂ)
    (hv : ∀ i ≤ N, Geo.SA ∅ (fun _ : X => v i)) {f : X → ℝ} (hf : Geo.SA ∅ f) :
    Geo.SA ∅ (fun y => polyPath N v (f y)) := by
  unfold polyPath
  refine Geo.SA.add (hv 0 (Nat.zero_le _)) (Geo.SA.sum fun i hi => ?_)
  have hi' : i < N := Finset.mem_range.1 hi
  have h1 := hv (i + 1) hi'
  have h2 := hv i hi'.le
  have h3 : Geo.SA ∅ (fun y => clampI ((N : ℝ) * f y - i)) := sa_clampI (by sadef)
  sadef

end SemialgMoments.ArithVar.Two
