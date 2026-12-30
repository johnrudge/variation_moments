module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Units
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeProof
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndExponentials

/-!
# Base file: the OAI degree filtration for geometric systems, with all inputs discharged

The OAI library proves the degree filtration on Kontsevich–Zagier periods
(`OAI.NumberTheory.Transcendence.KZ.Degree`) for an abstract class `geo` of systems subject to
three typeclasses `Closed geo`, `Comparison geo`, `Capture geo`.  For `geo = HGeometric` all
three are available: this is exactly the content of
`OAI.NumberTheory.Transcendence.KZ.PiCost.assemblyStep`, whose hypotheses are discharged by
the `assembled` theorems of the library.  `DegreeProof.lean` only declares these instances
`local`, so we repeat the declarations here (same proofs) in order to make them available.

Everything in this file is unconditional: no `sorry`, no new axioms, no extra hypotheses.

Contents:
* the instances `Closed HGeometric`, `Comparison HGeometric`, `Capture HGeometric`;
* `exhibitsPi`: along the Hodge cocharacter, `π` deforms to the polynomial `t ↦ t·π`;
* general lemmas on `Degree.Exhibits` (`exhibits_one`, `exhibitsPow`, `exhibitsAdd`) and
  `natDegree_profile_le`.
-/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups

/-! ## Discharging the geometric inputs -/

instance instHCompThm : HComparisonTheorem := HComparisonTheorem.assembled
instance instFrameMixed : FrameMixed := FrameMixed.assembled
instance instLogComp : Geo.LogComparison := Geo.LogComparison.assembled
instance instCellCapture : CellCapture := CellCapture.assembled
instance instArchTate : ArchTateTheory := ArchTateTheory.assembled
instance instRatGenMHS : RatGenMHS := RatGenMHS.assembled

instance instClosedHGeo : Closed HGeometric := ⟨(archRule qbar).closed⟩

instance instComparisonHGeo : Comparison HGeometric where
  at_sys hx :=
    let h := HGeometric.hComparison hx
    ⟨h.generic, h.group_eq, h.mhs⟩

instance instCaptureHGeo : Capture HGeometric where
  integral {d} {x} hx := by
    refine CellCapture.capture (algebraMap ℚ ℂ) hx ((cost HGeometric d).restrictScalars ℚ)
      (fun X hX n r => entry_mem_cost ((archRule qbar).geometric_rat r) ?_ ?_)
    · change r.hsys.F _ _ = _
      rw [r.hsys_F, Cell.Frames.F, X.F_eq_top _ _ le_rfl, Submodule.comap_top]
    · change r.hsys.F _ _ = _
      rw [r.hsys_F, Cell.Frames.F, X.F_eq_bot_of_lt, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr r.bijective_B.injective]
      exact fun i => by have := hX.ge i; omega

/-! ## The Tate system -/

/-- The dual Tate system is geometric and `π` is (an algebraic multiple of) its period. -/
theorem hTate_dual_geometric : HGeometric hTate.dual := .dual geometric_hTate

theorem hTate_dual_period :
    ((⟨(2 * Complex.I)⁻¹, qbar.inv_mem (mul_mem (by simp) (Complex.isIntegral_I ℚ))⟩ : qbar) : ℂ)
      * ((hTate.dual).P⁻¹).val () () = (Real.pi : ℂ) := by
  rw [RSys.dual_P, glDual_unit, inv_inv, hTate_P_apply, tatePeriod]
  change (2 * Complex.I)⁻¹ * _ = _
  field_simp

theorem hTate_dual_act (t : ℂˣ) : ((hTate.dual).T (t, 1)).val () () = (t : ℂ) := by
  rw [RSys.dual_T, glDual_unit, ← gl1_val, map_inv,
    show gl1 (hTate.T (t, 1)) = _ from hTate_tateAction (t, 1)]
  simp

/-- `π` is exhibited, along the Hodge cocharacter, by the polynomial `t ↦ t·π`. -/
theorem exhibitsPi : Exhibits HGeometric (Real.pi : ℂ)
    (Polynomial.X * Polynomial.C (Real.pi : ℂ)) :=
  exhibits_pi (geo := HGeometric) hTate_dual_geometric _ hTate_dual_period hTate_dual_act

/-! ## General lemmas on the degree filtration -/

section General

variable {geo : HPred} [Closed geo] [Comparison geo] [Capture geo]

/-- A number admitting a presentation of degree `≤ d` has a Hodge profile of degree `≤ d`. -/
theorem natDegree_profile_le {d : ℕ} {z : ℂ} (hz : z ∈ cost geo d) :
    (profile geo z).natDegree ≤ d := by
  obtain ⟨m, X, hX, p, hp, e⟩ := hz
  obtain ⟨P, hdeg, hP⟩ := hp _ (one_mem _) _ (one_mem _) (.refl _)
  have hex : Exhibits geo z P :=
    ⟨m, X, hX, p, e, fun t => by simpa [nu] using (hP t).symm⟩
  exact Exhibits.profile_eq hex ▸ hdeg

/-- `1` is exhibited by the constant polynomial `1`. -/
theorem exhibits_one : Exhibits geo (1 : ℂ) 1 :=
  ⟨.of Unit, _, (Closed.tensor (geo := geo)).unit, 1,
    by simp [Degree.read], by simp [Degree.read]⟩

/-- Sums of exhibited numbers are exhibited by the sum of the polynomials. -/
theorem exhibitsAdd {z w : ℂ} {P Q : Polynomial ℂ}
    (h : Exhibits geo z P) (h' : Exhibits geo w Q) : Exhibits geo (z + w) (P + Q) := by
  obtain ⟨m, X, hX, p, e, h⟩ := h
  obtain ⟨n, Y, hY, q, e', h'⟩ := h'
  exact ⟨.of (m ⊕ n), _, Closed.sum hX hY, left p + right q,
    by simp [e, e'], by simp [read_left, read_right, h, h']⟩

/-- Powers of an exhibited number are exhibited by the corresponding power. -/
theorem exhibitsPow {z : ℂ} {P : Polynomial ℂ} (h : Exhibits geo z P) :
    ∀ n : ℕ, Exhibits geo (z ^ n) (P ^ n)
  | 0 => by simpa using (exhibits_one (geo := geo))
  | (n + 1) => by
      simpa [pow_succ] using Exhibits.mul (exhibitsPow h n) h

end General

end SemialgMoments

end
end
