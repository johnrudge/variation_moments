module

public import SemialgMoments.Families.Growth1Gen
public import SemialgMoments.Families.OMin
public import SemialgMoments.New.MassHypAll

/-!
# Fat fibres of a null semialgebraic set

`fat_finite`: if `Z ⊆ ℝ^{1+q}` is semialgebraic and null, then only finitely many fibres
`Z_r = {x : (r,x) ∈ Z}` have positive measure.

The set of `r` for which `Z_r` contains a box is semialgebraic. It is null by Fubini, hence it has
empty interior, hence it is finite. A fibre that contains no box has empty interior, hence it is
null.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence Geo

namespace SemialgMoments.Growth1Gen

variable {q : ℕ}

/-- The fibre of `Z` over `r`. -/
def fibre (Z : Set (Fin (q + 1) → ℝ)) (r : ℝ) : Set (Fin q → ℝ) := {x | Fin.cons r x ∈ Z}

theorem sa_fibre {k : Set ℝ} {Z : Set (Fin (q + 1) → ℝ)} (hZ : SA k fun z => z ∈ Z) (r : ℝ) :
    SA (insert r k) fun x => x ∈ fibre Z r := by
  have hZ' : SA (insert r k) fun z => z ∈ Z := hZ.mono (subset_insert r k)
  have hr : SA.Const (insert r k) r := SA.of_mem (mem_insert r k)
  simp only [fibre, mem_ofPred_eq]
  sadef

/-- **Fat fibres are finite.** -/
theorem fat_finite {k : Set ℝ} {Z : Set (Fin (q + 1) → ℝ)} (hZ : SA k fun z => z ∈ Z)
    (h0 : volume Z = 0) : {r : ℝ | volume (fibre Z r) ≠ 0}.Finite := by
  classical
  set S : Set ℝ := {r | ∃ x : Fin q → ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ x' : Fin q → ℝ, (∀ i, |x' i - x i| < ε) → Fin.cons r x' ∈ Z} with hS_def
  have hSsa : SA k fun r : ℝ => r ∈ S := by
    simp only [hS_def, mem_ofPred_eq]
    sadef
  -- a fibre over a point outside `S` is null
  have hsub : {r : ℝ | volume (fibre Z r) ≠ 0} ⊆ S := by
    intro r hr
    by_contra hrS
    apply hr
    refine SemialgMoments.VolTame.volume_zero_of_sa (sa_fibre hZ r) ?_
    refine eq_empty_iff_forall_notMem.2 fun x hx => hrS ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    refine ⟨x, ε, hε, fun x' hx' => ?_⟩
    have : x' ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact hx' i
    exact (interior_subset (hball this) : x' ∈ fibre Z r)
  refine Set.Finite.subset ?_ hsub
  refine SemialgMoments.Families.OMin.finite_of_interior_empty hSsa ?_
  -- `S` has empty interior, by Fubini
  have hZm : MeasurableSet Z := SemialgMoments.VolTame.measurableSet_of_sa hZ
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
  set Z' : Set (ℝ × (Fin q → ℝ)) := e.symm ⁻¹' Z
  have hZ'm : MeasurableSet Z' := e.symm.measurable hZm
  have hZ'0 : (volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ)) Z' = 0 := by
    rw [← Measure.volume_eq_prod, hmp.measure_preimage hZm.nullMeasurableSet, h0]
  rw [Measure.measure_prod_null hZ'm] at hZ'0
  have hfib : ∀ r, Prod.mk r ⁻¹' Z' = fibre Z r := fun r => by
    ext x
    simp only [Z', mem_preimage, fibre, mem_ofPred_eq]
    rw [MassHypAll.symm_piFinSuccAbove_zero]
  have hnull : volume S = 0 := by
    refine measure_mono_null (fun r hr => ?_) (ae_iff.1 hZ'0)
    obtain ⟨x, ε, hε, hbox⟩ := hr
    simp only [mem_ofPred_eq, hfib, Pi.zero_apply]
    refine (lt_of_lt_of_le (Metric.measure_ball_pos volume x hε) (measure_mono ?_)).ne'
    intro x' hx'
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hx'
    exact hbox x' fun i => by rw [← Real.dist_eq]; exact hx' i
  refine eq_empty_iff_forall_notMem.2 fun r hr => ?_
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior r hr
  have : volume (Metric.ball r η) ≤ volume S :=
    measure_mono fun x hx => interior_subset (hball hx)
  rw [hnull, Real.volume_ball] at this
  have : (0 : ENNReal) < ENNReal.ofReal (2 * η) := ENNReal.ofReal_pos.2 (by linarith)
  exact absurd ‹ENNReal.ofReal (2 * η) ≤ 0› (not_le.2 this)

end SemialgMoments.Growth1Gen

end
