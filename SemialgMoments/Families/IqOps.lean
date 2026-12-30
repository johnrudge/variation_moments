module

public import SemialgMoments.Families.SADeriv
public import SemialgMoments.New.ArithVarTwoConfig

/-!
# Operations on `ℐ_q` used by the transport lemma

Milestone 2 towards `RayFibHyp`.

* `inI_of_setIntegral`: `r ↦ ∫_{x ∈ A} K(r, x) dx` is in `ℐ_q` for `A` semialgebraic over `∅` and
  `K` semialgebraic over `∅` with integrable fibres on `A` (e.g. one simplex `τ` of the
  triangulation, with the pull-back density `K_τ`).
* `InI.mul_inv`: `ℐ_q` is stable under multiplication by `r⁻¹` (the factor `t⁻¹` in `RayFibHyp`).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.ArithVar

variable {q : ℕ}

theorem mem_interior_box {A : Set (Fin q → ℝ)} {x : Fin q → ℝ} :
    x ∈ interior A ↔ ∃ δ : ℝ, δ > 0 ∧ ∀ y, (∀ i, |y i - x i| < δ) → y ∈ A := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine exists_congr fun δ => and_congr_right fun hδ => ⟨fun h y hy => h ?_, fun h y hy => h y ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq]; exact hy i
  · intro i; have := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hy) i; rwa [Real.dist_eq] at this

theorem sa_interior_k {k : Set ℝ} {A : Set (Fin q → ℝ)} (hA : SA k fun x => x ∈ A) :
    SA k fun x => x ∈ interior A := by
  have : (fun x => x ∈ interior A) = fun x => ∃ δ : ℝ, δ > 0 ∧
      ∀ y, (∀ i, |y i - x i| < δ) → y ∈ A := funext fun x => propext mem_interior_box
  rw [this]; sadef

/-- Semialgebraic sets are null-measurable. -/
theorem nullMeasurableSet_of_sa {A : Set (Fin q → ℝ)} (hA : SA Set.univ fun x => x ∈ A) :
    NullMeasurableSet A volume := by
  have hB : SA Set.univ fun x => x ∈ A \ interior A := by
    have := sa_interior_k hA
    show SA Set.univ fun x => x ∈ A ∧ ¬ x ∈ interior A; sadef
  have hi : interior (A \ interior A) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : interior (A \ interior A) ⊆ interior A :=
      interior_maximal ((interior_subset).trans Set.sdiff_subset) isOpen_interior
    exact (interior_subset hx).2 (h1 hx)
  have h0 := volume_of_interior_empty hB hi
  have : A = interior A ∪ (A \ interior A) := by
    rw [union_sdiff_cancel interior_subset]
  rw [this]
  exact isOpen_interior.measurableSet.nullMeasurableSet.union (NullMeasurableSet.of_null h0)

/-- **A parameter integral over a semialgebraic domain is in `ℐ_q`.** -/
theorem inIK_of_setIntegral {k : Set ℝ} {A : Set (Fin q → ℝ)} (hA : SA k fun x => x ∈ A)
    {K : (Fin (q + 1) → ℝ) → ℂ} (hK : SA k K) {P : ℝ → ℂ}
    (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (ArithVar.fib K r) A ∧ P r = ∫ x in A, ArithVar.fib K r x) :
    InIK k q P := by
  classical
  set K' : (Fin (q + 1) → ℝ) → ℂ := fun y => if Fin.tail y ∈ A then K y else 0
  have hK' : SA k K' := by unfold K' Fin.tail; sadef
  refine ⟨K', hK', ?_⟩
  have hfib : ∀ r, ArithVar.fib K' r = A.indicator (ArithVar.fib K r) := fun r => by
    funext x
    simp only [ArithVar.fib, K', Fin.tail_cons, indicator]
  have hAm := nullMeasurableSet_of_sa hA.to_univ
  filter_upwards [hP] with r ⟨hi, he⟩
  rw [hfib, integral_indicator₀ hAm]
  exact ⟨hi.integrable_indicator₀ hAm, he⟩

/-- **`ℐ_q` is stable under `r ↦ r⁻¹`.** -/
theorem _root_.SemialgMoments.ArithVar.InIK.mul_inv {k : Set ℝ} {P : ℝ → ℂ} (h : InIK k q P) : InIK k q fun r => ((r : ℂ))⁻¹ * P r := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  set K' : (Fin (q + 1) → ℝ) → ℂ := fun y => ((y 0 : ℝ) : ℂ)⁻¹ * K y
  have hK' : SA k K' := by unfold K'; sadef
  refine ⟨K', hK', ?_⟩
  filter_upwards [hK.ev] with r ⟨hi, he⟩
  have hf : ArithVar.fib K' r = fun x => ((r : ℂ))⁻¹ * ArithVar.fib K r x := by
    funext x; simp [ArithVar.fib, K']
  rw [hf, he, integral_const_mul]
  exact ⟨hi.const_mul _, rfl⟩

theorem inI_of_setIntegral {A : Set (Fin q → ℝ)} (hA : SA ∅ fun x => x ∈ A)
    {K : (Fin (q + 1) → ℝ) → ℂ} (hK : SA ∅ K) {P : ℝ → ℂ}
    (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (ArithVar.fib K r) A ∧ P r = ∫ x in A, ArithVar.fib K r x) :
    InI q P := inIK_of_setIntegral hA hK hP

theorem InI.mul_inv {P : ℝ → ℂ} (h : InI q P) : InI q fun r => ((r : ℂ))⁻¹ * P r :=
  InIK.mul_inv h

end SemialgMoments.Families.OMin
