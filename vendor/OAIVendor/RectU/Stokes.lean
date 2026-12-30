module

public import OAIVendor.RectU.Cylinder
public import Problem26.S4.GraphTrick
public import Problem26.ThmZ.Statement
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Stokes' theorem for continuous `SA univ` maps of the cube

Port of `Problem26/S4/SATame.lean` and `Problem26/ThmZ/Charts.lean` (cube_moments) from
semialgebraic maps without parameters (`SA ∅`) to semialgebraic maps with real parameters
(`SA univ`), using the rectilinearisation `RectU.complete` (real coefficients).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence RectU Geo
open scoped ContDiff

namespace Problem26.S4U

open Problem26.S4

variable {d n N : ℕ}

/-! ## Integration over a rectilinearising cover -/

lemma interior_compl_images_empty {ι : Type} {τ : ι → MapBox N} (h : Cover box τ) :
    interior (box \ ⋃ k, τ k '' box) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hxb : x ∈ box := (interior_subset hx).1
  have hcl := h.dense hxb
  rw [mem_closure_iff] at hcl
  obtain ⟨y, hyU, hyI⟩ := hcl _ isOpen_interior hx
  exact (interior_subset hyU).2 hyI

lemma null_compl_images {ι : Type} [Finite ι] {τ : ι → MapBox N} (h : Cover box τ) :
    volume (box \ ⋃ k, τ k '' box) = 0 := by
  have hτ : ∀ k, SA univ (τ k) := fun k => (h.chart k).sa
  have hsa : SA univ (fun x => x ∈ box \ ⋃ k, τ k '' box) := by
    simp only [Set.mem_sdiff, mem_iUnion, mem_image, box, mem_univ_pi, mem_Ioo]
    sadef
  exact (qf_univ hsa).volume_zero_of_interior_empty (algebraMap ℝ ℝ).injective
    (interior_compl_images_empty h)

/-! ## The good class -/

/-- The class: `SA univ` and continuous on the closed cube. -/
def SACU (d N : ℕ) (Φ : (Fin d → ℝ) → (Fin N → ℝ)) : Prop :=
  SA univ Φ ∧ ContinuousOn Φ (Cube d)

lemma sa_face (i : Fin (n + 1)) {ε : ℝ} (hε : ε ∈ ({0, 1} : Set ℝ)) : SA univ (face i ε) := by
  refine SA.pi_iff.mpr fun k => ?_
  induction k using Fin.succAboveCases i with
  | x =>
    simp only [face, Fin.insertNth_apply_same]
    exact SA.const_univ
  | p j =>
    simp only [face, Fin.insertNth_apply_succAbove]
    exact SA.self.app j

lemma sa_graph {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hΦ : SA univ Φ) : SA univ (graph Φ) := by
  refine SA.pi_iff.mpr fun k => ?_
  refine Fin.addCases (fun j => ?_) (fun m => ?_) k
  · simp only [graph, Fin.append_left]
    exact SA.self.app j
  · simp only [graph, Fin.append_right]
    exact hΦ.app m

lemma cube_eq_tile : Cube d = (tile : Set (BoxSpace d)) := by
  rw [tile, Cube, ← Set.pi_univ_Icc]
  rfl

lemma box_subset_cube : (box : Set (BoxSpace d)) ⊆ Cube d := by
  rw [cube_eq_tile]
  exact box_tile

/-- **Rectilinearisation gives a tame structure** (real parameters). -/
theorem tame_of_sacU {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (h : SACU d N Φ) : Tame Φ := by
  refine ⟨h.2, ?_⟩
  obtain ⟨ι, hfin, τ, hcov, hP⟩ := RectU.complete d (fun m : Fin N => fun x => Φ x m)
    (fun m => h.1.app m)
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := ((isCompact_cube d).image_of_continuousOn h.2).isBounded.exists_norm_le
  have hbd : ∀ k m, ∀ x ∈ (box : Set (BoxSpace d)), |(fun x => Φ x m) (τ k x)| ≤ C := by
    intro k m x hx
    have hx' : τ k x ∈ Cube d := box_subset_cube (hcov.maps k hx)
    have := hC _ ⟨_, hx', rfl⟩
    exact (norm_le_pi_norm (Φ (τ k x)) m).trans this
  choose g hg heq using fun k m => ((hP k).2 m).gate (hbd k m)
  exact ⟨{
    ι := ι
    τ := τ
    ψ := fun k x m => g k m x
    smooth := fun k => (hcov.chart k).smooth.of_le (by simp)
    inj := fun k => (hcov.chart k).inj
    maps := fun k => hcov.maps k
    det_ne := fun k y hy => (hcov.chart k).ne y hy
    disj := hcov.disjoint
    null := null_compl_images hcov
    ψsmooth := fun k => by
      rw [cube_eq_tile]
      exact contDiffOn_pi.mpr fun m => ((hg k m).smooth).of_le (by simp)
    eq := fun k x hx => funext fun m => heq k m hx }⟩

theorem goodClass_sacU : GoodClass SACU := by
  refine ⟨fun d N Φ h => tame_of_sacU h, fun n N Φ i ε hε h => ⟨h.1.comp (sa_face i hε), ?_⟩,
    fun d N Φ h => ⟨sa_graph h.1, ?_⟩⟩
  · have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
    exact h.2.comp (contDiff_face i ε).continuous.continuousOn fun y hy => face_mem_cube hε' hy
  · refine continuousOn_pi.mpr fun k => ?_
    refine Fin.addCases (fun j => ?_) (fun m => ?_) k
    · simp only [graph, Fin.append_left]
      exact (continuous_apply j).continuousOn
    · simp only [graph, Fin.append_right]
      exact (continuous_apply m).comp_continuousOn h.2

/-- **Stokes' theorem for continuous `SA univ` maps of the cube** (semialgebraic with real
parameters; all basis forms). -/
theorem stokesSAU {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hsa : SA Set.univ Φ)
    (hc : ContinuousOn Φ (Cube (n + 1))) {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a)
    (c : Fin n → Fin N) :
    ∫ u in Cube (n + 1), Tint Φ a c u = bdry (Fint Φ a c) := by
  have := stokes_core goodClass_sacU n N Φ ⟨hsa, hc⟩ a ha c
  rwa [Bdef, sub_eq_zero] at this

end Problem26.S4U
