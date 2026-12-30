module

public import OAIVendor.RectU.Stokes

/-!
# Stokes' theorem for smooth images of continuous semialgebraic maps

`SAS d N Φ`: `Φ = p ∘ h` with `h : ℝ^d → ℝ^M` continuous on the cube and semialgebraic (real
parameters allowed) and `p` smooth. This class is tame (compose the charts of `h` with `p`),
closed under faces and graphs, so the graph trick (`Problem26.S4.stokes_core`) gives Stokes'
theorem **`stokesSAS`**.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Problem26.S4U

open OAI.NumberTheory.Transcendence.Geo Problem26.S4

variable {d n N : ℕ}

/-- Smooth images of continuous semialgebraic maps of the cube. -/
def SAS (d N : ℕ) (Φ : (Fin d → ℝ) → (Fin N → ℝ)) : Prop :=
  ∃ (M : ℕ) (h : (Fin d → ℝ) → (Fin M → ℝ)) (p : (Fin M → ℝ) → (Fin N → ℝ)),
    SA univ h ∧ ContinuousOn h (Cube d) ∧ ContDiff ℝ ∞ p ∧ Φ = p ∘ h

theorem sas_of_sa {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hsa : SA univ Φ)
    (hc : ContinuousOn Φ (Cube d)) : SAS d N Φ :=
  ⟨N, Φ, id, hsa, hc, contDiff_id, rfl⟩

theorem SAS.continuousOn {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (h : SAS d N Φ) :
    ContinuousOn Φ (Cube d) := by
  obtain ⟨M, h, p, -, hc, hp, rfl⟩ := h
  exact hp.continuous.comp_continuousOn hc

theorem SAS.comp_left {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (h : SAS d N Φ) {N' : ℕ}
    {f : (Fin N → ℝ) → (Fin N' → ℝ)} (hf : ContDiff ℝ ∞ f) : SAS d N' (f ∘ Φ) := by
  obtain ⟨M, h, p, hsa, hc, hp, rfl⟩ := h
  exact ⟨M, h, f ∘ p, hsa, hc, hf.comp hp, rfl⟩

theorem tame_of_sas {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hΦ : SAS d N Φ) : Tame Φ := by
  obtain ⟨M, h, p, hsa, hc, hp, rfl⟩ := hΦ
  obtain ⟨hcont, ⟨D⟩⟩ := tame_of_sacU (Φ := h) ⟨hsa, hc⟩
  exact ⟨hp.continuous.comp_continuousOn hc, ⟨{
    ι := D.ι
    τ := D.τ
    ψ := fun k => p ∘ D.ψ k
    smooth := D.smooth
    inj := D.inj
    maps := D.maps
    det_ne := D.det_ne
    disj := D.disj
    null := D.null
    ψsmooth := fun k => (hp.of_le (by simp)).comp_contDiffOn (D.ψsmooth k)
    eq := fun k x hx => by
      show p (h (D.τ k x)) = p (D.ψ k x)
      rw [← D.eq k hx]; rfl }⟩⟩

theorem sas_face {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hΦ : SAS (n + 1) N Φ)
    (i : Fin (n + 1)) {ε : ℝ} (hε : ε ∈ ({0, 1} : Set ℝ)) : SAS n N (Φ ∘ face i ε) := by
  obtain ⟨M, h, p, hsa, hc, hp, rfl⟩ := hΦ
  have hε' : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> simp
  exact ⟨M, h ∘ face i ε, p, hsa.comp (sa_face i hε),
    hc.comp (contDiff_face i ε).continuous.continuousOn fun y hy => face_mem_cube hε' hy, hp, rfl⟩

theorem sas_graph {Φ : (Fin d → ℝ) → (Fin N → ℝ)} (hΦ : SAS d N Φ) : SAS d (d + N) (graph Φ) := by
  obtain ⟨M, h, p, hsa, hc, hp, rfl⟩ := hΦ
  refine ⟨d + M, graph h, fun w => Fin.append (fun j => w (Fin.castAdd M j))
    (p (fun m => w (Fin.natAdd d m))), sa_graph hsa, ?_, ?_, ?_⟩
  · refine continuousOn_pi.mpr fun k => ?_
    refine Fin.addCases (fun j => ?_) (fun m => ?_) k
    · simp only [graph, Fin.append_left]
      exact (continuous_apply j).continuousOn
    · simp only [graph, Fin.append_right]
      exact (continuous_apply m).comp_continuousOn hc
  · refine contDiff_pi.2 fun k => ?_
    refine Fin.addCases (fun j => ?_) (fun m => ?_) k
    · simp only [Fin.append_left]
      exact contDiff_apply ℝ ℝ _
    · simp only [Fin.append_right]
      exact (contDiff_apply ℝ ℝ m).comp (hp.comp (contDiff_pi.2 fun m' => contDiff_apply ℝ ℝ _))
  · funext u
    simp only [Function.comp_apply, graph]
    congr 1
    · funext j; rw [Fin.append_left]
    · congr 1; funext m; rw [Fin.append_right]

theorem goodClass_sas : GoodClass SAS :=
  ⟨fun _ _ _ h => tame_of_sas h, fun _ _ _ i _ hε h => sas_face h i hε,
    fun _ _ _ h => sas_graph h⟩

/-- **Stokes' theorem for smooth images of continuous semialgebraic maps of the cube.** -/
theorem stokesSAS {Φ : (Fin (n + 1) → ℝ) → (Fin N → ℝ)} (hΦ : SAS (n + 1) N Φ)
    {a : (Fin N → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (c : Fin n → Fin N) :
    ∫ u in Cube (n + 1), Tint Φ a c u = bdry (Fint Φ a c) := by
  have := stokes_core goodClass_sas n N Φ hΦ a ha c
  rwa [Bdef, sub_eq_zero] at this

end Problem26.S4U
