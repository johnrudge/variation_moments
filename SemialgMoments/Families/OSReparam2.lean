module

public import SemialgMoments.Families.FibPerC

/-!
# Reparametrisation between two open sets

`integral_resDens_os₂`: the version of `integral_resDens_os` for a semialgebraic homeomorphism
`χ : V → W` between two open sets: `∫_W resDens φ = ∫_V resDens (φ ∘ χ)` (and integrability
transfers), if `det Dχ ≥ 0` wherever `χ` is differentiable.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {q : ℕ} {V W : Set (Fin q → ℝ)} {χ ψ : (Fin q → ℝ) → (Fin q → ℝ)}

/-- The preimage, inside `V`, of a semialgebraic null set under `χ : V → W` is null. -/
theorem null_preimage₂ {Z : Set (Fin q → ℝ)} (hW : IsOpen W) (hχs : SA Uℝ χ)
    (hψc : ContinuousOn ψ W) (hψW : MapsTo ψ W V) (hχψ : ∀ y ∈ W, χ (ψ y) = y)
    (hψχ : ∀ x ∈ V, ψ (χ x) = x) (hχV : MapsTo χ V W)
    (hVs : SA Uℝ fun x => x ∈ V) (hZ : SA Uℝ fun x => x ∈ Z) (hZ0 : volume Z = 0) :
    volume (V ∩ χ ⁻¹' Z) = 0 := by
  refine volume_of_interior_empty (by simp only [mem_inter_iff, mem_preimage]; sadef) ?_
  refine eq_empty_of_forall_notMem fun x hx => ?_
  set O := W ∩ ψ ⁻¹' interior (V ∩ χ ⁻¹' Z)
  have hOo : IsOpen O := hψc.isOpen_inter_preimage hW isOpen_interior
  have hxV : x ∈ V := (interior_subset hx).1
  have hOZ : O ⊆ Z := fun y ⟨hyW, hy⟩ => by
    have := (interior_subset hy).2
    rwa [mem_preimage, hχψ y hyW] at this
  have hxO : χ x ∈ O := ⟨hχV hxV, by rw [mem_preimage, hψχ x hxV]; exact hx⟩
  exact (eq_empty_iff_forall_notMem.1 (interior_eq_empty_of_null hZ0)) (χ x)
    (interior_maximal hOZ hOo hxO)

variable (𝔇 : CubeDatum)

/-- **Change of variables for the residue density.** -/
theorem integral_resDens_reparam₂ {V W s : Set (Fin 𝔇.q → ℝ)} {φ : Cub 𝔇.q 𝔇.N}
    {χ : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ)} {χ' : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ) →L[ℝ] (Fin 𝔇.q → ℝ)}
    (hs : MeasurableSet s) (hsU : s ⊆ V) (hn1 : volume (V \ s) = 0) (himg : χ '' s ⊆ W)
    (hn2 : volume (W \ χ '' s) = 0) (hχ : ∀ x ∈ s, HasFDerivAt χ (χ' x) x) (hinj : InjOn χ s)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (hpos : ∀ x ∈ s, ((|(χ' x).det| : ℝ) : ℂ) = ε * (χ' x).det)
    (hφ : ∀ x ∈ s, DifferentiableAt ℝ φ (χ x)) :
    (IntegrableOn (resDens 𝔇 φ) W ↔ IntegrableOn (resDens 𝔇 (φ ∘ χ)) V) ∧
      ∫ x in W, resDens 𝔇 φ x = ε * ∫ x in V, resDens 𝔇 (φ ∘ χ) x := by
  have h1 : s =ᵐ[volume] V := ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 hsU], hn1⟩
  have h2 : χ '' s =ᵐ[volume] W := ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 himg], hn2⟩
  have hf' : ∀ x ∈ s, HasFDerivWithinAt χ (χ' x) s x := fun x hx => (hχ x hx).hasFDerivWithinAt
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
  have heq : EqOn (fun x => |(χ' x).det| • resDens 𝔇 φ (χ x)) (fun x => ε * resDens 𝔇 (φ ∘ χ) x) s := by
    intro x hx
    simp only
    rw [resDens_comp 𝔇 (hχ x hx).differentiableAt (hφ x hx), (hχ x hx).fderiv,
      Complex.real_smul, hpos x hx]
    ring
  constructor
  · rw [← integrableOn_congr_set_ae h2, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hs hf' hinj, integrableOn_congr_fun heq hs, integrableOn_congr_set_ae h1]
    exact ⟨fun h => by simpa [hε0, IntegrableOn] using h.const_mul ε⁻¹, fun h => h.const_mul ε⟩
  · rw [← setIntegral_congr_set h2, integral_image_eq_integral_abs_det_fderiv_smul volume hs hf'
      hinj, setIntegral_congr_fun hs heq, integral_const_mul, setIntegral_congr_set h1]


/-- **Integration over a continuous semialgebraic chain after reparametrisation.** -/
theorem integral_resDens_os₂ {V W : Set (Fin 𝔇.q → ℝ)} {χ ψ : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ)}
    {φ : Cub 𝔇.q 𝔇.N} (hV : IsOpen V) (hVs : SA Uℝ fun x => x ∈ V) (hφ : SA Uℝ φ)
    (hW : IsOpen W) (hχs : SA Uℝ χ) (hχc : ContinuousOn χ V) (hψc : ContinuousOn ψ W) (hχV : MapsTo χ V W)
    (hψV : MapsTo ψ W V) (hχψ : ∀ y ∈ W, χ (ψ y) = y) (hψχ : ∀ x ∈ V, ψ (χ x) = x)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hor : ∀ x ∈ V, DifferentiableAt ℝ χ x → ((|(fderiv ℝ χ x).det| : ℝ) : ℂ) = ε * (fderiv ℝ χ x).det) :
    (IntegrableOn (resDens 𝔇 φ) W ↔ IntegrableOn (resDens 𝔇 (φ ∘ χ)) V) ∧
      ∫ x in W, resDens 𝔇 φ x = ε * ∫ x in V, resDens 𝔇 (φ ∘ χ) x := by
  obtain ⟨sZχ, hZχ⟩ := nondiff_vec hχs
  obtain ⟨sZφ, hZφ⟩ := nondiff_cub hφ
  set Zχ := {x | ¬ DifferentiableAt ℝ χ x}
  set Zφ := {x | ¬ DifferentiableAt ℝ φ x}
  have hinj : InjOn χ V := fun x hx y hy he => by rw [← hψχ x hx, he, hψχ y hy]
  set s := V \ (Zχ ∪ (V ∩ χ ⁻¹' Zφ))
  have hsV : s ⊆ V := Set.sdiff_subset
  have hP : volume (V ∩ χ ⁻¹' Zφ) = 0 :=
    null_preimage₂ hW hχs hψc hψV hχψ hψχ hχV hVs sZφ hZφ
  have hVs0 : volume (V \ s) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hZχ hP)
    intro x ⟨hxV, hxs⟩
    by_contra h
    exact hxs ⟨hxV, h⟩
  have hsNM : NullMeasurableSet s volume :=
    nullMeasurableSet_of_sa (by
      show SA Uℝ fun x => x ∈ V ∧ ¬ (x ∈ Zχ ∨ (x ∈ V ∧ χ x ∈ Zφ)); sadef)
  obtain ⟨t, hts, htm, hte⟩ := hsNM.exists_measurable_subset_ae_eq
  have hst0 : volume (s \ t) = 0 := (ae_eq_set.1 hte).2
  have hdiffs : ∀ x ∈ s, DifferentiableAt ℝ χ x := fun x hx => by
    by_contra h; exact hx.2 (Or.inl h)
  have hφs : ∀ x ∈ s, DifferentiableAt ℝ φ (χ x) := fun x hx => by
    by_contra h; exact hx.2 (Or.inr ⟨hx.1, h⟩)
  have hVt0 : volume (V \ t) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hVs0 hst0)
    intro x ⟨hxV, hxt⟩
    by_cases hxs : x ∈ s
    · exact Or.inr ⟨hxs, hxt⟩
    · exact Or.inl ⟨hxV, hxs⟩
  have himg : W \ χ '' t ⊆ χ '' (V \ s) ∪ χ '' (s \ t) := by
    intro y ⟨hyV, hyt⟩
    have hy : χ (ψ y) = y := hχψ y hyV
    by_cases h1 : ψ y ∈ s
    · refine Or.inr ⟨ψ y, ⟨h1, fun h2 => hyt ⟨ψ y, h2, hy⟩⟩, hy⟩
    · exact Or.inl ⟨ψ y, ⟨hψV hyV, h1⟩, hy⟩
  have hn2 : volume (W \ χ '' t) = 0 := by
    refine measure_mono_null himg (measure_union_null ?_ ?_)
    · have hsub : χ '' (V \ s) ⊆ χ '' (Zχ ∩ V) ∪ Zφ := by
        rintro _ ⟨x, ⟨hxV, hxs⟩, rfl⟩
        by_cases h : x ∈ Zχ
        · exact Or.inl ⟨x, ⟨h, hxV⟩, rfl⟩
        · refine Or.inr ?_
          by_contra h'
          exact hxs ⟨hxV, fun h'' => h''.elim h fun h3 => h' h3.2⟩
      refine measure_mono_null hsub (measure_union_null ?_ hZφ)
      exact null_image hV hχs hχc hinj inter_subset_right
        (by show SA Uℝ fun x => x ∈ Zχ ∧ x ∈ V; sadef) (measure_mono_null inter_subset_left hZχ)
    · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun x hx => (hdiffs x hx.1).differentiableWithinAt) hst0
  exact integral_resDens_reparam₂ 𝔇 htm (hts.trans hsV) hVt0
    (fun _ ⟨x, hx, he⟩ => he ▸ hχV (hsV (hts hx))) hn2
    (fun x hx => (hdiffs x (hts hx)).hasFDerivAt) (hinj.mono (hts.trans hsV)) hε
    (fun x hx => hor x (hsV (hts hx)) (hdiffs x (hts hx))) (fun x hx => hφs x (hts hx))

end SemialgMoments.ArithVar.VarN
