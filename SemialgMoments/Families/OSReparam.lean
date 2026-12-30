module

public import SemialgMoments.Families.ChangeVar

/-!
# Integrals over continuous semialgebraic chains after an Ohmoto–Shiota reparametrisation

Appendix "Integration over transported chains", subsection "Continuous semialgebraic maps", with
the null-set bookkeeping done. Let `U ⊆ ℝ^q` be open, `φ : ℝ^q → ℂ^N` semialgebraic, and
`χ` a semialgebraic homeomorphism of `U` (inverse `ψ`, both continuous on `U`) with
`det Dχ ≥ 0` wherever `χ` is differentiable. Then:

**`integral_resDens_os`**: `resDens φ` is integrable on `U` iff `resDens (φ ∘ χ)` is, and the
integrals agree. In the paper `χ` comes from Ohmoto–Shiota and `φ ∘ χ` is `C¹` up to the boundary,
so the right-hand side is an ordinary integral of a continuous function.

Supporting facts: sets that are semialgebraic and null have empty interior; their images and
preimages under such a `χ` are null; semialgebraic maps are differentiable off a semialgebraic
null set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {q : ℕ}

theorem interior_eq_empty_of_null {S : Set (Fin q → ℝ)} (h : volume S = 0) : interior S = ∅ := by
  by_contra hne
  have := isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.2 hne)
  exact this.ne' (measure_mono_null interior_subset h)

/-- Non-differentiability set of a map `ℝ^q → ℝ^M`. -/
theorem nondiff_vec {M : ℕ} {f : (Fin q → ℝ) → (Fin M → ℝ)} (hf : SA Uℝ f) :
    SA Uℝ (fun x => x ∈ {x | ¬ DifferentiableAt ℝ f x}) ∧
      volume {x | ¬ DifferentiableAt ℝ f x} = 0 := by
  have e : {x | ¬ DifferentiableAt ℝ f x} = ⋃ i, {x | ¬ DifferentiableAt ℝ (fun y => f y i) x} := by
    ext x; simp [differentiableAt_pi]
  have hi : ∀ i, SA Uℝ fun y => f y i := fun i => by sadef
  have hs : ∀ i, SA Uℝ fun x => x ∈ {x | ¬ DifferentiableAt ℝ (fun y => f y i) x} :=
    fun i => sa_nondiff (hi i)
  rw [e]
  refine ⟨?_, measure_iUnion_null fun i => volume_of_interior_empty (hs i)
    (interior_nondiff q (hi i))⟩
  simp only [mem_iUnion]
  exact SA.exists_finite fun i => hs i

/-- Non-differentiability set of a map `ℝ^q → ℂ^N`. -/
theorem nondiff_cub {N : ℕ} {f : Cub q N} (hf : SA Uℝ f) :
    SA Uℝ (fun x => x ∈ {x | ¬ DifferentiableAt ℝ f x}) ∧
      volume {x | ¬ DifferentiableAt ℝ f x} = 0 := by
  have e : {x | ¬ DifferentiableAt ℝ f x} =
      (⋃ l, {x | ¬ DifferentiableAt ℝ (fun y => (f y l).re) x}) ∪
        ⋃ l, {x | ¬ DifferentiableAt ℝ (fun y => (f y l).im) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_iUnion, differentiableAt_pi]
    rw [show (∀ l, DifferentiableAt ℝ (fun y => f y l) x) ↔ ∀ l,
        DifferentiableAt ℝ (fun y => (f y l).re) x ∧ DifferentiableAt ℝ (fun y => (f y l).im) x
      from forall_congr' fun l => differentiableAt_iff_re_im]
    constructor
    · intro h; by_contra h'; push Not at h'
      exact h fun l => ⟨h'.1 l, h'.2 l⟩
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩) h
      · exact hl (h l).1
      · exact hl (h l).2
  have h1 : ∀ l, SA Uℝ fun y => (f y l).re := fun l => by sadef
  have h2 : ∀ l, SA Uℝ fun y => (f y l).im := fun l => by sadef
  have s1 := fun l => sa_nondiff (h1 l)
  have s2 := fun l => sa_nondiff (h2 l)
  rw [e]
  refine ⟨?_, measure_union_null
    (measure_iUnion_null fun l => volume_of_interior_empty (s1 l) (interior_nondiff q (h1 l)))
    (measure_iUnion_null fun l => volume_of_interior_empty (s2 l) (interior_nondiff q (h2 l)))⟩
  simp only [mem_union, mem_iUnion]
  exact SA.or (SA.exists_finite fun l => s1 l) (SA.exists_finite fun l => s2 l)

variable {V : Set (Fin q → ℝ)} {χ ψ : (Fin q → ℝ) → (Fin q → ℝ)}

/-- The image of a semialgebraic null set under an injective continuous semialgebraic map of an
open set is null. -/
theorem null_image {Z : Set (Fin q → ℝ)} (hV : IsOpen V) (hχs : SA Uℝ χ) (hχc : ContinuousOn χ V)
    (hinj : InjOn χ V) (hZV : Z ⊆ V) (hZ : SA Uℝ fun x => x ∈ Z) (hZ0 : volume Z = 0) :
    volume (χ '' Z) = 0 := by
  refine volume_of_interior_empty (by simp only [mem_image]; sadef) ?_
  refine eq_empty_of_forall_notMem fun y hy => ?_
  set W := V ∩ χ ⁻¹' interior (χ '' Z)
  have hWo : IsOpen W := hχc.isOpen_inter_preimage hV isOpen_interior
  obtain ⟨z, hz, rfl⟩ := interior_subset hy
  have hWZ : W ⊆ Z := fun w ⟨hwV, hw⟩ => by
    obtain ⟨z', hz', he⟩ := interior_subset hw
    rw [← hinj (hZV hz') hwV he]; exact hz'
  have hWne : W.Nonempty := ⟨z, hZV hz, hy⟩
  have := interior_eq_empty_of_null hZ0
  exact (eq_empty_iff_forall_notMem.1 this) hWne.some
    (interior_maximal hWZ hWo hWne.some_mem)

/-- The preimage, inside `V`, of a semialgebraic null set is null. -/
theorem null_preimage {W : Set (Fin q → ℝ)} (hV : IsOpen V) (hχs : SA Uℝ χ)
    (hψc : ContinuousOn ψ V) (hψV : MapsTo ψ V V) (hχψ : ∀ y ∈ V, χ (ψ y) = y)
    (hψχ : ∀ x ∈ V, ψ (χ x) = x) (hχV : MapsTo χ V V)
    (hVs : SA Uℝ fun x => x ∈ V) (hW : SA Uℝ fun x => x ∈ W) (hW0 : volume W = 0) :
    volume (V ∩ χ ⁻¹' W) = 0 := by
  refine volume_of_interior_empty (by simp only [mem_inter_iff, mem_preimage]; sadef) ?_
  refine eq_empty_of_forall_notMem fun x hx => ?_
  set O := V ∩ ψ ⁻¹' interior (V ∩ χ ⁻¹' W)
  have hOo : IsOpen O := hψc.isOpen_inter_preimage hV isOpen_interior
  have hxV : x ∈ V := (interior_subset hx).1
  have hOW : O ⊆ W := fun y ⟨hyV, hy⟩ => by
    have := (interior_subset hy).2
    rwa [mem_preimage, hχψ y hyV] at this
  have hxO : χ x ∈ O := ⟨hχV hxV, by rw [mem_preimage, hψχ x hxV]; exact hx⟩
  exact (eq_empty_iff_forall_notMem.1 (interior_eq_empty_of_null hW0)) (χ x)
    (interior_maximal hOW hOo hxO)

variable (𝔇 : CubeDatum)

/-- **Integration over a continuous semialgebraic chain after reparametrisation.** -/
theorem integral_resDens_os {V : Set (Fin 𝔇.q → ℝ)} {χ ψ : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ)}
    {φ : Cub 𝔇.q 𝔇.N} (hV : IsOpen V) (hVs : SA Uℝ fun x => x ∈ V) (hφ : SA Uℝ φ)
    (hχs : SA Uℝ χ) (hχc : ContinuousOn χ V) (hψc : ContinuousOn ψ V) (hχV : MapsTo χ V V)
    (hψV : MapsTo ψ V V) (hχψ : ∀ y ∈ V, χ (ψ y) = y) (hψχ : ∀ x ∈ V, ψ (χ x) = x)
    (hor : ∀ x ∈ V, DifferentiableAt ℝ χ x → 0 ≤ (fderiv ℝ χ x).det) :
    (IntegrableOn (resDens 𝔇 φ) V ↔ IntegrableOn (resDens 𝔇 (φ ∘ χ)) V) ∧
      ∫ x in V, resDens 𝔇 φ x = ∫ x in V, resDens 𝔇 (φ ∘ χ) x := by
  obtain ⟨sZχ, hZχ⟩ := nondiff_vec hχs
  obtain ⟨sZφ, hZφ⟩ := nondiff_cub hφ
  set Zχ := {x | ¬ DifferentiableAt ℝ χ x}
  set Zφ := {x | ¬ DifferentiableAt ℝ φ x}
  have hinj : InjOn χ V := fun x hx y hy he => by rw [← hψχ x hx, he, hψχ y hy]
  set s := V \ (Zχ ∪ (V ∩ χ ⁻¹' Zφ))
  have hsV : s ⊆ V := Set.sdiff_subset
  have hP : volume (V ∩ χ ⁻¹' Zφ) = 0 :=
    null_preimage hV hχs hψc hψV hχψ hψχ hχV hVs sZφ hZφ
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
  have himg : V \ χ '' t ⊆ χ '' (V \ s) ∪ χ '' (s \ t) := by
    intro y ⟨hyV, hyt⟩
    have hy : χ (ψ y) = y := hχψ y hyV
    by_cases h1 : ψ y ∈ s
    · refine Or.inr ⟨ψ y, ⟨h1, fun h2 => hyt ⟨ψ y, h2, hy⟩⟩, hy⟩
    · exact Or.inl ⟨ψ y, ⟨hψV hyV, h1⟩, hy⟩
  have hn2 : volume (V \ χ '' t) = 0 := by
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
  exact integral_resDens_reparam 𝔇 htm (hts.trans hsV) hVt0
    (fun _ ⟨x, hx, he⟩ => he ▸ hχV (hsV (hts hx))) hn2
    (fun x hx => (hdiffs x (hts hx)).hasFDerivAt) (hinj.mono (hts.trans hsV))
    (fun x hx => hor x (hsV (hts hx)) (hdiffs x (hts hx))) (fun x hx => hφs x (hts hx))

end SemialgMoments.ArithVar.VarN
