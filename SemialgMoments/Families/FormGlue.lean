module

public import SemialgMoments.Families.FormClosed
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth closed forms on a subset of `ℂ^N`, glued from local extensions

A smooth `q`-form on a submanifold `X ⊆ ℂ^N` is, near every point, the restriction of a smooth
ambient form; it is closed when these local extensions have `dρ' = 0` on tangent frames at the
points of `X` (`d` commutes with restriction). Lemma `glue`: the local extensions can be glued by a
smooth partition of unity into one ambient form `ρ̃`, smooth on an open neighbourhood of `X`,
closed along `X` and equal to `ρ` on tangent frames at the points of `X`.

Tangent vectors at `y` are the common kernel of the differentials of the `P i` (`TanP`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped ContDiff Manifold

namespace SemialgMoments.ArithVar.VarN

namespace FormStokes

variable {N q : ℕ} {ι : Type*} [Fintype ι]

/-- `ρ` is, near every point of `X`, the restriction to tangent frames of a smooth ambient form
which is closed along `X`. -/
def LocClosedForm (P : ι → MvPolynomial (Fin N) ℂ) (X : Set (Fin N → ℂ)) (ρ : Form q N) : Prop :=
  ∀ y ∈ X, ∃ U : Set (Fin N → ℂ), IsOpen U ∧ y ∈ U ∧ ∃ ρ' : Form q N,
    ContDiffOn ℝ ∞ ρ' U ∧
    (∀ y' ∈ X ∩ U, ∀ w : Fin q → Fin N → ℂ, (∀ j, TanP P y' (w j)) → ρ' y' w = ρ y' w) ∧
    ClosedOnP P ρ' (X ∩ U)

section Glue

variable {P : ι → MvPolynomial (Fin N) ℂ} {X : Set (Fin N → ℂ)}

/-- **Gluing.** -/
theorem glue {ρ : Form q N} (h : LocClosedForm P X ρ) :
    ∃ W : Set (Fin N → ℂ), IsOpen W ∧ X ⊆ W ∧ ∃ ρ₁ : Form q N, ContDiffOn ℝ ∞ ρ₁ W ∧
      (∀ y ∈ X, ∀ w : Fin q → Fin N → ℂ, (∀ j, TanP P y (w j)) → ρ₁ y w = ρ y w) ∧
      ClosedOnP P ρ₁ X := by
  classical
  choose U hUo hyU ρ' hρ's hρ'eq hρ'cl using h
  set Ui : X → Set (Fin N → ℂ) := fun i => U i.1 i.2 with hUi
  set W : TopologicalSpace.Opens (Fin N → ℂ) :=
    ⟨⋃ i, Ui i, isOpen_iUnion fun i => hUo i.1 i.2⟩ with hW
  have hXW : X ⊆ W := fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyU y hy⟩
  haveI : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Fin N → ℂ)) (M := W) (s := univ) isClosed_univ
    (fun i => (Subtype.val ⁻¹' Ui i : Set W))
    (fun i => (hUo i.1 i.2).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      exact mem_iUnion.2 ⟨i, hi⟩)
  set φ : X → (Fin N → ℂ) → ℝ := fun i x => if hx : x ∈ W then f i ⟨x, hx⟩ else 0 with hφ
  have hφW : ∀ i (x : W), φ i x = f i x := fun i x => by simp [hφ, x.2]
  -- smoothness of the `φ i` on `W`
  have hφs : ∀ i, ∀ x ∈ (W : Set (Fin N → ℂ)), ContDiffAt ℝ ∞ (φ i) x := by
    intro i x hx
    have h1 : ContMDiffAt (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ)) ∞ (φ i ∘ Subtype.val) (⟨x, hx⟩ : W) := by
      have : φ i ∘ Subtype.val = f i := funext fun x => hφW i x
      rw [this]; exact (f i).contMDiff.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 h1)
  -- local finiteness, read in `ℂ^N`
  have hloc : ∀ y ∈ (W : Set (Fin N → ℂ)), ∃ S₁ : Finset X, (∀ i ∈ S₁, y ∈ Ui i) ∧
      ∀ᶠ x in 𝓝 y, x ∈ (W : Set (Fin N → ℂ)) ∧ ∀ i ∉ S₁, φ i x = 0 := by
    intro y hy
    set x₀ : W := ⟨y, hy⟩
    obtain ⟨t, ht, hfin⟩ := f.locallyFinite x₀
    set T := hfin.toFinset
    refine ⟨T.filter fun i => y ∈ Ui i, fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
    have hz : ∀ i ∈ T, y ∉ Ui i → ∀ᶠ x' in 𝓝 x₀, f i x' = 0 := by
      intro i _ hyi
      have : x₀ ∉ tsupport (f i) := fun h => hyi (hf i h)
      exact notMem_tsupport_iff_eventuallyEq.1 this
    have hev : ∀ᶠ x' in 𝓝 x₀, x' ∈ t ∧ ∀ i ∈ T, y ∉ Ui i → f i x' = 0 :=
      (Filter.eventually_mem_set.2 ht).and ((Filter.eventually_all_finset T).2 fun i hi =>
        by
          by_cases hyi : y ∈ Ui i
          · exact Filter.Eventually.of_forall fun _ h => (h hyi).elim
          · exact (hz i hi hyi).mono fun _ h _ => h)
    have hev' : ∀ᶠ x' in 𝓝 x₀, ∀ i ∉ T.filter fun i => y ∈ Ui i, f i x' = 0 := by
      filter_upwards [hev] with x' ⟨hx't, hx'T⟩ i hi
      by_contra hne
      have hiT : i ∈ T := hfin.mem_toFinset.2 ⟨x', hne, hx't⟩
      exact hne (hx'T i hiT fun hyi => hi (Finset.mem_filter.2 ⟨hiT, hyi⟩))
    rw [W.isOpen.isOpenEmbedding_subtypeVal.nhds_eq_comap, Filter.eventually_comap] at hev'
    filter_upwards [hev', W.isOpen.mem_nhds hy] with x hx hxW
    refine ⟨hxW, fun i hi => ?_⟩
    rw [show φ i x = f i ⟨x, hxW⟩ from hφW i ⟨x, hxW⟩]
    exact hx ⟨x, hxW⟩ rfl i hi
  set ρ₁ : Form q N := fun x => ∑ᶠ i, φ i x • ρ' i.1 i.2 x with hρ₁
  have hrep : ∀ y ∈ (W : Set (Fin N → ℂ)), ∃ S₁ : Finset X, (∀ i ∈ S₁, y ∈ Ui i) ∧
      (ρ₁ =ᶠ[𝓝 y] fun x => ∑ i ∈ S₁, φ i x • ρ' i.1 i.2 x) ∧
      ((fun x => ∑ i ∈ S₁, φ i x) =ᶠ[𝓝 y] fun _ => (1 : ℝ)) := by
    intro y hy
    obtain ⟨S₁, hS₁, hev⟩ := hloc y hy
    refine ⟨S₁, hS₁, ?_, ?_⟩
    · filter_upwards [hev] with x ⟨_, hx⟩
      refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
      by_contra h
      exact hi (by show φ i x • ρ' i.1 i.2 x = 0; rw [hx i h]; ext; simp)
    · filter_upwards [hev] with x ⟨hxW, hx⟩
      have h1 := f.sum_eq_one (mem_univ (⟨x, hxW⟩ : W))
      rw [← h1]
      symm
      rw [finsum_eq_sum_of_support_subset _ (s := S₁) fun i hi => by
        by_contra h
        exact hi (by show f i ⟨x, hxW⟩ = 0; rw [← hφW i ⟨x, hxW⟩]; exact hx i h)]
      exact Finset.sum_congr rfl fun i _ => (hφW i ⟨x, hxW⟩).symm
  have hsmooth : ∀ y ∈ (W : Set (Fin N → ℂ)), ∀ S₁ : Finset X, (∀ i ∈ S₁, y ∈ Ui i) →
      ContDiffAt ℝ ∞ (fun x => ∑ i ∈ S₁, φ i x • ρ' i.1 i.2 x) y := fun y hy S₁ hS₁ =>
    ContDiffAt.sum fun i hi => (hφs i y hy).smul
      ((hρ's i.1 i.2).contDiffAt ((hUo i.1 i.2).mem_nhds (hS₁ i hi)))
  refine ⟨W, W.isOpen, hXW, ρ₁, fun y hy => ?_, fun y hy w hw => ?_, fun y hy v hv => ?_⟩
  · obtain ⟨S₁, hS₁, hR, -⟩ := hrep y hy
    exact ((hsmooth y hy S₁ hS₁).congr_of_eventuallyEq hR).contDiffWithinAt
  · obtain ⟨S₁, hS₁, hR, hOne⟩ := hrep y (hXW hy)
    rw [hR.self_of_nhds, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply]
    rw [Finset.sum_congr rfl fun i hi => by rw [hρ'eq i.1 i.2 y ⟨hy, hS₁ i hi⟩ w hw],
      ← Finset.sum_smul, show ∑ i ∈ S₁, φ i y = 1 from hOne.self_of_nhds, one_smul]
  · have hyW := hXW hy
    obtain ⟨S₁, hS₁, hR, hOne⟩ := hrep y hyW
    set F : Form q N := fun x => ∑ i ∈ S₁, φ i x • ρ' i.1 i.2 x with hF
    have hFd : DifferentiableAt ℝ F y := (hsmooth y hyW S₁ hS₁).differentiableAt (by simp)
    have hφd : ∀ i ∈ S₁, DifferentiableAt ℝ (φ i) y := fun i _ =>
      (hφs i y hyW).differentiableAt (by simp)
    have hρd : ∀ i ∈ S₁, DifferentiableAt ℝ (ρ' i.1 i.2) y := fun i hi =>
      ((hρ's i.1 i.2).contDiffAt ((hUo i.1 i.2).mem_nhds (hS₁ i hi))).differentiableAt (by simp)
    have hρu : ∀ i ∈ S₁, ∀ u : Fin q → Fin N → ℂ,
        DifferentiableAt ℝ (fun x => ρ' i.1 i.2 x u) y := fun i hi u =>
      (hρd i hi).continuousAlternatingMap_apply (g := fun j _ => u j)
        fun j => differentiableAt_const _
    -- `Σ dφ_i = 0`
    have hdφ : ∑ i ∈ S₁, fderiv ℝ (φ i) y = 0 := by
      have h1 : HasFDerivAt (fun x => ∑ i ∈ S₁, φ i x) (∑ i ∈ S₁, fderiv ℝ (φ i) y) y :=
        (HasFDerivAt.sum fun i hi => (hφd i hi).hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [Finset.sum_apply])
      have h2 : HasFDerivAt (fun x => ∑ i ∈ S₁, φ i x) (0 : (Fin N → ℂ) →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hOne
      exact h1.unique h2
    have key : ∀ k : Fin (q + 1), fderiv ℝ (fun x => F x (k.removeNth v)) y (v k) =
        ∑ i ∈ S₁, (φ i y • fderiv ℝ (fun x => ρ' i.1 i.2 x (k.removeNth v)) y (v k) +
          fderiv ℝ (φ i) y (v k) • ρ y (k.removeNth v)) := by
      intro k
      set u := k.removeNth v
      have hd : HasFDerivAt (fun x => F x u)
          (∑ i ∈ S₁, (φ i y • fderiv ℝ (fun x => ρ' i.1 i.2 x u) y +
            (fderiv ℝ (φ i) y).smulRight (ρ' i.1 i.2 y u))) y := by
        have := HasFDerivAt.sum (u := S₁) fun i hi =>
          (hφd i hi).hasFDerivAt.smul (hρu i hi u).hasFDerivAt
        convert this using 1
        funext x
        simp [hF, ContinuousAlternatingMap.sum_apply]
      rw [hd.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have htan : ∀ j, TanP P y (u j) := fun j => by
        simp only [u, Fin.removeNth]; exact hv _
      simp [hρ'eq i.1 i.2 y ⟨hy, hS₁ i hi⟩ u htan]
    rw [hR.extDeriv_eq, extDeriv_apply hFd v]
    simp only [key, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    have p1 : ∀ i ∈ S₁, ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.val •
        φ i y • fderiv ℝ (fun x => ρ' i.1 i.2 x (k.removeNth v)) y (v k) = 0 := by
      intro i hi
      have hc := hρ'cl i.1 i.2 y ⟨hy, hS₁ i hi⟩ v hv
      rw [extDeriv_apply (hρd i hi) v] at hc
      simp_rw [smul_comm ((-1 : ℤ) ^ _) (φ i y), ← Finset.smul_sum]
      rw [hc, smul_zero]
    have p2 : ∀ k : Fin (q + 1), ∑ i ∈ S₁, (-1 : ℤ) ^ k.val •
        fderiv ℝ (φ i) y (v k) • ρ y (k.removeNth v) = 0 := by
      intro k
      rw [← Finset.smul_sum, ← Finset.sum_smul, ← sum_apply, hdφ]
      simp
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_eq_zero p1, Finset.sum_eq_zero
      fun k _ => p2 k, add_zero]

end Glue

end FormStokes

end SemialgMoments.ArithVar.VarN
