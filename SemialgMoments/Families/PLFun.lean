module

public import SemialgMoments.Families.StairsSpace

/-!
# Piecewise linear functions on finite complexes

Triangulation, stage T5g.

* `continuousOn_image_of_comp`: a function whose composite with a continuous map from a compact
  set is continuous is continuous on the image.
* `sum_coords_eq`: two barycentric representations of a point on faces of a complex give the
  same interpolated value.
* `plf K g`: the piecewise linear function on `|K|` with vertex values `g`. It satisfies
  `plf_eq` (its value is the barycentric interpolation on any face containing the point) and
  **`continuousOn_plf`** (it is continuous on the space of a finite complex).
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K)
    {β : X → Y} (hβ : ContinuousOn β K) {g : Y → Z} (hg : ContinuousOn (g ∘ β) K) :
    ContinuousOn g (β '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  have hcl : IsClosed (K ∩ (g ∘ β) ⁻¹' t) := hg.preimage_isClosed_of_isClosed hK.isClosed ht
  have hc : IsCompact (K ∩ (g ∘ β) ⁻¹' t) := hK.of_isClosed_subset hcl inter_subset_left
  refine ⟨β '' (K ∩ (g ∘ β) ⁻¹' t), (hc.image_of_continuousOn
    (hβ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨_, hgx⟩, rfl⟩, h2⟩
    exact ⟨hgx, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {K : Geometry.SimplicialComplex ℝ E}

/-- Coordinates on a subface agree with coordinates on the face. -/
theorem sum_coords_sub {s t : Finset E} (hs : s ∈ K.faces) (hts : t ⊆ s) {μ ν : E → ℝ}
    {p : E} (hμ1 : ∑ v ∈ s, μ v = 1) (hμx : ∑ v ∈ s, μ v • v = p)
    (hν1 : ∑ v ∈ t, ν v = 1) (hνx : ∑ v ∈ t, ν v • v = p) (g : E → ℝ) :
    ∑ v ∈ s, μ v * g v = ∑ v ∈ t, ν v * g v := by
  set ν' : E → ℝ := fun v => if v ∈ t then ν v else 0
  have h1 : ∑ v ∈ s, ν' v = 1 := by
    simp only [ν']; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts]; exact hν1
  have h2 : ∑ v ∈ s, ν' v • v = p := by
    simp only [ν', ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts]
    exact hνx
  have heq := (K.indep hs).eq_of_sum_eq_sum_subtype (w₁ := μ) (w₂ := ν') (hμ1.trans h1.symm)
    (hμx.trans h2.symm)
  rw [Finset.sum_congr rfl fun v hv => by rw [heq v hv]]
  simp only [ν', ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts]

/-- **Two representations give the same interpolated value.** -/
theorem sum_coords_eq {s s' : Finset E} (hs : s ∈ K.faces) (hs' : s' ∈ K.faces) {μ μ' : E → ℝ}
    {p : E} (hμ0 : ∀ v ∈ s, 0 ≤ μ v) (hμ1 : ∑ v ∈ s, μ v = 1) (hμx : ∑ v ∈ s, μ v • v = p)
    (hμ0' : ∀ v ∈ s', 0 ≤ μ' v) (hμ1' : ∑ v ∈ s', μ' v = 1) (hμx' : ∑ v ∈ s', μ' v • v = p)
    (g : E → ℝ) : ∑ v ∈ s, μ v * g v = ∑ v ∈ s', μ' v * g v := by
  have hp : p ∈ convexHull ℝ (↑(s ∩ s') : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs hs'
      ⟨Finset.mem_convexHull'.2 ⟨μ, hμ0, hμ1, hμx⟩, Finset.mem_convexHull'.2 ⟨μ', hμ0', hμ1', hμx'⟩⟩
  obtain ⟨ν, -, hν1, hνx⟩ := Finset.mem_convexHull'.1 hp
  rw [sum_coords_sub hs Finset.inter_subset_left hμ1 hμx hν1 hνx,
    sum_coords_sub hs' Finset.inter_subset_right hμ1' hμx' hν1 hνx]

/-- A barycentric representation of `p` on a face. -/
def HasRep (K : Geometry.SimplicialComplex ℝ E) (p : E) : Prop :=
  ∃ s ∈ K.faces, ∃ μ : E → ℝ, (∀ v ∈ s, 0 ≤ μ v) ∧ ∑ v ∈ s, μ v = 1 ∧ ∑ v ∈ s, μ v • v = p

open Classical in
/-- **The piecewise linear function with vertex values `g`.** -/
def plf (K : Geometry.SimplicialComplex ℝ E) (g : E → ℝ) (p : E) : ℝ :=
  if h : HasRep K p then ∑ v ∈ h.choose, h.choose_spec.2.choose v * g v else 0

theorem plf_eq {s : Finset E} (hs : s ∈ K.faces) {μ : E → ℝ} {p : E} (hμ0 : ∀ v ∈ s, 0 ≤ μ v)
    (hμ1 : ∑ v ∈ s, μ v = 1) (hμx : ∑ v ∈ s, μ v • v = p) (g : E → ℝ) :
    plf K g p = ∑ v ∈ s, μ v * g v := by
  have h : HasRep K p := ⟨s, hs, μ, hμ0, hμ1, hμx⟩
  rw [plf, dif_pos h]
  obtain ⟨hs', hμ'⟩ := h.choose_spec
  obtain ⟨h0, h1, hx⟩ := hμ'.choose_spec
  exact sum_coords_eq hs' hs h0 h1 hx hμ0 hμ1 hμx g

theorem hasRep_iff {p : E} : HasRep K p ↔ p ∈ K.space := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, μ, h0, h1, hx⟩
    exact ⟨s, hs, Finset.mem_convexHull'.2 ⟨μ, h0, h1, hx⟩⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨μ, h0, h1, hx⟩ := Finset.mem_convexHull'.1 hx
    exact ⟨s, hs, μ, h0, h1, hx⟩

/-- The standard parametrisation of a closed simplex. -/
def simplexMap (s : Finset E) (μ : s → ℝ) : E := ∑ i : s, μ i • (i : E)

theorem simplexMap_image (s : Finset E) :
    simplexMap s '' stdSimplex ℝ s = convexHull ℝ (↑s : Set E) := by
  ext p
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨μ, ⟨h0, h1⟩, rfl⟩
    refine ⟨fun v => if h : v ∈ s then μ ⟨v, h⟩ else 0, fun v hv => by simp [hv, h0], ?_, ?_⟩
    · rw [← Finset.sum_coe_sort s]; simpa using h1
    · rw [← Finset.sum_coe_sort s]; simp [simplexMap]
  · rintro ⟨w, h0, h1, rfl⟩
    refine ⟨fun i => w i, ⟨fun i => h0 i i.2, ?_⟩, ?_⟩
    · rw [Finset.sum_coe_sort s (f := w)]; exact h1
    · simp only [simplexMap]; exact Finset.sum_coe_sort s (f := fun v => w v • v)

theorem continuous_simplexMap (s : Finset E) : Continuous (simplexMap s) := by
  unfold simplexMap; fun_prop

/-- `plf` is continuous on each closed simplex. -/
theorem continuousOn_plf_face {s : Finset E} (hs : s ∈ K.faces) (g : E → ℝ) :
    ContinuousOn (plf K g) (convexHull ℝ (↑s : Set E)) := by
  rw [← simplexMap_image s]
  refine continuousOn_image_of_comp (isCompact_stdSimplex ℝ s)
    (continuous_simplexMap s).continuousOn ?_
  have : EqOn (plf K g ∘ simplexMap s) (fun μ => ∑ i : s, μ i * g i) (stdSimplex ℝ s) := by
    intro μ ⟨h0, h1⟩
    simp only [Function.comp]
    rw [plf_eq hs (μ := fun v => if h : v ∈ s then μ ⟨v, h⟩ else 0) (p := simplexMap s μ)
      (fun v hv => by simp [hv, h0]) (by rw [← Finset.sum_coe_sort s]; simpa using h1)
      (by rw [← Finset.sum_coe_sort s]; simp [simplexMap]) g]
    rw [← Finset.sum_coe_sort s]; simp
  refine ContinuousOn.congr ?_ this
  exact (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const).continuousOn

/-- **`plf` is continuous on the space of a finite complex.** -/
theorem continuousOn_plf (hK : K.faces.Finite) (g : E → ℝ) : ContinuousOn (plf K g) K.space := by
  haveI : Finite K.faces := hK.to_subtype
  have hsp : K.space = ⋃ s : K.faces, convexHull ℝ (↑(s : Finset E) : Set E) := by
    ext p
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s, s.2, hp⟩⟩
  rw [hsp]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => (Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.1.finite_toSet).isClosed)
    fun s => continuousOn_plf_face s.2 g

end SemialgMoments.Families.OMin
