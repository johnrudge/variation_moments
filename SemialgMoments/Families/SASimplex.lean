module

public import SemialgMoments.Families.SAPL

/-!
# Simplices, barycentric coordinates and the slide are semialgebraic

Stage S2 of the semialgebraic trivialisation, in `ℝᵐ = Fin m → ℝ`.

* `IsCoordF`: barycentric coordinates indexed by `Fin s.card`; `mem_convexHull_iff_F`.
* `sa_convexHull`, `sa_space`: closed simplices and the space of a finite complex.
* `slide_eq_F`, **`saOn_slide`**, **`saOn_gslide`**: the slide of `PLTriv` is semialgebraic.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m : ℕ}

/-- The `i`-th vertex of `s`. -/
def vx (s : Finset (Fin m → ℝ)) (i : Fin s.card) : Fin m → ℝ := (s.equivFin.symm i : Fin m → ℝ)

theorem vx_mem (s : Finset (Fin m → ℝ)) (i : Fin s.card) : vx s i ∈ s := (s.equivFin.symm i).2

theorem sum_vx {β : Type*} [AddCommMonoid β] (s : Finset (Fin m → ℝ)) (g : (Fin m → ℝ) → β) :
    ∑ y ∈ s, g y = ∑ i, g (vx s i) := by
  rw [← Finset.sum_coe_sort s g]
  exact (Equiv.sum_comp s.equivFin.symm (fun y : s => g y)).symm

theorem sum_filter_vx {β : Type*} [AddCommMonoid β] (s : Finset (Fin m → ℝ))
    (P : (Fin m → ℝ) → Prop) [DecidablePred P] (g : (Fin m → ℝ) → β) :
    ∑ y ∈ s.filter P, g y = ∑ i ∈ Finset.univ.filter (fun i => P (vx s i)), g (vx s i) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_vx s]

/-- Weights on `E` from weights on `Fin s.card`. -/
def wOf (s : Finset (Fin m → ℝ)) (μ : Fin s.card → ℝ) (y : Fin m → ℝ) : ℝ :=
  if h : y ∈ s then μ (s.equivFin ⟨y, h⟩) else 0

theorem wOf_vx (s : Finset (Fin m → ℝ)) (μ : Fin s.card → ℝ) (i : Fin s.card) :
    wOf s μ (vx s i) = μ i := by
  unfold wOf
  rw [dite_eq_left (vx_mem s i)]
  have : (⟨vx s i, vx_mem s i⟩ : s) = s.equivFin.symm i := Subtype.ext rfl
  rw [this, Equiv.apply_symm_apply]

/-- Barycentric coordinates indexed by `Fin s.card`. -/
def IsCoordF (s : Finset (Fin m → ℝ)) (p : Fin m → ℝ) (μ : Fin s.card → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • vx s i = p

theorem isCoord_of_F {s : Finset (Fin m → ℝ)} {p : Fin m → ℝ} {μ : Fin s.card → ℝ}
    (h : IsCoordF s p μ) : IsCoord s p (wOf s μ) := by
  refine ⟨fun v hv => by unfold wOf; rw [dite_eq_left hv]; exact h.1 _, ?_, ?_⟩
  · rw [sum_vx s]; simp only [wOf_vx]; exact h.2.1
  · rw [sum_vx s (fun y => wOf s μ y • y)]; simp only [wOf_vx]; exact h.2.2

theorem F_of_isCoord {s : Finset (Fin m → ℝ)} {p : Fin m → ℝ} {w : (Fin m → ℝ) → ℝ}
    (h : IsCoord s p w) : IsCoordF s p fun i => w (vx s i) :=
  ⟨fun i => h.1 _ (vx_mem s i), (sum_vx s w) ▸ h.2.1, (sum_vx s (fun y => w y • y)) ▸ h.2.2⟩

theorem mem_convexHull_iff_F {s : Finset (Fin m → ℝ)} {p : Fin m → ℝ} :
    p ∈ convexHull ℝ (↑s : Set (Fin m → ℝ)) ↔ ∃ μ, IsCoordF s p μ :=
  ⟨fun hp => ⟨_, F_of_isCoord (bc_spec hp)⟩,
    fun ⟨_, h⟩ => Finset.mem_convexHull'.2 ⟨_, isCoord_of_F h⟩⟩

theorem bc_of_F {s : Finset (Fin m → ℝ)} (hs : AffineIndependent ℝ ((↑) : s → Fin m → ℝ))
    {p : Fin m → ℝ} {μ : Fin s.card → ℝ} (h : IsCoordF s p μ) (i : Fin s.card) :
    bc s p (vx s i) = μ i := by
  rw [bc_unique hs (isCoord_of_F h) _ (vx_mem s i), wOf_vx]

theorem sa_convexHull (s : Finset (Fin m → ℝ)) :
    SA U fun p => p ∈ convexHull ℝ (↑s : Set (Fin m → ℝ)) := by
  have : (fun p => p ∈ convexHull ℝ (↑s : Set (Fin m → ℝ))) = fun p =>
      ∃ μ : Fin s.card → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • vx s i = p :=
    funext fun p => propext mem_convexHull_iff_F
  rw [this]; sadef

theorem space_eq_biUnion {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite) :
    K.space = ⋃ s ∈ hK.toFinset, convexHull ℝ (↑s : Set (Fin m → ℝ)) := by
  ext p
  rw [Geometry.SimplicialComplex.mem_space_iff]
  simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop]

theorem sa_space {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite) :
    SA U fun p => p ∈ K.space := by
  have : (fun p => p ∈ K.space) = fun p =>
      ∃ s ∈ hK.toFinset, p ∈ convexHull ℝ (↑s : Set (Fin m → ℝ)) := by
    funext p; rw [space_eq_biUnion hK]; simp
  rw [this]
  exact SA.exists_mem_finset fun s _ => sa_convexHull s

theorem sa_clm (r : (Fin m → ℝ) →L[ℝ] ℝ) : SA U ⇑r := by
  have : ⇑r = fun x => ∑ i, r (Pi.single i 1) * x i := by
    funext x; conv_lhs => rw [clm_eq_Lof r]
    rw [Lof_apply]
  rw [this]; sadef

/-! ## The slide in coordinates -/

section slide
variable (r : (Fin m → ℝ) →L[ℝ] ℝ) (a : ℝ) (s : Finset (Fin m → ℝ))

def hWF (μ : Fin s.card → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ¬ r (vx s i) ≤ a), μ i

def qLF (μ : Fin s.card → ℝ) : Fin m → ℝ :=
  (1 - hWF r a s μ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => r (vx s i) ≤ a), μ i • vx s i

def qHF (μ : Fin s.card → ℝ) : Fin m → ℝ :=
  (hWF r a s μ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => ¬ r (vx s i) ≤ a), μ i • vx s i

def lamF (t : ℝ) (μ : Fin s.card → ℝ) : ℝ :=
  (t - r (qLF r a s μ)) / (r (qHF r a s μ) - r (qLF r a s μ))

def slideF (t : ℝ) (μ : Fin s.card → ℝ) : Fin m → ℝ :=
  (1 - lamF r a s t μ) • qLF r a s μ + lamF r a s t μ • qHF r a s μ

variable {r a s}

theorem slide_eq_F (hs : AffineIndependent ℝ ((↑) : s → Fin m → ℝ)) {p : Fin m → ℝ}
    {μ : Fin s.card → ℝ} (h : IsCoordF s p μ) (t : ℝ) : slide r a s t p = slideF r a s t μ := by
  have h1 : hiW r a s p = hWF r a s μ := by
    rw [hiW, sum_filter_vx s _ (fun v => bc s p v), hWF]
    exact Finset.sum_congr rfl fun i _ => bc_of_F hs h i
  have h2 : loSum r a s p =
      ∑ i ∈ Finset.univ.filter (fun i => r (vx s i) ≤ a), μ i • vx s i := by
    rw [loSum, sum_filter_vx s _ (fun v => bc s p v • v)]
    exact Finset.sum_congr rfl fun i _ => by rw [bc_of_F hs h i]
  have h3 : hiSum r a s p =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ r (vx s i) ≤ a), μ i • vx s i := by
    rw [hiSum, sum_filter_vx s _ (fun v => bc s p v • v)]
    exact Finset.sum_congr rfl fun i _ => by rw [bc_of_F hs h i]
  have hL : qL r a s p = qLF r a s μ := by rw [qL, qLF, h1, h2]
  have hH : qH r a s p = qHF r a s μ := by rw [qH, qHF, h1, h3]
  rw [slide, lamT, slideF, lamF, hL, hH]

theorem saOn_slide (hs : AffineIndependent ℝ ((↑) : s → Fin m → ℝ)) :
    SAOn {z : ℝ × (Fin m → ℝ) | z.2 ∈ convexHull ℝ (↑s : Set (Fin m → ℝ))}
      (fun z => slide r a s z.1 z.2) := by
  have hr := sa_clm r
  have : (fun p : (ℝ × (Fin m → ℝ)) × (Fin m → ℝ) =>
      p.1 ∈ {z : ℝ × (Fin m → ℝ) | z.2 ∈ convexHull ℝ (↑s : Set (Fin m → ℝ))} ∧
        slide r a s p.1.1 p.1.2 = p.2) =
      fun p => ∃ μ : Fin s.card → ℝ, IsCoordF s p.1.2 μ ∧ slideF r a s p.1.1 μ = p.2 := by
    funext p
    apply propext
    constructor
    · rintro ⟨hp, he⟩
      obtain ⟨μ, hμ⟩ := mem_convexHull_iff_F.1 hp
      exact ⟨μ, hμ, (slide_eq_F hs hμ _).symm.trans he⟩
    · rintro ⟨μ, hμ, he⟩
      exact ⟨mem_convexHull_iff_F.2 ⟨μ, hμ⟩, (slide_eq_F hs hμ _).trans he⟩
  unfold SAOn; rw [this]
  simp only [IsCoordF, slideF, lamF, qLF, qHF, hWF]
  sadef

end slide

/-- **The global slide is semialgebraic** on `ℝ × |K|`. -/
theorem saOn_gslide {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite)
    (r : (Fin m → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    SAOn {z : ℝ × (Fin m → ℝ) | z.2 ∈ K.space} (fun z => gslide K r a z.1 z.2) := by
  have he : {z : ℝ × (Fin m → ℝ) | z.2 ∈ K.space} =
      ⋃ s ∈ hK.toFinset, {z : ℝ × (Fin m → ℝ) | z.2 ∈ convexHull ℝ (↑s : Set (Fin m → ℝ))} := by
    ext z; simp only [Set.mem_ofPred_eq, space_eq_biUnion hK, mem_iUnion]
  rw [he]
  refine SAOn.biUnion _ fun s hs => ?_
  have hs' := (Set.Finite.mem_toFinset _).1 hs
  exact (saOn_slide (K.indep hs')).congr fun z hz => (gslide_eq hs' hz z.1).symm

end SemialgMoments.Families.OMin
