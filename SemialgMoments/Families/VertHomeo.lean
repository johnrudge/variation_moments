module

public import SemialgMoments.Families.VertInj

/-!
# The vertical homeomorphism

Triangulation, stage T5s. Under `RootData`, the map `Ψ z = (z.1, V z.1 z.2)` is a homeomorphism
from the step-order staircase complex onto the actual region between the bottom and top branches.

* `mem_region_iff`: the fibre of the PL region over `x` is the interval between the bottom and
  top PL heights over the carrier.
* `V_bot`, `V_top`: `V` sends the bottom and top PL heights to the bottom and top branches.
* `continuousOn_invFunOn_image`: an injective continuous map on a compact set has a continuous
  inverse on its image.
* **`vert_homeo`**: `Ψ` is continuous and injective on the region and maps it onto the actual
  region. The inverse is continuous.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Filter

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem Yh_eq_Yb {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {μ : E → ℝ}
    (hμ0 : ∀ v ∈ s, 0 ≤ μ v) (hμ1 : ∑ v ∈ s, μ v = 1) (l : E → ℕ) :
    Yh h s μ l = Yb h s l (∑ v ∈ s, μ v • v) := by
  unfold Yh Yb
  exact Finset.sum_congr rfl fun v hv => by rw [bc_unique hs ⟨hμ0, hμ1, rfl⟩ v hv]

/-- **The fibres of the PL region.** -/
theorem mem_region_iff {z : E × ℝ} :
    z ∈ Gen.region L h m ↔ z.1 ∈ L.space ∧
      Yb h (carrier L z.1) (fun _ => 0) z.1 ≤ z.2 ∧ z.2 ≤ Yb h (carrier L z.1) m z.1 := by
  constructor
  · rintro ⟨s, hs, μ, hμ0, hμ1, hx, hy0, hy1⟩
    have hindep := L.indep hs
    have hxs : z.1 ∈ convexHull ℝ (↑s : Set E) := Finset.mem_convexHull'.2 ⟨μ, hμ0, hμ1, hx⟩
    obtain ⟨hus, -, hxu⟩ := carrier_sub hs hxs
    have hxu' := openSimplex_subset_convexHull _ hxu
    rw [Yh_eq_Yb hindep hμ0 hμ1, hx, Yb_sub hindep hus hxu'] at hy0 hy1
    exact ⟨Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, hxs⟩, hy0, hy1⟩
  · rintro ⟨hx, hy0, hy1⟩
    obtain ⟨huf, hxu⟩ := carrier_spec hx
    have hxu' := openSimplex_subset_convexHull _ hxu
    obtain ⟨h0, h1, hxx⟩ := bc_spec hxu'
    refine ⟨carrier L z.1, huf, bc (carrier L z.1) z.1, h0, h1, hxx, ?_, ?_⟩
    · rw [Yh_eq_Yb (L.indep huf) h0 h1, hxx]; exact hy0
    · rw [Yh_eq_Yb (L.indep huf) h0 h1, hxx]; exact hy1

section
variable (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
  (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (hm : ∀ v, 0 < m v)
include hR hh hm

/-- The value of `V` at the PL height of a state. -/
theorem V_at_state {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ openSimplex u)
    {l : E → ℕ} (hl : IsState φ rk m u l) :
    V L rk φ Ξ h m x (Yb h u l x) = Ah rk φ Ξ h u l x := by
  have hxc := openSimplex_subset_convexHull u hx
  have hne := L.nonempty_of_mem_faces hu
  have hmono' := fun v => (hh v).monotone
  obtain ⟨k, w, hw, hk, hkb, h1, h2⟩ := exists_pair hR hh hu hxc _ (fun _ => 0) rfl
    (isState_zero u) ⟨hne.choose, hne.choose_spec, hm _⟩
    (Yb_le hxc hmono' fun v _ => Nat.zero_le (l v)) (Yb_le hxc hmono' hl.1)
  rw [V_eq_carrier hR hh hu hx hw hk hkb h1 h2]
  exact vf_at_state hh hu hx hR hw hk hkb hl h1 h2

omit hm in
theorem Ah_bot {u : Finset E} (hu : u ∈ L.faces) (x : E) :
    Ah rk φ Ξ h u (fun _ => 0) x = Ξ (top rk u) 0 x :=
  Ah_zero (L.nonempty_of_mem_faces hu) rfl x

omit hm in
theorem Ah_top {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ convexHull ℝ (↑u : Set E)) :
    Ah rk φ Ξ h u m x = Ξ (top rk u) (m (top rk u)) x := by
  obtain ⟨-, ilo, ihi⟩ := Ah_inv hR hh _ u hu rfl m (isState_top u)
  have hbr : ∀ v ∈ u, br φ (top rk u) (m (top rk u)) v = m v := fun v hv => by
    unfold br; split_ifs with hvt
    · rw [hvt]
    · exact hR.φtop u hu v hv
  exact le_antisymm (ihi _ le_rfl (fun v hv => (hbr v hv).ge) x hx)
    (ilo _ le_rfl (fun v hv => (hbr v hv).le) x hx)

end

/-- An injective continuous map on a compact set has a continuous inverse on its image. -/
theorem continuousOn_invFunOn_image {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty X] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  refine continuousOn_image_of_comp hK hf ?_
  refine continuousOn_id.congr fun x hx => ?_
  exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)

/-- The actual region between the bottom and top branches. -/
def actRegion (L : Geometry.SimplicialComplex ℝ E) (rk m : E → ℕ) (Ξ : E → ℕ → E → ℝ) :
    Set (E × ℝ) :=
  {z | z.1 ∈ L.space ∧ Ξ (top rk (carrier L z.1)) 0 z.1 ≤ z.2 ∧
    z.2 ≤ Ξ (top rk (carrier L z.1)) (m (top rk (carrier L z.1))) z.1}

/-- The vertical map on `E × ℝ`. -/
def vmap (L : Geometry.SimplicialComplex ℝ E) (rk : E → ℕ) (φ : E → E → ℕ → ℕ)
    (Ξ : E → ℕ → E → ℝ) (h : ℕ → E → ℝ) (m : E → ℕ) (z : E × ℝ) : E × ℝ :=
  (z.1, V L rk φ Ξ h m z.1 z.2)

/-- **The vertical homeomorphism.** -/
theorem vert_homeo (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (hm : ∀ v, 0 < m v)
    (hK : L.faces.Finite) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) :
    IsCompact (Gen.region L h m) ∧ ContinuousOn (vmap L rk φ Ξ h m) (Gen.region L h m) ∧
      InjOn (vmap L rk φ Ξ h m) (Gen.region L h m) ∧
      vmap L rk φ Ξ h m '' Gen.region L h m = actRegion L rk m Ξ := by
  set P := Gen.stepPrism L hR.fd h m hmono
  have hsp : P.space = Gen.region L h m := Gen.stepPrism_space hmono hR.fd hm
  have hmono' := fun v => (hh v).monotone
  -- compactness
  have hcpt : IsCompact (Gen.region L h m) := by
    rw [← hsp]
    haveI : Finite P.faces := (stepPrism_finite hK hR.fd hmono).to_subtype
    have : P.space = ⋃ A : P.faces, convexHull ℝ (↑(A : Finset (E × ℝ)) : Set (E × ℝ)) := by
      ext p
      rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
      exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s, s.2, hp⟩⟩
    rw [this]
    exact isCompact_iUnion fun A => Set.Finite.isCompact_convexHull (𝕜 := ℝ) A.1.finite_toSet
  have hcont : ContinuousOn (vmap L rk φ Ξ h m) (Gen.region L h m) := by
    rw [← hsp]; exact continuousOn_V hR hh hφ0 hm hK hmono
  -- the strict monotonicity on fibres
  have hstrict : ∀ x ∈ L.space, ∀ y y', Yb h (carrier L x) (fun _ => 0) x ≤ y → y < y' →
      y' ≤ Yb h (carrier L x) m x → V L rk φ Ξ h m x y < V L rk φ Ξ h m x y' := by
    intro x hx y y' h1 h2 h3
    obtain ⟨huf, hxu⟩ := carrier_spec hx
    exact V_strictMono hR hh hφ0 huf hxu hm h1 h2 h3
  refine ⟨hcpt, hcont, ?_, ?_⟩
  · -- injectivity
    intro z hz z' hz' heq
    simp only [vmap, Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    obtain ⟨hx, a0, a1⟩ := mem_region_iff.1 hz
    obtain ⟨-, b0, b1⟩ := mem_region_iff.1 hz'
    rw [← h1] at b0 b1 h2
    refine Prod.ext h1 ?_
    rcases lt_trichotomy z.2 z'.2 with hlt | heq | hgt
    · exact absurd h2 (hstrict _ hx _ _ a0 hlt b1).ne
    · exact heq
    · exact absurd h2 (hstrict _ hx _ _ b0 hgt a1).ne'
  · ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hx, a0, a1⟩ := mem_region_iff.1 hz
      obtain ⟨huf, hxu⟩ := carrier_spec hx
      have hxc := openSimplex_subset_convexHull _ hxu
      have e0 := V_at_state hR hh hm huf hxu (isState_zero _)
      have e1 := V_at_state hR hh hm huf hxu (isState_top _)
      rw [Ah_bot hR hh huf] at e0
      rw [Ah_top hR hh huf hxc] at e1
      refine ⟨by simpa [vmap] using hx, ?_, ?_⟩
      · rcases eq_or_lt_of_le a0 with he | hlt
        · simp only [vmap]; rw [← he, e0]
        · simp only [vmap]; rw [← e0]; exact (hstrict _ hx _ _ le_rfl hlt a1).le
      · rcases eq_or_lt_of_le a1 with he | hlt
        · simp only [vmap]; rw [he, e1]
        · simp only [vmap]; rw [← e1]; exact (hstrict _ hx _ _ a0 hlt le_rfl).le
    · rintro ⟨hx, c0, c1⟩
      obtain ⟨huf, hxu⟩ := carrier_spec hx
      have hxc := openSimplex_subset_convexHull _ hxu
      set u := carrier L z.1
      have hab : Yb h u (fun _ => 0) z.1 ≤ Yb h u m z.1 :=
        Yb_le hxc hmono' fun v _ => Nat.zero_le _
      have hmaps : ∀ y ∈ Icc (Yb h u (fun _ => 0) z.1) (Yb h u m z.1),
          ((z.1, y) : E × ℝ) ∈ Gen.region L h m :=
        fun y hy => mem_region_iff.2 ⟨hx, hy.1, hy.2⟩
      have hfc : ContinuousOn (fun y => V L rk φ Ξ h m z.1 y)
          (Icc (Yb h u (fun _ => 0) z.1) (Yb h u m z.1)) := by
        have := (hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
        exact continuous_snd.comp_continuousOn this
      have e0 := V_at_state hR hh hm huf hxu (isState_zero _)
      have e1 := V_at_state hR hh hm huf hxu (isState_top _)
      rw [Ah_bot hR hh huf] at e0
      rw [Ah_top hR hh huf hxc] at e1
      obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc hab hfc (by rw [e0, e1]; exact ⟨c0, c1⟩)
      exact ⟨(z.1, y), hmaps y hy, Prod.ext rfl hyz⟩

end SemialgMoments.Families.OMin
