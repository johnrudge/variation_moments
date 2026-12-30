module

public import SemialgMoments.Families.Steps

/-!
# The space of a generic staircase complex

Triangulation, stage T5f. Suppose the zero level function is admissible on each face, every
admissible `l` below the top `m` can be raised at one vertex, and admissible level functions stay
below `m`. Then the generic staircase complex fills the region between level `0` and the
per-vertex top levels `m` (`Gen.prism_space`). The step-order states satisfy these hypotheses
(`Gen.stepPrism_space`).
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin.Gen

open SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
variable {h : ℕ → E → ℝ}
variable {L : Geometry.SimplicialComplex ℝ E} {St : Finset E → (E → ℕ) → Prop} {m : E → ℕ}

/-- The region between level `0` and the top levels. -/
def region (L : Geometry.SimplicialComplex ℝ E) (h : ℕ → E → ℝ) (m : E → ℕ) : Set (E × ℝ) :=
  {x | ∃ s ∈ L.faces, ∃ μ : E → ℝ, (∀ v ∈ s, 0 ≤ μ v) ∧ ∑ v ∈ s, μ v = 1 ∧
    ∑ v ∈ s, μ v • v = x.1 ∧ Yh h s μ (fun _ => 0) ≤ x.2 ∧ x.2 ≤ Yh h s μ m}

variable (hres : ∀ (s u : Finset E) (l : E → ℕ), St s l → u ⊆ s → St u l)
  (htot : ∀ u ∈ L.faces, ∀ l l', St u l → St u l' → LeOn u l l' ∨ LeOn u l' l)
  (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v)

include hres htot in
theorem mem_space_step {s : Finset E} (hs : s ∈ L.faces) {l : E → ℕ} {w : E}
    (hw : w ∈ s) (hl : St s l) (hlb : St s (bump l w))
    (hr : ∀ v ∈ s, bump l w v ≤ m v) {μ : E → ℝ} (hμ0 : ∀ v ∈ s, 0 ≤ μ v)
    (hμ1 : ∑ v ∈ s, μ v = 1) {y : ℝ} (hy0 : Yh h s μ l ≤ y) (hy1 : y ≤ Yh h s μ (bump l w)) :
    ((∑ v ∈ s, μ v • v), y) ∈ (prism L St h m hres htot hmono).space := by
  set p := ∑ v ∈ s, μ v • v
  have hP0 : (p, Yh h s μ l) ∈ convexHull ℝ (↑(stair h s l w) : Set (E × ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 (pts_subset_stair s l w)) (sum_pts_mem hμ0 hμ1 l)
  have hP1 : (p, Yh h s μ (bump l w)) ∈ convexHull ℝ (↑(stair h s l w) : Set (E × ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 (pts_bump_subset_stair l)) (sum_pts_mem hμ0 hμ1 _)
  have hmem : (p, y) ∈ convexHull ℝ (↑(stair h s l w) : Set (E × ℝ)) := by
    rcases eq_or_lt_of_le (hy0.trans hy1) with heq | hlt
    · have : y = Yh h s μ l := le_antisymm (heq ▸ hy1) hy0
      rw [this]; exact hP0
    · set t := (y - Yh h s μ l) / (Yh h s μ (bump l w) - Yh h s μ l)
      have hd : 0 < Yh h s μ (bump l w) - Yh h s μ l := sub_pos.2 hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hy0) hd.le
      have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
      have := convex_convexHull ℝ _ hP0 hP1 (sub_nonneg.2 ht1) ht0 (by ring)
      convert this using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst]; rw [← add_smul]; simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        field_simp
        ring
  exact Geometry.SimplicialComplex.mem_space_iff.2
    ⟨stair h s l w, ⟨⟨_, Finset.mem_insert_self _ _⟩, s, hs, l, w, hw, hl, hlb, hr, subset_rfl⟩,
      hmem⟩

include hres htot in
theorem mem_space_climb
    (hbump : ∀ s ∈ L.faces, ∀ l, St s l → (∃ v ∈ s, l v < m v) →
      ∃ w ∈ s, l w < m w ∧ St s (bump l w))
    (hle : ∀ s ∈ L.faces, ∀ l, St s l → LeOn s l m)
    {s : Finset E} (hs : s ∈ L.faces) {μ : E → ℝ}
    (hμ0 : ∀ v ∈ s, 0 ≤ μ v) (hμ1 : ∑ v ∈ s, μ v = 1) {y : ℝ} :
    ∀ N : ℕ, ∀ l : E → ℕ, ∑ v ∈ s, (m v - l v) = N → St s l →
      (∃ v ∈ s, l v < m v) → Yh h s μ l ≤ y → y ≤ Yh h s μ m →
      ((∑ v ∈ s, μ v • v), y) ∈ (prism L St h m hres htot hmono).space := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l hN hl hex hy0 hy1
  obtain ⟨w, hws, hwlt, hlb⟩ := hbump s hs l hl hex
  have hlm := hle s hs l hl
  have hbr : ∀ v ∈ s, bump l w v ≤ m v := fun v hv => by
    by_cases hvw : v = w
    · subst hvw; rw [bump_self]; omega
    · rw [bump_of_ne _ hvw]; exact hlm v hv
  by_cases hy : y ≤ Yh h s μ (bump l w)
  · exact mem_space_step hres htot hmono hs hws hl hlb hbr hμ0 hμ1 hy0 hy
  · push Not at hy
    have hex' : ∃ v ∈ s, bump l w v < m v := by
      by_contra hcon
      push Not at hcon
      have : Yh h s μ (bump l w) = Yh h s μ m :=
        Yh_congr fun v hv => le_antisymm (hbr v hv) (hcon v hv)
      linarith
    have hlt : ∑ v ∈ s, (m v - bump l w v) < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨w, hws, ?_⟩
      · have := le_bump s l w v hv; omega
      · rw [bump_self]; omega
    exact ih _ hlt _ rfl hlb hex' hy.le hy1

include hres htot in
/-- **The space of a generic staircase complex.** -/
theorem prism_space (hzero : ∀ s ∈ L.faces, St s fun _ => 0)
    (hbump : ∀ s ∈ L.faces, ∀ l, St s l → (∃ v ∈ s, l v < m v) →
      ∃ w ∈ s, l w < m w ∧ St s (bump l w))
    (hle : ∀ s ∈ L.faces, ∀ l, St s l → LeOn s l m) (hpos : ∀ v, 0 < m v) :
    (prism L St h m hres htot hmono).space = region L h m := by
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨B, hBA, hBne, hxB⟩ := exists_openSimplex_of_mem_convexHull hxA
    have hB : PFace h L St m B := (prism L St h m hres htot hmono).down_closed hA hBA hBne
    obtain ⟨u, hu, l, hl, hform, hlr⟩ := face_structure hres hB
    rcases hform with rfl | ⟨w, hw, hlb, hne, rfl, hbr⟩
    · obtain ⟨μ, hμ, hμ1, hμx, hy⟩ := coords_pts hxB
      have hμ0 : ∀ v ∈ u, 0 ≤ μ v := fun v hv => (hμ v hv).le
      exact ⟨u, hu, μ, hμ0, hμ1, hμx, hy ▸ Yh_le' hmono hμ0 fun v _ => Nat.zero_le _,
        hy ▸ Yh_le' hmono hμ0 hlr⟩
    · obtain ⟨μ, hμ, hμ1, hμx, hy0, hy1⟩ := coords_stair hmono hw hne hxB
      have hμ0 : ∀ v ∈ u, 0 ≤ μ v := fun v hv => (hμ v hv).le
      exact ⟨u, hu, μ, hμ0, hμ1, hμx,
        (Yh_le' hmono hμ0 fun v _ => Nat.zero_le _).trans hy0.le,
        hy1.le.trans (Yh_le' hmono hμ0 hbr)⟩
  · rintro ⟨s, hs, μ, hμ0, hμ1, hμx, hy0, hy1⟩
    obtain ⟨v₁, hv₁⟩ := L.nonempty_of_mem_faces hs
    have := mem_space_climb hres htot hmono hbump hle hs hμ0 hμ1 _ (fun _ => 0) rfl
      (hzero s hs) ⟨v₁, hv₁, hpos v₁⟩ hy0 hy1
    rw [hμx] at this
    exact this

omit hres htot in
/-- **The step-order staircase complex** of a family of flags. -/
def stepPrism {φ : E → E → ℕ → ℕ} {rk : E → ℕ} (L : Geometry.SimplicialComplex ℝ E)
    (hfd : ∀ u ∈ L.faces, FlagData φ rk u) (h : ℕ → E → ℝ) (m : E → ℕ)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) : Geometry.SimplicialComplex ℝ (E × ℝ) :=
  prism L (IsState φ rk m) h m (fun _ _ _ hl hu => hl.mono hu)
    (fun u hu _ _ hl hl' => isState_total (hfd u hu) hl hl') hmono

omit hres htot in
/-- **The step-order staircase complex fills the region.** -/
theorem stepPrism_space {φ : E → E → ℕ → ℕ} {rk : E → ℕ}
    (hfd : ∀ u ∈ L.faces, FlagData φ rk u) (hpos : ∀ v, 0 < m v) :
    (stepPrism L hfd h m hmono).space = region L h m :=
  prism_space _ _ hmono (fun _ _ => isState_zero _)
    (fun u hu _ hl hex => exists_bump (hfd u hu) hl hex) (fun _ _ _ hl => hl.1) hpos

end SemialgMoments.Families.OMin.Gen
