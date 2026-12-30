module

public import SemialgMoments.Families.Prism

/-!
# The space of the staircase complex

Triangulation, stage T5b.

* `region L h r`: the points `(p, y)` with `p` in a face `s` of `L` (barycentric coordinates `μ`)
  and `y` between the interpolated bottom graph `Yh h s μ 0` and top graph `Yh h s μ r`.
* **`prism_space`**: for `1 ≤ r`, the space of `prism L rk h r` is `region L h r`.
* `prism_finite`: the staircase complex over a finite complex is finite.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
variable {L : Geometry.SimplicialComplex ℝ E} {rk : E → ℕ} {r : ℕ} {h : ℕ → E → ℝ}

/-- The region between the bottom and the top graph. -/
def region (L : Geometry.SimplicialComplex ℝ E) (h : ℕ → E → ℝ) (r : ℕ) : Set (E × ℝ) :=
  {x | ∃ s ∈ L.faces, ∃ μ : E → ℝ, (∀ v ∈ s, 0 ≤ μ v) ∧ ∑ v ∈ s, μ v = 1 ∧
    ∑ v ∈ s, μ v • v = x.1 ∧ Yh h s μ (fun _ => 0) ≤ x.2 ∧ x.2 ≤ Yh h s μ (fun _ => r)}

theorem Yh_le' (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} {μ : E → ℝ}
    (hμ : ∀ v ∈ u, 0 ≤ μ v) {l l' : E → ℕ} (hle : LeOn u l l') : Yh h u μ l ≤ Yh h u μ l' :=
  Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (monotone_nat_of_le_succ (fun n => hmono n v) (hle v hv)) (hμ v hv)

theorem sum_pts_mem {s : Finset E} {μ : E → ℝ} (hμ0 : ∀ v ∈ s, 0 ≤ μ v)
    (hμ1 : ∑ v ∈ s, μ v = 1) (l : E → ℕ) :
    ((∑ v ∈ s, μ v • v), Yh h s μ l) ∈ convexHull ℝ (↑(pts h s l) : Set (E × ℝ)) := by
  have : ((∑ v ∈ s, μ v • v), Yh h s μ l) = ∑ v ∈ s, μ v • (v, h (l v) v) := by
    ext
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  rw [this, ← Finset.centerMass_eq_of_sum_1 s (fun v => (v, h (l v) v)) hμ1]
  exact Finset.centerMass_mem_convexHull _ hμ0 (by rw [hμ1]; exact one_pos)
    fun v hv => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)

theorem pts_subset_stair (s : Finset E) (l : E → ℕ) (w : E) : pts h s l ⊆ stair h s l w :=
  Finset.subset_insert _ _

theorem pts_bump_subset_stair {s : Finset E} (l : E → ℕ) {w : E} :
    pts h s (bump l w) ⊆ stair h s l w := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
  by_cases hvw : v = w
  · subst hvw; rw [bump_self]; exact Finset.mem_insert_self _ _
  · rw [bump_of_ne _ hvw]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)

theorem mem_prism_faces {hrk : ∀ s ∈ L.faces, Set.InjOn rk s} {hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v}
    {A : Finset (E × ℝ)} : A ∈ (prism L rk h r hrk hmono).faces ↔ PFace h L rk r A := Iff.rfl

/-- One step of the staircase covers the band between two consecutive level functions. -/
theorem mem_space_step (hrk : ∀ s ∈ L.faces, Set.InjOn rk s)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {s : Finset E} (hs : s ∈ L.faces) {l : E → ℕ} {w : E}
    (hw : w ∈ s) (hl : Valid rk s l) (hlb : Valid rk s (bump l w))
    (hr : ∀ v ∈ s, bump l w v ≤ r) {μ : E → ℝ} (hμ0 : ∀ v ∈ s, 0 ≤ μ v)
    (hμ1 : ∑ v ∈ s, μ v = 1) {y : ℝ} (hy0 : Yh h s μ l ≤ y) (hy1 : y ≤ Yh h s μ (bump l w)) :
    ((∑ v ∈ s, μ v • v), y) ∈ (prism L rk h r hrk hmono).space := by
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

/-- Climbing the staircase. -/
theorem mem_space_climb (hrk : ∀ s ∈ L.faces, Set.InjOn rk s)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {s : Finset E} (hs : s ∈ L.faces) {μ : E → ℝ}
    (hμ0 : ∀ v ∈ s, 0 ≤ μ v) (hμ1 : ∑ v ∈ s, μ v = 1) {y : ℝ} :
    ∀ N : ℕ, ∀ l : E → ℕ, ∑ v ∈ s, (r - l v) = N → Valid rk s l → LeOn s l (fun _ => r) →
      (∃ v ∈ s, l v < r) → Yh h s μ l ≤ y → y ≤ Yh h s μ (fun _ => r) →
      ((∑ v ∈ s, μ v • v), y) ∈ (prism L rk h r hrk hmono).space := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l hN hl hlr ⟨v₁, hv₁, hv₁r⟩ hy0 hy1
  have hne : s.Nonempty := ⟨v₁, hv₁⟩
  obtain ⟨w₀, hw₀, hmin⟩ := s.exists_min_image l hne
  set M := s.filter fun v => l v = l w₀
  obtain ⟨w, hwM, hmax⟩ := M.exists_max_image rk ⟨w₀, Finset.mem_filter.2 ⟨hw₀, rfl⟩⟩
  obtain ⟨hws, hlw⟩ := Finset.mem_filter.1 hwM
  have hmaxv : ∀ v ∈ s, l v = l w₀ → rk v ≤ rk w := fun v hv hlv =>
    hmax v (Finset.mem_filter.2 ⟨hv, hlv⟩)
  obtain ⟨⟨i, hi⟩, hmon⟩ := hl
  have hlb : Valid rk s (bump l w) := by
    refine ⟨⟨l w₀, fun v hv => ?_⟩, fun v hv v' hv' hlt => ?_⟩
    · by_cases hvw : v = w
      · subst hvw; rw [bump_self, hlw]; exact Or.inr rfl
      · rw [bump_of_ne _ hvw]
        have := hmin v hv; have := hi v hv; have := hi w₀ hw₀; omega
    · by_cases hv'w : v' = w
      · subst hv'w
        have hvw : v ≠ v' := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
        rw [bump_self, bump_of_ne _ hvw]
        have := hmon v hv v' hv' hlt; omega
      · rw [bump_of_ne _ hv'w]
        by_cases hvw : v = w
        · subst hvw
          rw [bump_self]
          have h1 := hmon v hv v' hv' hlt
          by_contra hcon
          have : l v' = l w₀ := by omega
          have := hmaxv v' hv' this; omega
        · rw [bump_of_ne _ hvw]; exact hmon v hv v' hv' hlt
  have hbr : ∀ v ∈ s, bump l w v ≤ r := fun v hv => by
    by_cases hvw : v = w
    · subst hvw; rw [bump_self, hlw]; have := hmin v₁ hv₁; omega
    · rw [bump_of_ne _ hvw]; exact hlr v hv
  by_cases hy : y ≤ Yh h s μ (bump l w)
  · exact mem_space_step hrk hmono hs hws ⟨⟨i, hi⟩, hmon⟩ hlb hbr hμ0 hμ1 hy0 hy
  · push Not at hy
    have hex : ∃ v ∈ s, bump l w v < r := by
      by_contra hcon
      push Not at hcon
      have : Yh h s μ (bump l w) = Yh h s μ (fun _ => r) :=
        Yh_congr fun v hv => le_antisymm (hbr v hv) (hcon v hv)
      linarith
    have hlt : ∑ v ∈ s, (r - bump l w v) < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨w, hws, ?_⟩
      · have := le_bump s l w v hv; omega
      · rw [bump_self]; have := hmin v₁ hv₁; rw [← hlw] at this; omega
    exact ih _ hlt _ rfl hlb hbr hex hy.le hy1

/-- **The space of the staircase complex is the region between the graphs.** -/
theorem prism_space (hrk : ∀ s ∈ L.faces, Set.InjOn rk s) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v)
    (hr : 1 ≤ r) : (prism L rk h r hrk hmono).space = region L h r := by
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨B, hBA, hBne, hxB⟩ := exists_openSimplex_of_mem_convexHull hxA
    have hB : PFace h L rk r B := (prism L rk h r hrk hmono).down_closed hA hBA hBne
    obtain ⟨u, hu, l, hl, hform, hlr⟩ := face_structure hB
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
    have hne := L.nonempty_of_mem_faces hs
    obtain ⟨v₁, hv₁⟩ := hne
    have := mem_space_climb (r := r) hrk hmono hs hμ0 hμ1 _ (fun _ => 0) rfl
      ⟨⟨0, fun v _ => Or.inl rfl⟩, fun _ _ _ _ _ => le_rfl⟩ (fun v _ => Nat.zero_le _)
      ⟨v₁, hv₁, hr⟩ hy0 hy1
    rw [hμx] at this
    exact this

/-- The staircase complex over a finite complex is finite. -/
theorem prism_finite (hrk : ∀ s ∈ L.faces, Set.InjOn rk s) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v)
    (hL : L.faces.Finite) : (prism L rk h r hrk hmono).faces.Finite := by
  set W := hL.toFinset.biUnion id
  set V : Finset (E × ℝ) := (W ×ˢ Finset.range (r + 1)).image fun p => (p.1, h p.2 p.1)
  refine (V.powerset.finite_toSet).subset fun A hA => ?_
  obtain ⟨_, s, hs, l, w, hw, -, -, hr, hAs⟩ := hA
  have hsW : ∀ v ∈ s, v ∈ W := fun v hv =>
    Finset.mem_biUnion.2 ⟨s, hL.mem_toFinset.2 hs, hv⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  refine hAs.trans fun q hq => ?_
  rcases Finset.mem_insert.1 hq with rfl | hq
  · have := hr w hw; rw [bump_self] at this
    exact Finset.mem_image.2 ⟨(w, l w + 1), Finset.mem_product.2 ⟨hsW w hw,
      Finset.mem_range.2 (by omega)⟩, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    have := (le_bump s l w v hv).trans (hr v hv)
    exact Finset.mem_image.2 ⟨(v, l v), Finset.mem_product.2 ⟨hsW v hv,
      Finset.mem_range.2 (by omega)⟩, rfl⟩

end SemialgMoments.Families.OMin
