module

public import SemialgMoments.Families.Subdiv

/-!
# Staircase (prism) complexes between ordered graphs

Triangulation, stage T5a. Let `L` be a simplicial complex in `E`, `rk : E → ℕ` injective on each
face of `L` (a vertex order), and `h : ℕ → E → ℝ` heights, nondecreasing in the level. The points
`(v, h ℓ v)` are the vertices. The maximal simplices over a face `s` are staircases: level `i`
below a threshold vertex `w`, level `i + 1` from `w` on, with both levels at `w`. Graphs may
touch (`h ℓ v = h (ℓ+1) v`), and then staircases degenerate.

* `ofUnique`: a down-closed family of affinely independent simplices with pairwise disjoint open
  simplices is a simplicial complex.
* `Valid`, `bump`, `pts`: level functions and their point sets.
* `valid_total`: valid level functions on a face are totally ordered.
* `face_structure`: a face is either `pts u l` or a nondegenerate staircase
  `insert (w, h (l w + 1) w) (pts u l)` over its projection `u`.
* **`prism_unique`**: distinct faces have disjoint open simplices.
* **`prism L rk h`**: the staircase complex in `E × ℝ`.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

/-! ## Complexes from disjoint open simplices -/

section OfUnique

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

/-- A complex from a down-closed family of affinely independent simplices whose open simplices
are pairwise disjoint. -/
def ofUnique (faces : Set (Finset V)) (hne : ∀ s ∈ faces, s.Nonempty)
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces)
    (hind : ∀ s ∈ faces, AffineIndependent ℝ ((↑) : s → V))
    (huniq : ∀ s ∈ faces, ∀ t ∈ faces, ∀ x, x ∈ openSimplex s → x ∈ openSimplex t → s = t) :
    Geometry.SimplicialComplex ℝ V where
  faces := faces
  isRelLowerSet_faces := fun s hs => ⟨hne s hs, fun t hts ht => hdown s hs t hts ht⟩
  indep := fun hs => hind _ hs
  inter_subset_convexHull := by
    intro s t hs ht x ⟨hxs, hxt⟩
    obtain ⟨s', hs's, hs'ne, hxs'⟩ := exists_openSimplex_of_mem_convexHull hxs
    obtain ⟨t', ht't, ht'ne, hxt'⟩ := exists_openSimplex_of_mem_convexHull hxt
    have hst := huniq s' (hdown s hs s' hs's hs'ne) t' (hdown t ht t' ht't ht'ne) x hxs' hxt'
    subst hst
    refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxs')
    intro y hy
    exact ⟨Finset.mem_coe.2 (hs's (Finset.mem_coe.1 hy)),
      Finset.mem_coe.2 (ht't (Finset.mem_coe.1 hy))⟩

theorem affineIndependent_of_coeffs {A : Finset V}
    (h : ∀ c : V → ℝ, ∑ q ∈ A, c q = 0 → ∑ q ∈ A, c q • q = 0 → ∀ q ∈ A, c q = 0) :
    AffineIndependent ℝ ((↑) : A → V) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw1 i
  rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hw1
  set c : V → ℝ := fun q => if hq : q ∈ A then w ⟨q, hq⟩ else 0
  have hc : ∀ g : V → V, ∑ q ∈ A, c q • g q = ∑ j : A, w j • g j := fun g => by
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun j _ => by simp [c, j.2]
  have hc' : ∑ q ∈ A, c q = ∑ j : A, w j := by
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun j _ => by simp [c, j.2]
  have := h c (hc'.trans hw0) ((hc id).trans (by simpa using hw1)) i i.2
  simpa [c, i.2] using this

end OfUnique

/-! ## Level functions -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Raise the level at `w`. -/
def bump (l : E → ℕ) (w : E) : E → ℕ := fun v => if v = w then l v + 1 else l v

@[simp] theorem bump_self (l : E → ℕ) (w : E) : bump l w w = l w + 1 := by simp [bump]

theorem bump_of_ne (l : E → ℕ) {v w : E} (h : v ≠ w) : bump l w v = l v := by simp [bump, h]

/-- A valid level function on `s`: two consecutive levels, nondecreasing in the vertex order. -/
def Valid (rk : E → ℕ) (s : Finset E) (l : E → ℕ) : Prop :=
  (∃ i, ∀ v ∈ s, l v = i ∨ l v = i + 1) ∧ ∀ v ∈ s, ∀ v' ∈ s, rk v < rk v' → l v ≤ l v'

theorem Valid.mono {rk : E → ℕ} {s u : Finset E} {l : E → ℕ} (h : Valid rk s l) (hu : u ⊆ s) :
    Valid rk u l :=
  ⟨let ⟨i, hi⟩ := h.1; ⟨i, fun v hv => hi v (hu hv)⟩,
    fun v hv v' hv' => h.2 v (hu hv) v' (hu hv')⟩

/-- The pointwise order on `u`. -/
def LeOn (u : Finset E) (l l' : E → ℕ) : Prop := ∀ v ∈ u, l v ≤ l' v

/-- **Valid level functions are totally ordered.** -/
theorem valid_total {rk : E → ℕ} {u : Finset E} (hrk : Set.InjOn rk u) {l l' : E → ℕ}
    (hl : Valid rk u l) (hl' : Valid rk u l') : LeOn u l l' ∨ LeOn u l' l := by
  by_contra hcon
  simp only [LeOn, not_or, not_forall, not_le] at hcon
  obtain ⟨⟨v, hv, h1⟩, ⟨v', hv', h2⟩⟩ := hcon
  obtain ⟨⟨i, hi⟩, hmon⟩ := hl
  obtain ⟨⟨i', hi'⟩, hmon'⟩ := hl'
  have a1 := hi v hv; have a2 := hi v' hv'; have a3 := hi' v hv; have a4 := hi' v' hv'
  rcases lt_trichotomy (rk v) (rk v') with hlt | heq | hgt
  · have := hmon v hv v' hv' hlt; have := hmon' v hv v' hv' hlt; omega
  · have := hrk hv hv' heq; subst this; omega
  · have := hmon v' hv' v hv hgt; have := hmon' v' hv' v hv hgt; omega

theorem between {u : Finset E} {l l'' : E → ℕ} {w : E} (h1 : LeOn u l l'')
    (h2 : LeOn u l'' (bump l w)) :
    (∀ v ∈ u, l'' v = l v) ∨ (∀ v ∈ u, l'' v = bump l w v) := by
  by_cases hw : w ∈ u ∧ l'' w = l w + 1
  · right; intro v hv
    by_cases hvw : v = w
    · subst hvw; rw [bump_self]; exact hw.2
    · have := h1 v hv; have := h2 v hv; rw [bump_of_ne _ hvw] at *; omega
  · left; intro v hv
    by_cases hvw : v = w
    · subst hvw; have := h1 v hv; have := h2 v hv; rw [bump_self] at this
      have : ¬ l'' v = l v + 1 := fun h => hw ⟨hv, h⟩
      omega
    · have := h1 v hv; have := h2 v hv; rw [bump_of_ne _ hvw] at *; omega

/-! ## Point sets and heights along a vertical line -/

variable (h : ℕ → E → ℝ)

/-- The points over `s` at levels `l`. -/
def pts (s : Finset E) (l : E → ℕ) : Finset (E × ℝ) := s.image fun v => (v, h (l v) v)

/-- The height over the point with barycentric coordinates `μ`. -/
def Yh (u : Finset E) (μ : E → ℝ) (l : E → ℕ) : ℝ := ∑ v ∈ u, μ v * h (l v) v

variable {h}

theorem pts_injOn (s : Finset E) (l : E → ℕ) :
    Set.InjOn (fun v => (v, h (l v) v)) (s : Set E) := fun _ _ _ _ hab => congrArg Prod.fst hab

theorem pts_congr {u : Finset E} {l l' : E → ℕ} (he : ∀ v ∈ u, h (l v) v = h (l' v) v) :
    pts h u l = pts h u l' :=
  Finset.image_congr fun v hv => by rw [he v hv]

theorem Yh_le (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} {μ : E → ℝ}
    (hμ : ∀ v ∈ u, 0 < μ v) {l l' : E → ℕ} (hle : LeOn u l l') : Yh h u μ l ≤ Yh h u μ l' :=
  Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (monotone_nat_of_le_succ (fun n => hmono n v) (hle v hv)) (hμ v hv).le

theorem pts_eq_of_Yh_eq (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} {μ : E → ℝ}
    (hμ : ∀ v ∈ u, 0 < μ v) {l l' : E → ℕ} (hle : LeOn u l l')
    (heq : Yh h u μ l = Yh h u μ l') : pts h u l = pts h u l' := by
  have hterm := (Finset.sum_eq_sum_iff_of_le fun v hv => mul_le_mul_of_nonneg_left
    (monotone_nat_of_le_succ (fun n => hmono n v) (hle v hv)) (hμ v hv).le).1 heq
  exact pts_congr fun v hv => mul_left_cancel₀ (hμ v hv).ne' (hterm v hv)

theorem Yh_congr {u : Finset E} {μ : E → ℝ} {l l' : E → ℕ} (he : ∀ v ∈ u, l v = l' v) :
    Yh h u μ l = Yh h u μ l' :=
  Finset.sum_congr rfl fun v hv => by rw [he v hv]

theorem Yh_bump {u : Finset E} {μ : E → ℝ} {l : E → ℕ} {w : E} (hw : w ∈ u) :
    Yh h u μ (bump l w) = Yh h u μ l + μ w * (h (l w + 1) w - h (l w) w) := by
  rw [Yh, Yh, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single w]
  · rw [bump_self]; ring
  · intro v _ hvw; rw [bump_of_ne _ hvw, sub_self]
  · intro h'; exact absurd hw h'

theorem le_bump (u : Finset E) (l : E → ℕ) (w : E) : LeOn u l (bump l w) := fun v _ => by
  by_cases hvw : v = w
  · subst hvw; rw [bump_self]; omega
  · rw [bump_of_ne _ hvw]

theorem not_le_bump_bump {u : Finset E} {l l' : E → ℕ} (he : ∀ v ∈ u, l v = l' v) {w w' : E}
    (hw : w ∈ u) (hww' : w ≠ w') : ¬ LeOn u (bump l w) (bump l' w') := fun hle => by
  have := hle w hw
  rw [bump_self, bump_of_ne _ hww', he w hw] at this
  omega

/-! ## Coordinates of points of faces -/

theorem coords_pts {u : Finset E} {l : E → ℕ} {x : E × ℝ} (hx : x ∈ openSimplex (pts h u l)) :
    ∃ μ : E → ℝ, (∀ v ∈ u, 0 < μ v) ∧ ∑ v ∈ u, μ v = 1 ∧ ∑ v ∈ u, μ v • v = x.1 ∧
      Yh h u μ l = x.2 := by
  obtain ⟨wt, hw0, hw1, hwx⟩ := hx
  rw [pts, Finset.sum_image (pts_injOn u l)] at hw1 hwx
  rw [pts] at hw0
  refine ⟨fun v => wt (v, h (l v) v), fun v hv => hw0 _ (Finset.mem_image_of_mem _ hv), hw1,
    ?_, ?_⟩
  · rw [← hwx, Prod.fst_sum]; rfl
  · rw [← hwx, Prod.snd_sum]; rfl

theorem coords_stair (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} {l : E → ℕ} {w : E}
    (hw : w ∈ u)
    (hne : h (l w) w ≠ h (l w + 1) w) {x : E × ℝ}
    (hx : x ∈ openSimplex (insert (w, h (l w + 1) w) (pts h u l))) :
    ∃ μ : E → ℝ, (∀ v ∈ u, 0 < μ v) ∧ ∑ v ∈ u, μ v = 1 ∧ ∑ v ∈ u, μ v • v = x.1 ∧
      Yh h u μ l < x.2 ∧ x.2 < Yh h u μ (bump l w) := by
  obtain ⟨wt, hw0, hw1, hwx⟩ := hx
  have hnot : (w, h (l w + 1) w) ∉ pts h u l := by
    intro hm
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hm
    have h1 : v = w := congrArg Prod.fst hv
    subst h1
    exact hne (congrArg Prod.snd hv)
  rw [Finset.sum_insert hnot, pts, Finset.sum_image (pts_injOn u l)] at hw1 hwx
  set c := wt (w, h (l w + 1) w)
  have hc : 0 < c := hw0 _ (Finset.mem_insert_self _ _)
  have hlow : ∀ v ∈ u, 0 < wt (v, h (l v) v) := fun v hv =>
    hw0 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  set μ : E → ℝ := fun v => wt (v, h (l v) v) + if v = w then c else 0
  have hsumμ : ∀ g : E → ℝ, ∑ v ∈ u, μ v * g v = ∑ v ∈ u, wt (v, h (l v) v) * g v + c * g w :=
    fun g => by
      simp only [μ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' u w, ite_eq_left hw]
  have hμw : μ w = wt (w, h (l w) w) + c := by simp [μ]
  have hlt : h (l w) w < h (l w + 1) w := lt_of_le_of_ne (hmono _ w) hne
  have hx2 : x.2 = c * h (l w + 1) w + ∑ v ∈ u, wt (v, h (l v) v) * h (l v) v := by
    rw [← hwx, Prod.snd_add, Prod.snd_sum]; rfl
  refine ⟨μ, fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · have := hlow v hv
    simp only [μ]; split_ifs <;> linarith
  · have := hsumμ fun _ => 1
    simp only [mul_one] at this
    rw [this]; linarith
  · simp only [μ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' u w, ite_eq_left hw, ← hwx, Prod.fst_add, Prod.fst_sum]
    simp only [Prod.smul_fst]
    exact add_comm _ _
  · rw [Yh, hsumμ fun v => h (l v) v, hx2]
    nlinarith [mul_pos hc (sub_pos.2 hlt)]
  · rw [Yh_bump hw, Yh, hsumμ fun v => h (l v) v, hμw, hx2]
    nlinarith [mul_pos (hlow w hw) (sub_pos.2 hlt)]

/-! ## Faces -/

variable (h) in
/-- The staircase over `s` with threshold `w`. -/
def stair (s : Finset E) (l : E → ℕ) (w : E) : Finset (E × ℝ) :=
  insert (w, h (l w + 1) w) (pts h s l)

variable (h) in
/-- The faces of the staircase complex. -/
def PFace (L : Geometry.SimplicialComplex ℝ E) (rk : E → ℕ) (r : ℕ) (A : Finset (E × ℝ)) :
    Prop :=
  A.Nonempty ∧ ∃ s ∈ L.faces, ∃ l w, w ∈ s ∧ Valid rk s l ∧ Valid rk s (bump l w) ∧
    (∀ v ∈ s, bump l w v ≤ r) ∧ A ⊆ stair h s l w

variable {L : Geometry.SimplicialComplex ℝ E} {rk : E → ℕ} {r : ℕ}

theorem not_mem_pts {s : Finset E} {l : E → ℕ} {w : E} (hne : h (l w) w ≠ h (l w + 1) w) :
    (w, h (l w + 1) w) ∉ pts h s l := by
  intro hm
  obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hm
  have h1 : v = w := congrArg Prod.fst hv
  subst h1
  exact hne (congrArg Prod.snd hv)

/-- **The structure of a face.** -/
theorem face_structure {A : Finset (E × ℝ)} (hA : PFace h L rk r A) :
    ∃ u ∈ L.faces, ∃ l : E → ℕ, Valid rk u l ∧ (A = pts h u l ∨
      ∃ w ∈ u, Valid rk u (bump l w) ∧ h (l w) w ≠ h (l w + 1) w ∧ A = stair h u l w ∧
        LeOn u (bump l w) (fun _ => r)) ∧ LeOn u l (fun _ => r) := by
  obtain ⟨⟨q₀, hq₀⟩, s, hs, l, w, hws, hl, hlb, hr, hAs⟩ := hA
  have hmem : ∀ q ∈ A, q = (w, h (l w + 1) w) ∨ (q.1 ∈ s ∧ q.2 = h (l q.1) q.1) := by
    intro q hq
    rcases Finset.mem_insert.1 (hAs hq) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨hv, rfl⟩
  set u := A.image Prod.fst
  have hinu : ∀ q ∈ A, q.1 ∈ u := fun q hq => Finset.mem_image_of_mem _ hq
  have hfib : ∀ v ∈ u, ∃ q ∈ A, q.1 = v := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv; exact ⟨q, hq, rfl⟩
  have hus : u ⊆ s := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := hfib v hv
    rcases hmem q hq with h1 | h1
    · rw [h1]; exact hws
    · exact h1.1
  have hu : u ∈ L.faces := L.down_closed hs hus ⟨q₀.1, hinu q₀ hq₀⟩
  refine ⟨u, hu, ?_⟩
  by_cases hT : (w, h (l w) w) ∈ A ∧ (w, h (l w + 1) w) ∈ A ∧ h (l w) w ≠ h (l w + 1) w
  · refine ⟨l, hl.mono hus, Or.inr ⟨w, hinu _ hT.1, hlb.mono hus, hT.2.2, ?_,
      fun v hv => hr v (hus hv)⟩, fun v hv => (le_bump u l w v hv).trans (hr v (hus hv))⟩
    ext ⟨q1, q2⟩
    rw [stair, Finset.mem_insert, pts, Finset.mem_image]
    constructor
    · intro hq
      rcases hmem _ hq with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨q1, hinu _ hq, ?_⟩
        simp only at h1 ⊢; rw [h1.2]
    · rintro (h1 | ⟨v, hv, h1⟩)
      · rw [h1]; exact hT.2.1
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨q, hq, hqv⟩ := hfib v hv
        rcases hmem q hq with h2 | h2
        · have : v = w := by rw [← hqv, h2]
          subst this; exact hT.1
        · have : q = (v, h (l v) v) := Prod.ext hqv (by rw [h2.2, hqv])
          rw [← this]; exact hq
  · set up := (w, h (l w + 1) w)
    set l' := if up ∈ A then bump l w else l
    have hup1 : up ∈ A → ∀ v, l' v = bump l w v := fun h' v => by simp [l', h']
    have hup2 : up ∉ A → ∀ v, l' v = l v := fun h' v => by simp [l', h']
    have hl' : Valid rk u l' := by
      by_cases hup : up ∈ A
      · simp only [l', ite_eq_left hup]; exact hlb.mono hus
      · simp only [l', ite_eq_right hup]; exact hl.mono hus
    have hl'r : LeOn u l' (fun _ => r) := fun v hv => by
      by_cases hup : up ∈ A
      · rw [hup1 hup]; exact hr v (hus hv)
      · rw [hup2 hup]; exact (le_bump u l w v hv).trans (hr v (hus hv))
    refine ⟨l', hl', Or.inl ?_, hl'r⟩
    ext ⟨q1, q2⟩
    rw [pts, Finset.mem_image]
    constructor
    · intro hq
      refine ⟨q1, hinu _ hq, Prod.ext rfl ?_⟩
      simp only
      rcases hmem _ hq with h1 | h1
      · simp only [up, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [hup1 hq, bump_self]
      · simp only at h1
        by_cases hvw : q1 = w
        · subst hvw
          by_cases hup : up ∈ A
          · have hlo : (q1, h (l q1) q1) ∈ A := by rw [← h1.2]; exact hq
            have heq : h (l q1) q1 = h (l q1 + 1) q1 := by
              by_contra hne; exact hT ⟨hlo, hup, hne⟩
            rw [hup1 hup, bump_self, h1.2, heq]
          · rw [hup2 hup, h1.2]
        · rw [h1.2]
          by_cases hup : up ∈ A
          · rw [hup1 hup, bump_of_ne _ hvw]
          · rw [hup2 hup]
    · rintro ⟨v, hv, h1⟩
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨q, hq, hqv⟩ := hfib v hv
      rcases hmem q hq with h2 | h2
      · have hvw : v = w := by rw [← hqv, h2]
        subst hvw
        have hup : up ∈ A := h2 ▸ hq
        rw [hup1 hup, bump_self]; exact hup
      · have hq' : (v, h (l v) v) ∈ A := by
          have : q = (v, h (l v) v) := Prod.ext hqv (by rw [h2.2, hqv])
          rw [← this]; exact hq
        by_cases hvw : v = w
        · subst hvw
          by_cases hup : up ∈ A
          · rw [hup1 hup, bump_self]; exact hup
          · rw [hup2 hup]; exact hq'
        · by_cases hup : up ∈ A
          · rw [hup1 hup, bump_of_ne _ hvw]; exact hq'
          · rw [hup2 hup]; exact hq'

/-- Staircases are affinely independent. -/
theorem stair_indep {s : Finset E} (hs : s ∈ L.faces) {l : E → ℕ} {w : E} (hw : w ∈ s) :
    AffineIndependent ℝ ((↑) : stair h s l w → E × ℝ) := by
  apply affineIndependent_of_coeffs
  intro c hc0 hc1
  have hinj := pts_injOn (h := h) s l
  by_cases heq : h (l w) w = h (l w + 1) w
  · have hmemup : (w, h (l w + 1) w) ∈ pts h s l :=
      Finset.mem_image.2 ⟨w, hw, by rw [heq]⟩
    rw [stair, Finset.insert_eq_of_mem hmemup] at hc0 hc1 ⊢
    rw [pts, Finset.sum_image hinj] at hc0 hc1
    have h1 : ∑ v ∈ s, c (v, h (l v) v) • v = 0 := by
      have := congrArg Prod.fst hc1
      rw [Prod.fst_sum] at this
      simpa using this
    have := (L.indep hs).eq_zero_of_sum_eq_zero_subtype (w := fun v => c (v, h (l v) v)) hc0 h1
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact this v hv
  · rw [stair, Finset.sum_insert (not_mem_pts heq), pts, Finset.sum_image hinj] at hc0 hc1
    set c₀ := c (w, h (l w + 1) w)
    set d : E → ℝ := fun v => c (v, h (l v) v) + if v = w then c₀ else 0
    have hd0 : ∑ v ∈ s, d v = 0 := by
      simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq' s w, ite_eq_left hw]; linarith
    have hfst := congrArg Prod.fst hc1
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at hfst
    have hd1 : ∑ v ∈ s, d v • v = 0 := by
      simp only [d, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq' s w, ite_eq_left hw]
      rw [← hfst]; abel
    have hdz := (L.indep hs).eq_zero_of_sum_eq_zero_subtype hd0 hd1
    have hother : ∀ v ∈ s, v ≠ w → c (v, h (l v) v) = 0 := fun v hv hvw => by
      have := hdz v hv; simpa [d, hvw] using this
    have hcw : c (w, h (l w) w) = -c₀ := by
      have := hdz w hw; simp only [d, ite_true] at this; linarith
    have h2 := congrArg Prod.snd hc1
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
    rw [Finset.sum_eq_single w (fun v hv hvw => by rw [hother v hv hvw, zero_mul])
      (fun h' => absurd hw h'), hcw] at h2
    have hc₀ : c₀ = 0 := by
      have : c₀ * (h (l w + 1) w - h (l w) w) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact h3
      · exact absurd (sub_eq_zero.1 h3).symm heq
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hc₀
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      by_cases hvw : v = w
      · subst hvw; rw [hcw, hc₀, neg_zero]
      · exact hother v hv hvw

/-! ## Disjointness of open simplices -/

theorem face_coords (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {A : Finset (E × ℝ)} {u : Finset E}
    {l : E → ℕ} (hform : A = pts h u l ∨
      ∃ w ∈ u, Valid rk u (bump l w) ∧ h (l w) w ≠ h (l w + 1) w ∧ A = stair h u l w ∧
        LeOn u (bump l w) (fun _ => r))
    {x : E × ℝ} (hx : x ∈ openSimplex A) :
    ∃ μ : E → ℝ, (∀ v ∈ u, 0 < μ v) ∧ ∑ v ∈ u, μ v = 1 ∧ ∑ v ∈ u, μ v • v = x.1 ∧
      ((A = pts h u l ∧ Yh h u μ l = x.2) ∨ (∃ w ∈ u, Valid rk u (bump l w) ∧
        A = stair h u l w ∧ Yh h u μ l < x.2 ∧ x.2 < Yh h u μ (bump l w))) := by
  rcases hform with rfl | ⟨w, hw, hlb, hne, rfl, -⟩
  · obtain ⟨μ, h1, h2, h3, h4⟩ := coords_pts hx
    exact ⟨μ, h1, h2, h3, Or.inl ⟨rfl, h4⟩⟩
  · obtain ⟨μ, h1, h2, h3, h4, h5⟩ := coords_stair hmono hw hne hx
    exact ⟨μ, h1, h2, h3, Or.inr ⟨w, hw, hlb, rfl, h4, h5⟩⟩

theorem pt_false (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} (hrk : Set.InjOn rk u)
    {μ : E → ℝ} (hμ : ∀ v ∈ u, 0 < μ v) {l'' l : E → ℕ} {w : E} {y : ℝ}
    (hl'' : Valid rk u l'') (hl : Valid rk u l) (hlb : Valid rk u (bump l w))
    (h1 : Yh h u μ l < y) (h2 : y < Yh h u μ (bump l w)) (h3 : Yh h u μ l'' = y) : False := by
  rcases valid_total hrk hl'' hl with h | h
  · linarith [Yh_le hmono hμ h]
  rcases valid_total hrk hl'' hlb with h' | h'
  · rcases between h h' with he | he
    · rw [Yh_congr he] at h3; linarith
    · rw [Yh_congr he] at h3; linarith
  · linarith [Yh_le hmono hμ h']

theorem stair_eq (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E} (hrk : Set.InjOn rk u)
    {μ : E → ℝ} (hμ : ∀ v ∈ u, 0 < μ v) {l l' : E → ℕ} {w w' : E} {y : ℝ}
    (hl : Valid rk u l) (hlb : Valid rk u (bump l w)) (hl' : Valid rk u l')
    (hl'b : Valid rk u (bump l' w')) (hw : w ∈ u) (hw' : w' ∈ u)
    (h1 : Yh h u μ l < y) (h2 : y < Yh h u μ (bump l w))
    (h1' : Yh h u μ l' < y) (h2' : y < Yh h u μ (bump l' w')) :
    stair h u l w = stair h u l' w' := by
  have n1 : ¬ LeOn u (bump l w) l' := fun hle => by linarith [Yh_le hmono hμ hle]
  have n2 : ¬ LeOn u (bump l' w') l := fun hle => by linarith [Yh_le hmono hμ hle]
  have hl'le : LeOn u l' (bump l w) := (valid_total hrk hlb hl').resolve_left n1
  have hlle : LeOn u l (bump l' w') := (valid_total hrk hl'b hl).resolve_left n2
  have heq : ∀ v ∈ u, l' v = l v := by
    rcases valid_total hrk hl hl' with h | h
    · rcases between h hl'le with he | he
      · exact he
      · exact absurd (fun v hv => (he v hv).ge) n1
    · rcases between h hlle with he | he
      · exact fun v hv => (he v hv).symm
      · exact absurd (fun v hv => (he v hv).ge) n2
  have hww : w = w' := by
    by_contra hne
    rcases valid_total hrk hlb hl'b with h | h
    · exact not_le_bump_bump (fun v hv => (heq v hv).symm) hw hne h
    · exact not_le_bump_bump heq hw' (Ne.symm hne) h
  subst hww
  rw [stair, stair, pts_congr (l := l) (l' := l') (fun v hv => by rw [heq v hv]), heq w hw]

/-- **Distinct faces of the staircase complex have disjoint open simplices.** -/
theorem prism_unique (hrk : ∀ s ∈ L.faces, Set.InjOn rk s) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v)
    {A B : Finset (E × ℝ)} (hA : PFace h L rk r A) (hB : PFace h L rk r B) {x : E × ℝ}
    (hxA : x ∈ openSimplex A) (hxB : x ∈ openSimplex B) : A = B := by
  obtain ⟨u, hu, l, hl, hAf, -⟩ := face_structure hA
  obtain ⟨u', hu', l', hl', hBf, -⟩ := face_structure hB
  obtain ⟨μ, hμ, hμ1, hμx, hA'⟩ := face_coords hmono hAf hxA
  obtain ⟨μ', hμ', hμ1', hμx', hB'⟩ := face_coords hmono hBf hxB
  have huu : u = u' := SimplicialComplex.eq_of_mem_openSimplex hu hu' ⟨μ, hμ, hμ1, hμx⟩
    ⟨μ', hμ', hμ1', hμx'⟩
  subst huu
  have hμμ := (L.indep hu).eq_of_sum_eq_sum_subtype (w₁ := μ') (w₂ := μ) (hμ1'.trans hμ1.symm)
    (hμx'.trans hμx.symm)
  have hY : ∀ m, Yh h u μ' m = Yh h u μ m := fun m =>
    Finset.sum_congr rfl fun v hv => by rw [hμμ v hv]
  simp only [hY] at hB'
  have hrku := hrk u hu
  rcases hA' with ⟨rfl, hyA⟩ | ⟨w, hw, hlb, rfl, h1, h2⟩ <;>
    rcases hB' with ⟨rfl, hyB⟩ | ⟨w', hw', hl'b, rfl, h1', h2'⟩
  · rcases valid_total hrku hl hl' with h | h
    · exact pts_eq_of_Yh_eq hmono hμ h (hyA.trans hyB.symm)
    · exact (pts_eq_of_Yh_eq hmono hμ h (hyB.trans hyA.symm)).symm
  · exact (pt_false hmono hrku hμ hl hl' hl'b h1' h2' hyA).elim
  · exact (pt_false hmono hrku hμ hl' hl hlb h1 h2 hyB).elim
  · exact stair_eq hmono hrku hμ hl hlb hl' hl'b hw hw' h1 h2 h1' h2'

/-- **The staircase complex.** -/
def prism (L : Geometry.SimplicialComplex ℝ E) (rk : E → ℕ) (h : ℕ → E → ℝ) (r : ℕ)
    (hrk : ∀ s ∈ L.faces, Set.InjOn rk s) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) :
    Geometry.SimplicialComplex ℝ (E × ℝ) :=
  ofUnique {A | PFace h L rk r A} (fun _ hA => hA.1)
    (fun _ hA B hBA hBne => by
      obtain ⟨_, s, hs, l, w, hw, hl, hlb, hr, hAs⟩ := hA
      exact ⟨hBne, s, hs, l, w, hw, hl, hlb, hr, hBA.trans hAs⟩)
    (fun A hA => by
      obtain ⟨_, s, hs, l, w, hw, -, -, -, hAs⟩ := hA
      exact (stair_indep hs hw).mono (s := (A : Set (E × ℝ)))
        (t := (stair h s l w : Set (E × ℝ))) (by exact_mod_cast hAs))
    (fun _ hA _ hB _ hxA hxB => prism_unique hrk hmono hA hB hxA hxB)

end SemialgMoments.Families.OMin
