module

public import SemialgMoments.Families.Glue

/-!
# Generic staircase complexes

Triangulation, stage T5d. This is the staircase complex of `Prism.lean` with the valid level
functions replaced by any predicate `St u l` that is closed under restriction to subfaces and
totally ordered on each face. The single top level is replaced by a top level `m v` for each
vertex. The intended instance has `St u l` meaning "`l` is a state of the step order of `u`", and
each vertex keeps its own heights. This handles roots of the bottom-graph polynomial that appear
over lower faces.

* `Gen.face_structure`, `Gen.prism_unique`, **`Gen.prism`**.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin.Gen

open SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
variable {h : ℕ → E → ℝ}
variable {L : Geometry.SimplicialComplex ℝ E} {St : Finset E → (E → ℕ) → Prop} {m : E → ℕ}

variable (h) in
/-- The faces of the staircase complex. -/
def PFace (L : Geometry.SimplicialComplex ℝ E) (St : Finset E → (E → ℕ) → Prop) (m : E → ℕ)
    (A : Finset (E × ℝ)) : Prop :=
  A.Nonempty ∧ ∃ s ∈ L.faces, ∃ l w, w ∈ s ∧ St s l ∧ St s (bump l w) ∧
    (∀ v ∈ s, bump l w v ≤ m v) ∧ A ⊆ stair h s l w


/-- **The structure of a face.** -/
theorem face_structure (hres : ∀ (s u : Finset E) (l : E → ℕ), St s l → u ⊆ s → St u l)
    {A : Finset (E × ℝ)} (hA : PFace h L St m A) :
    ∃ u ∈ L.faces, ∃ l : E → ℕ, St u l ∧ (A = pts h u l ∨
      ∃ w ∈ u, St u (bump l w) ∧ h (l w) w ≠ h (l w + 1) w ∧ A = stair h u l w ∧
        LeOn u (bump l w) m) ∧ LeOn u l m := by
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
  · refine ⟨l, hres _ _ _ hl hus, Or.inr ⟨w, hinu _ hT.1, hres _ _ _ hlb hus, hT.2.2, ?_,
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
    have hl' : St u l' := by
      by_cases hup : up ∈ A
      · simp only [l', ite_eq_left hup]; exact hres _ _ _ hlb hus
      · simp only [l', ite_eq_right hup]; exact hres _ _ _ hl hus
    have hl'r : LeOn u l' m := fun v hv => by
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


theorem face_coords (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {A : Finset (E × ℝ)} {u : Finset E}
    {l : E → ℕ} (hform : A = pts h u l ∨
      ∃ w ∈ u, St u (bump l w) ∧ h (l w) w ≠ h (l w + 1) w ∧ A = stair h u l w ∧
        LeOn u (bump l w) m)
    {x : E × ℝ} (hx : x ∈ openSimplex A) :
    ∃ μ : E → ℝ, (∀ v ∈ u, 0 < μ v) ∧ ∑ v ∈ u, μ v = 1 ∧ ∑ v ∈ u, μ v • v = x.1 ∧
      ((A = pts h u l ∧ Yh h u μ l = x.2) ∨ (∃ w ∈ u, St u (bump l w) ∧
        A = stair h u l w ∧ Yh h u μ l < x.2 ∧ x.2 < Yh h u μ (bump l w))) := by
  rcases hform with rfl | ⟨w, hw, hlb, hne, rfl, -⟩
  · obtain ⟨μ, h1, h2, h3, h4⟩ := coords_pts hx
    exact ⟨μ, h1, h2, h3, Or.inl ⟨rfl, h4⟩⟩
  · obtain ⟨μ, h1, h2, h3, h4, h5⟩ := coords_stair hmono hw hne hx
    exact ⟨μ, h1, h2, h3, Or.inr ⟨w, hw, hlb, rfl, h4, h5⟩⟩

theorem pt_false (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E}
    (htot : ∀ l l', St u l → St u l' → LeOn u l l' ∨ LeOn u l' l)
    {μ : E → ℝ} (hμ : ∀ v ∈ u, 0 < μ v) {l'' l : E → ℕ} {w : E} {y : ℝ}
    (hl'' : St u l'') (hl : St u l) (hlb : St u (bump l w))
    (h1 : Yh h u μ l < y) (h2 : y < Yh h u μ (bump l w)) (h3 : Yh h u μ l'' = y) : False := by
  rcases htot _ _ hl'' hl with h | h
  · linarith [Yh_le hmono hμ h]
  rcases htot _ _ hl'' hlb with h' | h'
  · rcases between h h' with he | he
    · rw [Yh_congr he] at h3; linarith
    · rw [Yh_congr he] at h3; linarith
  · linarith [Yh_le hmono hμ h']

theorem stair_eq (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {u : Finset E}
    (htot : ∀ l l', St u l → St u l' → LeOn u l l' ∨ LeOn u l' l)
    {μ : E → ℝ} (hμ : ∀ v ∈ u, 0 < μ v) {l l' : E → ℕ} {w w' : E} {y : ℝ}
    (hl : St u l) (hlb : St u (bump l w)) (hl' : St u l')
    (hl'b : St u (bump l' w')) (hw : w ∈ u) (hw' : w' ∈ u)
    (h1 : Yh h u μ l < y) (h2 : y < Yh h u μ (bump l w))
    (h1' : Yh h u μ l' < y) (h2' : y < Yh h u μ (bump l' w')) :
    stair h u l w = stair h u l' w' := by
  have n1 : ¬ LeOn u (bump l w) l' := fun hle => by linarith [Yh_le hmono hμ hle]
  have n2 : ¬ LeOn u (bump l' w') l := fun hle => by linarith [Yh_le hmono hμ hle]
  have hl'le : LeOn u l' (bump l w) := (htot _ _ hlb hl').resolve_left n1
  have hlle : LeOn u l (bump l' w') := (htot _ _ hl'b hl).resolve_left n2
  have heq : ∀ v ∈ u, l' v = l v := by
    rcases htot _ _ hl hl' with h | h
    · rcases between h hl'le with he | he
      · exact he
      · exact absurd (fun v hv => (he v hv).ge) n1
    · rcases between h hlle with he | he
      · exact fun v hv => (he v hv).symm
      · exact absurd (fun v hv => (he v hv).ge) n2
  have hww : w = w' := by
    by_contra hne
    rcases htot _ _ hlb hl'b with h | h
    · exact not_le_bump_bump (fun v hv => (heq v hv).symm) hw hne h
    · exact not_le_bump_bump heq hw' (Ne.symm hne) h
  subst hww
  rw [stair, stair, pts_congr (l := l) (l' := l') (fun v hv => by rw [heq v hv]), heq w hw]

/-- **Distinct faces of the staircase complex have disjoint open simplices.** -/
theorem prism_unique (hres : ∀ (s u : Finset E) (l : E → ℕ), St s l → u ⊆ s → St u l)
    (htot : ∀ u ∈ L.faces, ∀ l l', St u l → St u l' → LeOn u l l' ∨ LeOn u l' l)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v)
    {A B : Finset (E × ℝ)} (hA : PFace h L St m A) (hB : PFace h L St m B) {x : E × ℝ}
    (hxA : x ∈ openSimplex A) (hxB : x ∈ openSimplex B) : A = B := by
  obtain ⟨u, hu, l, hl, hAf, -⟩ := face_structure hres hA
  obtain ⟨u', hu', l', hl', hBf, -⟩ := face_structure hres hB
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
  rcases hA' with ⟨rfl, hyA⟩ | ⟨w, hw, hlb, rfl, h1, h2⟩ <;>
    rcases hB' with ⟨rfl, hyB⟩ | ⟨w', hw', hl'b, rfl, h1', h2'⟩
  · rcases htot u hu _ _ hl hl' with h | h
    · exact pts_eq_of_Yh_eq hmono hμ h (hyA.trans hyB.symm)
    · exact (pts_eq_of_Yh_eq hmono hμ h (hyB.trans hyA.symm)).symm
  · exact (pt_false hmono (htot u hu) hμ hl hl' hl'b h1' h2' hyA).elim
  · exact (pt_false hmono (htot u hu) hμ hl' hl hlb h1 h2 hyB).elim
  · exact stair_eq hmono (htot u hu) hμ hl hlb hl' hl'b hw hw' h1 h2 h1' h2'

/-- **The staircase complex.** -/
def prism (L : Geometry.SimplicialComplex ℝ E) (St : Finset E → (E → ℕ) → Prop) (h : ℕ → E → ℝ)
    (m : E → ℕ) (hres : ∀ (s u : Finset E) (l : E → ℕ), St s l → u ⊆ s → St u l)
    (htot : ∀ u ∈ L.faces, ∀ l l', St u l → St u l' → LeOn u l l' ∨ LeOn u l' l)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) :
    Geometry.SimplicialComplex ℝ (E × ℝ) :=
  ofUnique {A | PFace h L St m A} (fun _ hA => hA.1)
    (fun _ hA B hBA hBne => by
      obtain ⟨_, s, hs, l, w, hw, hl, hlb, hr, hAs⟩ := hA
      exact ⟨hBne, s, hs, l, w, hw, hl, hlb, hr, hBA.trans hAs⟩)
    (fun A hA => by
      obtain ⟨_, s, hs, l, w, hw, -, -, -, hAs⟩ := hA
      exact (stair_indep hs hw).mono (s := (A : Set (E × ℝ)))
        (t := (stair h s l w : Set (E × ℝ))) (by exact_mod_cast hAs))
    (fun _ hA _ hB _ hxA hxB => prism_unique hres htot hmono hA hB hxA hxB)


end SemialgMoments.Families.OMin.Gen
