module

public import SemialgMoments.Families.HeightsMono

/-!
# Preliminaries for the vertical map

Triangulation, stage T5o.

* `bc_combo`, `Yb_combo`: barycentric coordinates and PL heights are affine on a simplex.
* `bc_vertex`, `Yb_vertex`: their values at the vertices.
* `hull_stair_sub`: the closed stair simplex lies between the PL heights of its two states.
* `carrier`: the face whose open simplex contains a point; `carrier_spec`, `carrier_sub`,
  `bc_pos_of_openSimplex`.
* `Ah_congr`: the heights depend on the state only through its values on the face.
* `cover_bump`: `bump l w` is the immediate successor of `l` among states.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem bc_combo {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {p q : E}
    (hp : p ∈ convexHull ℝ (↑u : Set E)) (hq : q ∈ convexHull ℝ (↑u : Set E)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {v : E} (hv : v ∈ u) :
    bc u (a • p + b • q) v = a * bc u p v + b * bc u q v := by
  obtain ⟨hp0, hp1, hpx⟩ := bc_spec hp
  obtain ⟨hq0, hq1, hqx⟩ := bc_spec hq
  refine bc_unique hu ⟨fun v hv => add_nonneg (mul_nonneg ha (hp0 v hv)) (mul_nonneg hb (hq0 v hv)),
    ?_, ?_⟩ v hv
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]; linarith
  · simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hpx, hqx]

theorem Yb_combo {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {p q : E}
    (hp : p ∈ convexHull ℝ (↑u : Set E)) (hq : q ∈ convexHull ℝ (↑u : Set E)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : ℕ → E → ℝ) (l : E → ℕ) :
    Yb h u l (a • p + b • q) = a * Yb h u l p + b * Yb h u l q := by
  unfold Yb
  rw [Finset.sum_congr rfl fun v hv => by rw [bc_combo hu hp hq ha hb hab hv],
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem bc_vertex {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {v : E} (hv : v ∈ u)
    {v' : E} (hv' : v' ∈ u) : bc u v v' = if v' = v then 1 else 0 := by
  refine bc_unique hu (μ := fun x => if x = v then 1 else 0) ⟨fun x _ => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩ v' hv'
  · rw [Finset.sum_ite_eq' u v]; simp [hv]
  · simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' u v]; simp [hv]

theorem Yb_vertex {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {v : E} (hv : v ∈ u)
    (h : ℕ → E → ℝ) (l : E → ℕ) : Yb h u l v = h (l v) v := by
  unfold Yb
  rw [Finset.sum_congr rfl fun v' hv' => by rw [bc_vertex hu hv hv']]
  simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' u v]; simp [hv]

theorem mem_convexHull_of_mem {u : Finset E} {v : E} (hv : v ∈ u) :
    v ∈ convexHull ℝ (↑u : Set E) := subset_convexHull ℝ _ (by exact_mod_cast hv)

/-- **The closed stair simplex lies between the PL heights.** -/
theorem hull_stair_sub {h : ℕ → E → ℝ} (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {l : E → ℕ} {w : E} (hw : w ∈ s) :
    convexHull ℝ (↑(stair h s l w) : Set (E × ℝ)) ⊆
      {z | z.1 ∈ convexHull ℝ (↑s : Set E) ∧ Yb h s l z.1 ≤ z.2 ∧
        z.2 ≤ Yb h s (bump l w) z.1} := by
  refine convexHull_min ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, stair, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · refine ⟨mem_convexHull_of_mem hw, ?_, ?_⟩
      · rw [Yb_vertex hs hw]; exact hmono _ _
      · rw [Yb_vertex hs hw, bump_self]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨mem_convexHull_of_mem hv, by rw [Yb_vertex hs hv], ?_⟩
      rw [Yb_vertex hs hv]
      by_cases hvw : v = w
      · subst hvw; rw [bump_self]; exact hmono _ _
      · rw [bump_of_ne _ hvw]
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    obtain ⟨h1, h2, h3⟩ := hz₁
    obtain ⟨k1, k2, k3⟩ := hz₂
    refine ⟨(convex_convexHull ℝ _) h1 k1 ha hb hab, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [Yb_combo hs h1 k1 ha hb hab]; nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [Yb_combo hs h1 k1 ha hb hab]; nlinarith

/-! ## Carriers -/

open Classical in
/-- The face whose open simplex contains `x`. -/
def carrier (L : Geometry.SimplicialComplex ℝ E) (x : E) : Finset E :=
  if h : ∃ u ∈ L.faces, x ∈ openSimplex u then h.choose else ∅

variable {L : Geometry.SimplicialComplex ℝ E}

theorem carrier_spec {x : E} (hx : x ∈ L.space) :
    carrier L x ∈ L.faces ∧ x ∈ openSimplex (carrier L x) := by
  have h : ∃ u ∈ L.faces, x ∈ openSimplex u := by
    rw [SimplicialComplex.space_eq_iUnion_openSimplex, mem_iUnion₂] at hx
    obtain ⟨u, hu, hx⟩ := hx; exact ⟨u, hu, hx⟩
  rw [carrier, dif_pos h]; exact h.choose_spec

theorem carrier_eq {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ openSimplex u) :
    carrier L x = u := by
  have hsp : x ∈ L.space := Geometry.SimplicialComplex.mem_space_iff.2
    ⟨u, hu, openSimplex_subset_convexHull u hx⟩
  obtain ⟨h1, h2⟩ := carrier_spec hsp
  exact SimplicialComplex.eq_of_mem_openSimplex h1 hu h2 hx

theorem carrier_sub {s : Finset E} (hs : s ∈ L.faces) {x : E}
    (hx : x ∈ convexHull ℝ (↑s : Set E)) : carrier L x ⊆ s ∧ carrier L x ∈ L.faces ∧
      x ∈ openSimplex (carrier L x) := by
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hx
  have htf := L.down_closed hs hts htne
  rw [carrier_eq htf hxt]
  exact ⟨hts, htf, hxt⟩

theorem bc_pos_of_openSimplex {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {x : E}
    (hx : x ∈ openSimplex u) : ∀ v ∈ u, 0 < bc u x v := by
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  intro v hv
  rw [bc_unique hu ⟨fun v hv => (hw0 v hv).le, hw1, hwx⟩ v hv]; exact hw0 v hv

/-! ## Dependence on the state -/

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}

theorem Yb_congr {u : Finset E} {l l' : E → ℕ} (hll : ∀ v ∈ u, l v = l' v) (p : E) :
    Yb h u l p = Yb h u l' p := Finset.sum_congr rfl fun v hv => by rw [hll v hv]

theorem Ah_congr (n : ℕ) : ∀ u : Finset E, u.card = n → ∀ l l' : E → ℕ,
    (∀ v ∈ u, l v = l' v) → Ah rk φ Ξ h u l = Ah rk φ Ξ h u l' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hcard l l' hll
  by_cases hne : u.Nonempty
  · have ht := top_mem (rk := rk) hne
    by_cases h0 : l (top rk u) = 0
    · funext p; rw [Ah_zero hne h0, Ah_zero hne (by rw [← hll _ ht]; exact h0)]
    rw [Ah_succ hne h0, Ah_succ hne (by rw [← hll _ ht]; exact h0)]
    have hθ : thet h φ u (top rk u) l = thet h φ u (top rk u) l' := by
      funext p; unfold thet; rw [hll _ ht, Yb_congr hll]
    rw [ih _ (hcard ▸ Finset.card_erase_lt_of_mem ht) _ rfl l l'
      (fun v hv => hll v (Finset.mem_of_mem_erase hv)), hθ, hll _ ht]
  · funext p; simp [Ah, hne]

/-- **`bump l w` covers `l` among states.** -/
theorem cover_bump {u : Finset E} (hd : FlagData φ rk u) {l k : E → ℕ} {w : E} (hw : w ∈ u)
    (hlb : IsState φ rk m u (bump l w)) (hk : IsState φ rk m u k) (hlk : ∀ v ∈ u, l v ≤ k v)
    (hne : ∃ v ∈ u, l v < k v) : ∀ v ∈ u, bump l w v ≤ k v := by
  rcases isState_total hd hlb hk with h1 | h1
  · exact h1
  · intro v hv
    obtain ⟨v₀, hv₀, hlt⟩ := hne
    have hv₀w : v₀ = w := by
      by_contra hc; have := h1 v₀ hv₀; rw [bump_of_ne _ hc] at this; omega
    subst hv₀w
    by_cases hvw : v = v₀
    · subst hvw; have := h1 v hv; rw [bump_self] at this ⊢; omega
    · rw [bump_of_ne _ hvw]; exact hlk v hv

end SemialgMoments.Families.OMin
