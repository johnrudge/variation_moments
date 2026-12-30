module

public import SemialgMoments.Families.VertCont

/-!
# Injectivity of the vertical map

Triangulation, stage T5r.

* `le_bump_cases`: a level function between `l` and `bump l w` is one of them.
* `vf_strict`, `vf_at_lo`, `vf_at_hi`: the interpolation of a pair is strictly increasing.
* `vf_pair_strict`: interpolations of two bracketing pairs are ordered like their heights.
* **`V_strictMono`**: over an open simplex, `V x` is strictly increasing on the band between the
  bottom and top PL heights.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Filter

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem le_bump_cases {u : Finset E} {l k : E → ℕ} {w : E} (h1 : ∀ v ∈ u, l v ≤ k v)
    (h2 : ∀ v ∈ u, k v ≤ bump l w v) :
    (∀ v ∈ u, k v = l v) ∨ (∀ v ∈ u, k v = bump l w v) := by
  have hoff : ∀ v ∈ u, v ≠ w → k v = l v := fun v hv hvw => by
    have := h2 v hv; rw [bump_of_ne _ hvw] at this; exact le_antisymm this (h1 v hv)
  by_cases hw : w ∈ u
  · have a1 := h1 w hw
    have a2 := h2 w hw
    rw [bump_self] at a2
    rcases Nat.lt_or_ge (k w) (l w + 1) with hlt | hge
    · left; intro v hv
      by_cases hvw : v = w
      · subst hvw; omega
      · exact hoff v hv hvw
    · right; intro v hv
      by_cases hvw : v = w
      · subst hvw; rw [bump_self]; omega
      · rw [bump_of_ne _ hvw]; exact hoff v hv hvw
  · left; exact fun v hv => hoff v hv fun he => hw (he ▸ hv)

section open_simplex
variable (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
  (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0)
  {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ openSimplex u)
include hR hh hφ0 hu hx

theorem Ah_strict {l k : E → ℕ} (hl : IsState φ rk m u l) (hk : IsState φ rk m u k)
    (hlk : ∀ v ∈ u, l v ≤ k v) (hne : ∃ v ∈ u, l v < k v) :
    Ah rk φ Ξ h u l x < Ah rk φ Ξ h u k x :=
  (Ah_mono hR hh hφ0 _ u hu rfl l k hl hk hlk x (openSimplex_subset_convexHull u hx)).2
    (bc_pos_of_openSimplex (L.indep hu) hx) hne

theorem Ah_le {l k : E → ℕ} (hl : IsState φ rk m u l) (hk : IsState φ rk m u k)
    (hlk : ∀ v ∈ u, l v ≤ k v) : Ah rk φ Ξ h u l x ≤ Ah rk φ Ξ h u k x :=
  (Ah_mono hR hh hφ0 _ u hu rfl l k hl hk hlk x (openSimplex_subset_convexHull u hx)).1

omit hR hφ0 in
theorem vf_at_lo (l : E → ℕ) (w : E) :
    vf rk φ Ξ h u l w x (Yb h u l x) = Ah rk φ Ξ h u l x := by
  rw [vf, sub_self, zero_div, zero_mul, add_zero]

omit hR hφ0 in
theorem vf_at_hi {l : E → ℕ} {w : E} (hw : w ∈ u) :
    vf rk φ Ξ h u l w x (Yb h u (bump l w) x) = Ah rk φ Ξ h u (bump l w) x := by
  rw [vf, div_self (Yb_bump_pos hh hu hx hw).ne', one_mul, add_sub_cancel]

theorem vf_strict {l : E → ℕ} {w : E} (hw : w ∈ u) (hl : IsState φ rk m u l)
    (hlb : IsState φ rk m u (bump l w)) {y y' : ℝ} (hyy : y < y') :
    vf rk φ Ξ h u l w x y < vf rk φ Ξ h u l w x y' := by
  have hd := Yb_bump_pos hh hu hx (l := l) hw
  have hD := sub_pos.2 (Ah_strict hR hh hφ0 hu hx hl hlb (bump_ge hh hu hx w)
    ⟨w, hw, by rw [bump_self]; omega⟩)
  unfold vf
  have := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (sub_lt_sub_right hyy
    (Yb h u l x)) hd) hD
  linarith

theorem vf_ge_lo {l : E → ℕ} {w : E} (hw : w ∈ u) (hl : IsState φ rk m u l)
    (hlb : IsState φ rk m u (bump l w)) {y : ℝ} (hy : Yb h u l x ≤ y) :
    Ah rk φ Ξ h u l x ≤ vf rk φ Ξ h u l w x y := by
  rcases eq_or_lt_of_le hy with he | hlt
  · rw [← he, vf_at_lo hh hu hx]
  · rw [← vf_at_lo hh hu hx l w]; exact (vf_strict hR hh hφ0 hu hx hw hl hlb hlt).le

theorem vf_le_hi {l : E → ℕ} {w : E} (hw : w ∈ u) (hl : IsState φ rk m u l)
    (hlb : IsState φ rk m u (bump l w)) {y : ℝ} (hy : y ≤ Yb h u (bump l w) x) :
    vf rk φ Ξ h u l w x y ≤ Ah rk φ Ξ h u (bump l w) x := by
  rcases eq_or_lt_of_le hy with he | hlt
  · rw [he, vf_at_hi hh hu hx hw]
  · rw [← vf_at_hi hh hu hx hw]; exact (vf_strict hR hh hφ0 hu hx hw hl hlb hlt).le

/-- **Interpolations of two bracketing pairs are ordered like the heights.** -/
theorem vf_pair_strict {l k : E → ℕ} {w w' : E} (hw : w ∈ u) (hw' : w' ∈ u)
    (hl : IsState φ rk m u l) (hlb : IsState φ rk m u (bump l w))
    (hk : IsState φ rk m u k) (hkb : IsState φ rk m u (bump k w')) {y y' : ℝ}
    (hy1 : Yb h u l x ≤ y) (hy2 : y ≤ Yb h u (bump l w) x)
    (hy3 : Yb h u k x ≤ y') (hy4 : y' ≤ Yb h u (bump k w') x) (hyy : y < y') :
    vf rk φ Ξ h u l w x y < vf rk φ Ξ h u k w' x y' := by
  have hd := hR.fd u hu
  have hmono' := fun v => (hh v).monotone
  have hxc := openSimplex_subset_convexHull u hx
  by_cases hle : ∀ v ∈ u, bump l w v ≤ k v
  · -- (a) the upper state of the first pair lies below the second pair
    have hA := Ah_le hR hh hφ0 hu hx hlb hk hle
    rcases eq_or_lt_of_le hy2 with heq | hlt
    · rw [heq, vf_at_hi hh hu hx hw]
      rcases eq_or_lt_of_le hy3 with heq' | hlt'
      · rw [← heq', vf_at_lo hh hu hx]
        have hne : ∃ v ∈ u, bump l w v < k v := by
          by_contra hcon
          push Not at hcon
          have hall : ∀ v ∈ u, bump l w v = k v := fun v hv => le_antisymm (hle v hv) (hcon v hv)
          rw [Yb_congr hall] at heq; linarith
        exact Ah_strict hR hh hφ0 hu hx hlb hk hle hne
      · exact hA.trans_lt (by rw [← vf_at_lo hh hu hx k w']; exact vf_strict hR hh hφ0 hu hx hw' hk hkb hlt')
    · have h1 : vf rk φ Ξ h u l w x y < Ah rk φ Ξ h u (bump l w) x := by
        rw [← vf_at_hi hh hu hx hw]; exact vf_strict hR hh hφ0 hu hx hw hl hlb hlt
      exact h1.trans_le (hA.trans (vf_ge_lo hR hh hφ0 hu hx hw' hk hkb hy3))
  · -- (b) then the two lower states coincide
    have hkl' : ∀ v ∈ u, k v ≤ bump l w v := by
      rcases isState_total hd hlb hk with h1 | h1
      · exact absurd h1 hle
      · exact h1
    have hkl : ∀ v ∈ u, k v = l v := by
      rcases isState_total hd hl hk with h1 | h1
      · rcases le_bump_cases h1 hkl' with h2 | h2
        · exact h2
        · exact absurd (fun v hv => (h2 v hv).symm.le) hle
      · by_contra hcon
        push Not at hcon
        obtain ⟨v, hv, hne⟩ := hcon
        have hcov := cover_bump hd hw' hkb hl h1 ⟨v, hv, lt_of_le_of_ne (h1 v hv) hne⟩
        have := Yb_le hxc hmono' hcov
        linarith
    -- the upper state of the second pair lies below that of the first
    have hcov := cover_bump hd hw' hkb hlb (fun v hv => (hkl v hv).trans_le (bump_ge hh hu hx w v hv))
      ⟨w, hw, by rw [hkl w hw, bump_self]; omega⟩
    have hy4' : y' ≤ Yb h u (bump l w) x := hy4.trans (Yb_le hxc hmono' hcov)
    rw [vf_unique hh hu hx hR hw' hw hk hkb hl hlb hy3 hy4 (hy1.trans hyy.le) hy4']
    exact vf_strict hR hh hφ0 hu hx hw hl hlb hyy

/-- **The vertical map is strictly increasing over an open simplex.** -/
theorem V_strictMono (hm : ∀ v, 0 < m v) {y y' : ℝ}
    (hy0 : Yb h u (fun _ => 0) x ≤ y) (hyy : y < y') (hy1 : y' ≤ Yb h u m x) :
    V L rk φ Ξ h m x y < V L rk φ Ξ h m x y' := by
  have hxc := openSimplex_subset_convexHull u hx
  have hne := L.nonempty_of_mem_faces hu
  have hex : ∃ v ∈ u, (fun _ => 0) v < m v := ⟨hne.choose, hne.choose_spec, hm _⟩
  obtain ⟨l, w, hw, hl, hlb, h1, h2⟩ := exists_pair hR hh hu hxc _ (fun _ => 0) rfl
    (isState_zero u) hex hy0 (hyy.le.trans hy1)
  obtain ⟨k, w', hw', hk, hkb, h3, h4⟩ := exists_pair hR hh hu hxc _ (fun _ => 0) rfl
    (isState_zero u) hex (hy0.trans hyy.le) hy1
  rw [V_eq_carrier hR hh hu hx hw hl hlb h1 h2, V_eq_carrier hR hh hu hx hw' hk hkb h3 h4]
  exact vf_pair_strict hR hh hφ0 hu hx hw hw' hl hlb hk hkb h1 h2 h3 h4 hyy

end open_simplex

end SemialgMoments.Families.OMin
