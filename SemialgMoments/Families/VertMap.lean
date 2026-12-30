module

public import SemialgMoments.Families.VertPre

/-!
# The vertical map

Triangulation, stage T5p. Over a flag simplex `u`, the vertical map sends the PL height
`Yb h u l` of a state to the actual height `Ah u l` and interpolates linearly in between.

* `vf u l w x y`: the interpolation between the states `l` and `bump l w`;
* `vf_at_state`, `vf_unique`: on an open simplex its value does not depend on the bracketing pair;
* `exists_pair`: every height between the bottom and the top state is bracketed;
* `V L ... x y`: the vertical map, computed over the carrier of `x`;
* **`V_eq_vf`**: on a closed stair simplex, `V` is given by that simplex's interpolation.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The interpolation between the states `l` and `bump l w`. -/
def vf (rk : E → ℕ) (φ : E → E → ℕ → ℕ) (Ξ : E → ℕ → E → ℝ) (h : ℕ → E → ℝ) (u : Finset E)
    (l : E → ℕ) (w : E) (x : E) (y : ℝ) : ℝ :=
  Ah rk φ Ξ h u l x + (y - Yb h u l x) / (Yb h u (bump l w) x - Yb h u l x) *
    (Ah rk φ Ξ h u (bump l w) x - Ah rk φ Ξ h u l x)

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem bump_eq_on {u : Finset E} {w : E} (hw : w ∉ u) (l : E → ℕ) :
    ∀ v ∈ u, bump l w v = l v := fun v hv => bump_of_ne _ fun he => hw (he ▸ hv)

section open_simplex
variable (hh : ∀ v, StrictMono fun c => h c v) {u : Finset E} (hu : u ∈ L.faces) {x : E}
  (hx : x ∈ openSimplex u)
include hh hu hx

theorem Yb_strict {l k : E → ℕ} (hlk : ∀ v ∈ u, l v ≤ k v) (hne : ∃ v ∈ u, l v < k v) :
    Yb h u l x < Yb h u k x := by
  obtain ⟨v, hv, hlt⟩ := hne
  exact Yb_lt (openSimplex_subset_convexHull u hx) hh hlk hv hlt
    (bc_pos_of_openSimplex (L.indep hu) hx v hv)

theorem eq_of_Yb_eq {l k : E → ℕ} (hlk : ∀ v ∈ u, l v ≤ k v) (heq : Yb h u k x ≤ Yb h u l x) :
    ∀ v ∈ u, l v = k v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hne⟩ := hcon
  exact absurd heq (not_le.2 (Yb_strict hh hu hx hlk ⟨v, hv, lt_of_le_of_ne (hlk v hv) hne⟩))

theorem Yb_bump_pos {l : E → ℕ} {w : E} (hw : w ∈ u) :
    0 < Yb h u (bump l w) x - Yb h u l x := by
  refine sub_pos.2 (Yb_strict hh hu hx (fun v _ => ?_) ⟨w, hw, by rw [bump_self]; omega⟩)
  by_cases hvw : v = w
  · subst hvw; rw [bump_self]; omega
  · rw [bump_of_ne _ hvw]

theorem bump_ge {l : E → ℕ} (w : E) : ∀ v ∈ u, l v ≤ bump l w v := fun v _ => by
  by_cases hvw : v = w
  · subst hvw; rw [bump_self]; omega
  · rw [bump_of_ne _ hvw]

/-- At the PL height of a state, the interpolation gives that state's height. -/
theorem vf_at_state (hR : RootData L rk m φ Ξ) {k : E → ℕ} {w' : E} (hw' : w' ∈ u)
    (hk : IsState φ rk m u k) (hkb : IsState φ rk m u (bump k w')) {l : E → ℕ}
    (hl : IsState φ rk m u l) (h1 : Yb h u k x ≤ Yb h u l x) (h2 : Yb h u l x ≤ Yb h u (bump k w') x) :
    vf rk φ Ξ h u k w' x (Yb h u l x) = Ah rk φ Ξ h u l x := by
  have hd := hR.fd u hu
  have hpos := Yb_bump_pos hh hu hx (l := k) hw'
  rcases isState_total hd hl hk with hlk | hkl
  · have heq := eq_of_Yb_eq hh hu hx hlk h1
    rw [vf, Yb_congr heq, sub_self, zero_div, zero_mul, add_zero, Ah_congr _ u rfl l k heq]
  · by_cases hall : ∀ v ∈ u, k v = l v
    · rw [vf, Yb_congr hall, sub_self, zero_div, zero_mul, add_zero, Ah_congr _ u rfl k l hall]
    · push Not at hall
      obtain ⟨v, hv, hne⟩ := hall
      have hcov := cover_bump hd hw' hkb hl hkl ⟨v, hv, lt_of_le_of_ne (hkl v hv) hne⟩
      have heq := eq_of_Yb_eq hh hu hx hcov h2
      rw [vf, ← Yb_congr heq, div_self hpos.ne', one_mul, add_sub_cancel,
        Ah_congr _ u rfl _ _ heq]

/-- **The interpolation does not depend on the bracketing pair.** -/
theorem vf_unique (hR : RootData L rk m φ Ξ) {l k : E → ℕ} {w w' : E} (hw : w ∈ u) (hw' : w' ∈ u)
    (hl : IsState φ rk m u l) (hlb : IsState φ rk m u (bump l w))
    (hk : IsState φ rk m u k) (hkb : IsState φ rk m u (bump k w')) {y : ℝ}
    (hy1 : Yb h u l x ≤ y) (hy2 : y ≤ Yb h u (bump l w) x)
    (hy3 : Yb h u k x ≤ y) (hy4 : y ≤ Yb h u (bump k w') x) :
    vf rk φ Ξ h u l w x y = vf rk φ Ξ h u k w' x y := by
  have hd := hR.fd u hu
  -- the symmetric core
  have core : ∀ (l k : E → ℕ) (w w' : E), w ∈ u → w' ∈ u → IsState φ rk m u l →
      IsState φ rk m u (bump l w) → IsState φ rk m u k → IsState φ rk m u (bump k w') →
      (∀ v ∈ u, l v ≤ k v) → Yb h u l x ≤ y → y ≤ Yb h u (bump l w) x → Yb h u k x ≤ y →
      y ≤ Yb h u (bump k w') x → vf rk φ Ξ h u l w x y = vf rk φ Ξ h u k w' x y := by
    intro l k w w' hw hw' hl hlb hk hkb hlk hy1 hy2 hy3 hy4
    by_cases hall : ∀ v ∈ u, l v = k v
    · -- the same lower state: the upper states agree
      have e1 := cover_bump hd hw hlb hkb (fun v hv => (hall v hv).trans_le (bump_ge hh hu hx w' v hv))
        ⟨w', hw', by rw [hall w' hw', bump_self]; omega⟩
      have e2 := cover_bump hd hw' hkb hlb (fun v hv => (hall v hv).symm.trans_le (bump_ge hh hu hx w v hv))
        ⟨w, hw, by rw [← hall w hw, bump_self]; omega⟩
      have hup : ∀ v ∈ u, bump l w v = bump k w' v := fun v hv => le_antisymm (e1 v hv) (e2 v hv)
      simp only [vf, Yb_congr hall, Yb_congr hup, Ah_congr _ u rfl l k hall,
        Ah_congr _ u rfl _ _ hup]
    · push Not at hall
      obtain ⟨v, hv, hne⟩ := hall
      have hcov := cover_bump hd hw hlb hk hlk ⟨v, hv, lt_of_le_of_ne (hlk v hv) hne⟩
      have hY := Yb_le (openSimplex_subset_convexHull u hx) (fun v => (hh v).monotone) hcov
      have hyk : y = Yb h u k x := le_antisymm (hy2.trans hY) hy3
      have hyl : y = Yb h u (bump l w) x := le_antisymm hy2 (hY.trans hy3)
      have heq := eq_of_Yb_eq hh hu hx hcov (by rw [← hyk, ← hyl])
      rw [hyk, vf_at_state hh hu hx hR hw' hk hkb hk le_rfl (by rw [← hyk]; exact hy4),
        ← Yb_congr heq x,
        vf_at_state hh hu hx hR hw hl hlb hlb (by rw [Yb_congr heq x, ← hyk]; exact hy1) le_rfl,
        Ah_congr _ u rfl _ _ heq]
  rcases isState_total hd hl hk with h1 | h1
  · exact core l k w w' hw hw' hl hlb hk hkb h1 hy1 hy2 hy3 hy4
  · exact (core k l w' w hw' hw hk hkb hl hlb h1 hy3 hy4 hy1 hy2).symm

end open_simplex

/-- **Every height between the bottom and the top state is bracketed.** -/
theorem exists_pair (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ convexHull ℝ (↑u : Set E)) {y : ℝ} :
    ∀ N : ℕ, ∀ l : E → ℕ, ∑ v ∈ u, (m v - l v) = N → IsState φ rk m u l →
      (∃ v ∈ u, l v < m v) → Yb h u l x ≤ y → y ≤ Yb h u m x →
      ∃ k w, w ∈ u ∧ IsState φ rk m u k ∧ IsState φ rk m u (bump k w) ∧
        Yb h u k x ≤ y ∧ y ≤ Yb h u (bump k w) x := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l hN hl hex hy0 hy1
  obtain ⟨w, hw, hwlt, hlb⟩ := exists_bump (hR.fd u hu) hl hex
  by_cases hy : y ≤ Yb h u (bump l w) x
  · exact ⟨l, w, hw, hl, hlb, hy0, hy⟩
  · push Not at hy
    by_cases hex' : ∃ v ∈ u, bump l w v < m v
    · refine ih (∑ v ∈ u, (m v - bump l w v)) ?_ (bump l w) rfl hlb hex' hy.le hy1
      rw [← hN]
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨w, hw, by rw [bump_self]; omega⟩
      by_cases hvw : v = w
      · subst hvw; rw [bump_self]; omega
      · rw [bump_of_ne _ hvw]
    · push Not at hex'
      have heq : ∀ v ∈ u, bump l w v = m v := fun v hv => le_antisymm (hlb.1 v hv) (hex' v hv)
      rw [Yb_congr heq] at hy
      exact absurd hy1 (not_le.2 hy)

open Classical in
/-- **The vertical map**, computed over the carrier. -/
def V (L : Geometry.SimplicialComplex ℝ E) (rk : E → ℕ) (φ : E → E → ℕ → ℕ)
    (Ξ : E → ℕ → E → ℝ) (h : ℕ → E → ℝ) (m : E → ℕ) (x : E) (y : ℝ) : ℝ :=
  if hp : ∃ l w, w ∈ carrier L x ∧ IsState φ rk m (carrier L x) l ∧
      IsState φ rk m (carrier L x) (bump l w) ∧ Yb h (carrier L x) l x ≤ y ∧
      y ≤ Yb h (carrier L x) (bump l w) x
  then vf rk φ Ξ h (carrier L x) hp.choose hp.choose_spec.choose x y else 0

theorem V_eq_carrier (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ openSimplex u) {l : E → ℕ} {w : E}
    (hw : w ∈ u) (hl : IsState φ rk m u l) (hlb : IsState φ rk m u (bump l w)) {y : ℝ}
    (hy1 : Yb h u l x ≤ y) (hy2 : y ≤ Yb h u (bump l w) x) :
    V L rk φ Ξ h m x y = vf rk φ Ξ h u l w x y := by
  have hc := carrier_eq hu hx
  have hp : ∃ l w, w ∈ carrier L x ∧ IsState φ rk m (carrier L x) l ∧
      IsState φ rk m (carrier L x) (bump l w) ∧ Yb h (carrier L x) l x ≤ y ∧
      y ≤ Yb h (carrier L x) (bump l w) x := ⟨l, w, by rw [hc]; exact ⟨hw, hl, hlb, hy1, hy2⟩⟩
  rw [V, dif_pos hp]
  obtain ⟨hw', hk, hkb, hy3, hy4⟩ := hp.choose_spec.choose_spec
  have key : ∀ k w', w' ∈ carrier L x → IsState φ rk m (carrier L x) k →
      IsState φ rk m (carrier L x) (bump k w') → Yb h (carrier L x) k x ≤ y →
      y ≤ Yb h (carrier L x) (bump k w') x →
      vf rk φ Ξ h (carrier L x) k w' x y = vf rk φ Ξ h u l w x y := by
    rw [hc]
    intro k w' hw' hk hkb hy3 hy4
    exact vf_unique hh hu hx hR hw' hw hk hkb hl hlb hy3 hy4 hy1 hy2
  exact key _ _ hw' hk hkb hy3 hy4

/-- **On a closed stair simplex, `V` is that simplex's interpolation.** -/
theorem V_eq_vf (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (hm : ∀ v, 0 < m v)
    {s : Finset E} (hs : s ∈ L.faces) {l : E → ℕ} {w : E} (hw : w ∈ s)
    (hl : IsState φ rk m s l) (hlb : IsState φ rk m s (bump l w)) {z : E × ℝ}
    (hz : z ∈ convexHull ℝ (↑(stair h s l w) : Set (E × ℝ))) :
    V L rk φ Ξ h m z.1 z.2 = vf rk φ Ξ h s l w z.1 z.2 := by
  have hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v := fun ℓ v => (hh v).monotone (Nat.le_succ ℓ)
  have hmono' := fun v => (hh v).monotone
  have hindep := L.indep hs
  obtain ⟨hx, hy1, hy2⟩ := hull_stair_sub hmono hindep hw hz
  obtain ⟨hus, huf, hxu⟩ := carrier_sub hs hx
  have hxu' := openSimplex_subset_convexHull _ hxu
  have hune := L.nonempty_of_mem_faces huf
  have hY : ∀ k, Yb h s k z.1 = Yb h (carrier L z.1) k z.1 :=
    fun k => Yb_sub hindep hus hxu' h k
  have hA : ∀ k, IsState φ rk m s k →
      Ah rk φ Ξ h s k z.1 = Ah rk φ Ξ h (carrier L z.1) k z.1 :=
    fun k hk => Ah_face hR hh hφ0 _ s hs rfl k hk _ hus hune z.1 hxu'
  simp only [hY] at hy1 hy2
  by_cases hwu : w ∈ carrier L z.1
  · rw [V_eq_carrier hR hh huf hxu hwu (hl.mono hus) (hlb.mono hus) hy1 hy2]
    simp only [vf, hY, hA l hl, hA _ hlb]
  · have hYe : Yb h (carrier L z.1) (bump l w) z.1 = Yb h (carrier L z.1) l z.1 :=
      Yb_congr (bump_eq_on hwu l) _
    have hyeq : z.2 = Yb h (carrier L z.1) l z.1 := le_antisymm (hYe ▸ hy2) hy1
    have hvf : vf rk φ Ξ h s l w z.1 z.2 = Ah rk φ Ξ h (carrier L z.1) l z.1 := by
      simp only [vf, hY, hYe, sub_self, div_zero, zero_mul, add_zero, hA l hl]
    rw [hvf]
    have hlm : ∀ v ∈ carrier L z.1, l v ≤ m v := fun v hv => (hl.mono hus).1 v hv
    obtain ⟨k, w', hw', hk, hkb, hy3, hy4⟩ := exists_pair hR hh huf hxu' _ (fun _ => 0) rfl
      (isState_zero _) ⟨hune.choose, hune.choose_spec, hm _⟩
      ((Yb_le hxu' hmono' fun v _ => Nat.zero_le (l v)).trans hyeq.ge)
      (hyeq.le.trans (Yb_le hxu' hmono' hlm))
    rw [V_eq_carrier hR hh huf hxu hw' hk hkb hy3 hy4, hyeq]
    exact vf_at_state hh huf hxu hR hw' hk hkb (hl.mono hus) (by rw [← hyeq]; exact hy3)
      (by rw [← hyeq]; exact hy4)

end SemialgMoments.Families.OMin
