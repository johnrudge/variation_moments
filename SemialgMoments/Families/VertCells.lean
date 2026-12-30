module

public import SemialgMoments.Families.VertHomeo

/-!
# Cells of the vertical homeomorphism

Triangulation, stage T5t. Every open simplex of the staircase complex is carried by `Ψ` into a
single cell over an open simplex `u` of `L`: either the graph of a branch `Ξ t c` or the open band
between `Ξ t (c - 1)` and `Ξ t c` (`t = top rk u`).

* `fill_lt_hi`: strict upper bound for the filling;
* `Ah_cell`: the heights of a state over an open simplex are a branch or lie strictly in a band;
* **`vmap_cell`**: the image of an open simplex of the staircase complex lies in one cell.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Filter

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem fill_lt_hi {X : Type*} [TopologicalSpace X] {D F : Set X} {s : X → ℝ} {r : X → X}
    {lo hi : X → ℝ} (hd : FillData D F s r lo hi) {B θ : X → ℝ}
    (hBb : ∀ p ∈ F, lo p ≤ B p ∧ B p ≤ hi p) {p : X} (hp : p ∈ D) (hpos : 0 < s p)
    (hθ : θ p < 1) : fill s r lo hi B θ p < hi p := by
  have hg := sub_pos.2 (hd.lt p hp hpos)
  obtain ⟨-, hs1⟩ := hd.s01 p hp
  unfold fill
  by_cases hs : s p = 1
  · rw [hs]; simp only [sub_self, zero_mul, add_zero]; nlinarith
  · obtain ⟨-, hTm, hmg, -⟩ := fill_T hd hBb hp hs
    set mm := min (hi p - lo p) (hi (r p) - lo (r p))
    have h1 : 0 < hi p - lo p - (1 - s p) * mm := by nlinarith
    have := mul_lt_mul_of_pos_left hθ h1
    have := mul_le_mul_of_nonneg_left hTm (sub_nonneg.2 hs1)
    nlinarith

/-- The graph cell of a branch over an open simplex. -/
def graphCell (rk : E → ℕ) (Ξ : E → ℕ → E → ℝ) (u : Finset E) (c : ℕ) : Set (E × ℝ) :=
  {z | z.1 ∈ openSimplex u ∧ z.2 = Ξ (top rk u) c z.1}

/-- The open band between two consecutive branches over an open simplex. -/
def bandCell (rk : E → ℕ) (Ξ : E → ℕ → E → ℝ) (u : Finset E) (c : ℕ) : Set (E × ℝ) :=
  {z | z.1 ∈ openSimplex u ∧ Ξ (top rk u) (c - 1) z.1 < z.2 ∧ z.2 < Ξ (top rk u) c z.1}

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

section
variable (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
  (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0)
  {u : Finset E} (hu : u ∈ L.faces) {x : E} (hx : x ∈ openSimplex u)
include hR hh hφ0 hu hx

/-- **The heights of a state over an open simplex.** -/
theorem Ah_cell {l : E → ℕ} (hl : IsState φ rk m u l) :
    (Ah rk φ Ξ h u l x = Ξ (top rk u) (l (top rk u)) x) ∨
      (0 < l (top rk u) ∧ Ξ (top rk u) (l (top rk u) - 1) x < Ah rk φ Ξ h u l x ∧
        Ah rk φ Ξ h u l x < Ξ (top rk u) (l (top rk u)) x) := by
  have hne := L.nonempty_of_mem_faces hu
  have ht : top rk u ∈ u := top_mem hne
  have hxc := openSimplex_subset_convexHull u hx
  have hbc := bc_pos_of_openSimplex (L.indep hu) hx
  have hmono' := fun v => (hh v).monotone
  obtain ⟨-, ilo, ihi⟩ := Ah_inv hR hh _ u hu rfl l hl
  have hup := ihi _ (hl.1 _ ht) (state_br_hi hR hu hl) x hxc
  by_cases hbr : ∀ v ∈ u, l v = br φ (top rk u) (l (top rk u)) v
  · left
    exact le_antisymm hup (ilo _ (hl.1 _ ht) (fun v hv => (hbr v hv).ge) x hxc)
  · right
    push Not at hbr
    obtain ⟨v, hv, hne'⟩ := hbr
    have hlt : l v < br φ (top rk u) (l (top rk u)) v :=
      lt_of_le_of_ne (state_br_hi hR hu hl v hv) hne'
    have hpos : 0 < l (top rk u) := by
      by_contra h0
      push Not at h0
      have h0' : l (top rk u) = 0 := by omega
      have hvt : v ≠ top rk u := fun he => by rw [he] at hlt; simp [br] at hlt
      simp only [br, hvt, if_false, h0', hφ0 u hu v hv] at hlt
      omega
    have hfd := Ah_fillData hR hu hl hpos
    have hBb := Ah_face_bounds hR hh hu hl hpos
    have hlo := state_br_lo hR hu hl hpos
    have hhi := state_br_hi hR hu hl
    have hbrm := br_mono hR hu (Nat.sub_le (l (top rk u)) 1)
    have hden := thet_den_pos hh ht hpos hlo hhi hbrm hxc (hbc _ ht)
    refine ⟨hpos, ?_, ?_⟩
    · rw [Ah_succ hne (by omega)]
      refine fill_gt_lo hfd hBb hxc (hbc _ ht) ?_
      unfold thet
      refine div_pos (sub_pos.2 (Yb_lt hxc hh hlo ht ?_ (hbc _ ht))) hden
      simp only [br, if_true]; omega
    · rw [Ah_succ hne (by omega)]
      refine fill_lt_hi hfd hBb hxc (hbc _ ht) ?_
      unfold thet
      rw [div_lt_one hden]
      exact sub_lt_sub_right (Yb_lt hxc hh hhi hv hlt (hbc v hv)) _

end

theorem Ah_graph (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ} (hl : IsState φ rk m u l)
    (hbr : ∀ v ∈ u, l v = br φ (top rk u) (l (top rk u)) v) {x : E}
    (hxc : x ∈ convexHull ℝ (↑u : Set E)) :
    Ah rk φ Ξ h u l x = Ξ (top rk u) (l (top rk u)) x := by
  have ht : top rk u ∈ u := top_mem (L.nonempty_of_mem_faces hu)
  obtain ⟨-, ilo, ihi⟩ := Ah_inv hR hh _ u hu rfl l hl
  exact le_antisymm (ihi _ (hl.1 _ ht) (state_br_hi hR hu hl) x hxc)
    (ilo _ (hl.1 _ ht) (fun v hv => (hbr v hv).ge) x hxc)

/-- **The image of an open simplex of the staircase complex lies in one cell.** -/
theorem vmap_cell (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (hm : ∀ v, 0 < m v)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) {A : Finset (E × ℝ)}
    (hA : A ∈ (Gen.stepPrism L hR.fd h m hmono).faces) :
    ∃ u ∈ L.faces, ∃ c, vmap L rk φ Ξ h m '' openSimplex A ⊆ graphCell rk Ξ u c ∨
      (0 < c ∧ vmap L rk φ Ξ h m '' openSimplex A ⊆ bandCell rk Ξ u c) := by
  obtain ⟨u, hu, l, hl, hform, -⟩ := Gen.face_structure (fun _ _ _ hl hu => hl.mono hu) hA
  have hne := L.nonempty_of_mem_faces hu
  have ht : top rk u ∈ u := top_mem hne
  have hindep := L.indep hu
  rcases hform with rfl | ⟨w, hw, hlb, hne', rfl, -⟩
  · -- a flat simplex: the heights of the state `l`
    have himg : ∀ z ∈ openSimplex (pts h u l), z.1 ∈ openSimplex u ∧
        (vmap L rk φ Ξ h m z).2 = Ah rk φ Ξ h u l z.1 := by
      intro z hz
      obtain ⟨μ, h0, h1, hx, hy⟩ := coords_pts hz
      have hxo : z.1 ∈ openSimplex u := ⟨μ, h0, h1, hx⟩
      refine ⟨hxo, ?_⟩
      rw [Yh_eq_Yb hindep (fun v hv => (h0 v hv).le) h1, hx] at hy
      simp only [vmap]
      rw [← hy, V_at_state hR hh hm hu hxo hl]
    by_cases hbr : ∀ v ∈ u, l v = br φ (top rk u) (l (top rk u)) v
    · refine ⟨u, hu, l (top rk u), Or.inl ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hxo, hval⟩ := himg z hz
      exact ⟨hxo, by rw [hval, Ah_graph hR hh hu hl hbr (openSimplex_subset_convexHull u hxo)]; rfl⟩
    · push Not at hbr
      obtain ⟨v, hv, hvne⟩ := hbr
      have hpos : 0 < l (top rk u) := by
        rcases (Ah_cell hR hh hφ0 hu (x := bary u) (bary_mem_openSimplex hne) hl) with h1 | h1
        · by_contra h0
          push Not at h0
          have h0' : l (top rk u) = 0 := by omega
          have hlt := lt_of_le_of_ne (state_br_hi hR hu hl v hv) hvne
          have hvt : v ≠ top rk u := fun he => by rw [he] at hlt; simp [br] at hlt
          simp only [br, hvt, if_false, h0', hφ0 u hu v hv] at hlt
          omega
        · exact h1.1
      refine ⟨u, hu, l (top rk u), Or.inr ⟨hpos, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hxo, hval⟩ := himg z hz
      rcases Ah_cell hR hh hφ0 hu hxo hl with h1 | h1
      · exfalso
        -- the heights are strictly below the upper branch
        have hlt := lt_of_le_of_ne (state_br_hi hR hu hl v hv) hvne
        have hbc := bc_pos_of_openSimplex hindep hxo
        have hxc := openSimplex_subset_convexHull u hxo
        have hfd := Ah_fillData hR hu hl hpos
        have hBb := Ah_face_bounds hR hh hu hl hpos
        have hden := thet_den_pos hh ht hpos (state_br_lo hR hu hl hpos) (state_br_hi hR hu hl)
          (br_mono hR hu (Nat.sub_le (l (top rk u)) 1)) hxc (hbc _ ht)
        have := fill_lt_hi (θ := thet h φ u (top rk u) l) hfd hBb hxc (hbc _ ht) (by
          unfold thet
          rw [div_lt_one hden]
          exact sub_lt_sub_right (Yb_lt hxc hh (state_br_hi hR hu hl) hv hlt (hbc v hv)) _)
        rw [← Ah_succ hne (by omega)] at this
        linarith
      · exact ⟨hxo, by rw [hval]; exact h1.2.1, by rw [hval]; exact h1.2.2⟩
  · -- a stair simplex: strictly between two consecutive heights
    set c := bump l w (top rk u)
    have hlb_le := state_br_hi hR hu hlb
    have hcpos : 0 < c := by
      by_contra h0
      push Not at h0
      have h0' : c = 0 := by omega
      have := hlb_le w hw
      rw [bump_self] at this
      by_cases hwt : w = top rk u
      · rw [hwt] at this; simp only [br, if_true] at this
        have : bump l w (top rk u) = l w + 1 := by rw [hwt, bump_self]
        omega
      · simp only [br, hwt, if_false] at this
        rw [show bump l w (top rk u) = c from rfl, h0', hφ0 u hu w hw] at this
        omega
    have hlo_l : ∀ v ∈ u, br φ (top rk u) (c - 1) v ≤ l v := by
      intro v hv
      have h1 := state_br_lo hR hu hlb hcpos v hv
      by_cases hvw : v = w
      · subst hvw
        by_cases hwt : v = top rk u
        · have hc : c = l v + 1 := by
            show bump l v (top rk u) = _; rw [← hwt, bump_self]
          rw [hwt]; simp only [br, if_true]; rw [← hwt]; omega
        · have hc : c = l (top rk u) := by
            show bump l v (top rk u) = _; rw [bump_of_ne _ (Ne.symm hwt)]
          have hlpos : 0 < l (top rk u) := by omega
          rw [hc]; exact state_br_lo hR hu hl hlpos v hv
      · rw [bump_of_ne _ hvw] at h1; exact h1
    have hc_le : c ≤ m (top rk u) := hlb.1 _ ht
    obtain ⟨-, ilo, -⟩ := Ah_inv hR hh _ u hu rfl l hl
    obtain ⟨-, -, ihi'⟩ := Ah_inv hR hh _ u hu rfl _ hlb
    refine ⟨u, hu, c, Or.inr ⟨hcpos, ?_⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨μ, h0, h1, hx, hy1, hy2⟩ := coords_stair hmono hw hne' hz
    have hxo : z.1 ∈ openSimplex u := ⟨μ, h0, h1, hx⟩
    have hxc := openSimplex_subset_convexHull u hxo
    rw [Yh_eq_Yb hindep (fun v hv => (h0 v hv).le) h1, hx] at hy1 hy2
    have hV : V L rk φ Ξ h m z.1 z.2 = vf rk φ Ξ h u l w z.1 z.2 :=
      V_eq_carrier hR hh hu hxo hw hl hlb hy1.le hy2.le
    have hlo' : Ah rk φ Ξ h u l z.1 < vf rk φ Ξ h u l w z.1 z.2 := by
      rw [← vf_at_lo hh hu hxo l w]; exact vf_strict hR hh hφ0 hu hxo hw hl hlb hy1
    have hhi' : vf rk φ Ξ h u l w z.1 z.2 < Ah rk φ Ξ h u (bump l w) z.1 := by
      rw [← vf_at_hi hh hu hxo hw]; exact vf_strict hR hh hφ0 hu hxo hw hl hlb hy2
    refine ⟨hxo, ?_, ?_⟩
    · simp only [vmap]; rw [hV]
      exact lt_of_le_of_lt (ilo _ (by omega) hlo_l z.1 hxc) hlo'
    · simp only [vmap]; rw [hV]
      exact lt_of_lt_of_le hhi' (ihi' _ hc_le hlb_le z.1 hxc)

end SemialgMoments.Families.OMin
