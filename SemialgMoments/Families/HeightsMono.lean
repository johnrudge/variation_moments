module

public import SemialgMoments.Families.HeightsFace

/-!
# Monotonicity of the heights in the state

Triangulation, stage T5n.

* `fill_mono'`, `fill_gt_lo`: monotonicity and strict lower bound for the filling.
* `state_br_lo`, `state_br_hi`: a state lies between its two branch states.
* **`Ah_mono`**: for states `l ≤ l'` on `u`, `Ah u l ≤ Ah u l'` on `conv u`. The inequality is
  strict on the open simplex when `l ≠ l'` on `u`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

section fill
variable {X : Type*} [TopologicalSpace X] {D F : Set X} {s : X → ℝ} {r : X → X} {lo hi : X → ℝ}

theorem fill_mono' (hd : FillData D F s r lo hi) {B B' θ θ' : X → ℝ} {p : X} (hp : p ∈ D)
    (hBB : s p ≠ 1 → B (r p) ≤ B' (r p)) (hθθ : θ p ≤ θ' p) :
    fill s r lo hi B θ p ≤ fill s r lo hi B' θ' p ∧
      (0 < s p → θ p < θ' p → fill s r lo hi B θ p < fill s r lo hi B' θ' p) := by
  by_cases hs : s p = 1
  · have hg := sub_pos.2 (hd.lt p hp (by rw [hs]; norm_num))
    unfold fill
    rw [hs]
    simp only [sub_self, zero_mul, add_zero]
    exact ⟨by nlinarith, fun _ hlt => by nlinarith⟩
  · exact fill_mono hd hp (hBB hs) hθθ

theorem fill_gt_lo (hd : FillData D F s r lo hi) {B θ : X → ℝ}
    (hBb : ∀ p ∈ F, lo p ≤ B p ∧ B p ≤ hi p) {p : X} (hp : p ∈ D) (hpos : 0 < s p)
    (hθ : 0 < θ p) : lo p < fill s r lo hi B θ p := by
  have hg := sub_pos.2 (hd.lt p hp hpos)
  obtain ⟨-, hs1⟩ := hd.s01 p hp
  unfold fill
  by_cases hs : s p = 1
  · rw [hs]; simp only [sub_self, zero_mul, add_zero]; nlinarith
  · obtain ⟨hT0, -, hmg, -⟩ := fill_T hd hBb hp hs
    have h1 : 0 < hi p - lo p - (1 - s p) * min (hi p - lo p) (hi (r p) - lo (r p)) := by
      nlinarith
    have := mul_pos h1 hθ
    have := mul_nonneg (sub_nonneg.2 hs1) hT0
    linarith

end fill

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem state_br_lo (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ}
    (hl : IsState φ rk m u l) (hpos : 0 < l (top rk u)) :
    ∀ v ∈ u, br φ (top rk u) (l (top rk u) - 1) v ≤ l v := by
  intro v hv
  by_cases hvt : v = top rk u
  · rw [hvt]; simp only [br, if_true]; omega
  · simp only [br, hvt, if_false]
    exact state_lower hl (top_mem ⟨v, hv⟩) (fun w hw c => hR.φle u hu w hw c) hpos hv
      (rk_lt_top (hR.fd u hu).inj hv hvt)

theorem state_br_hi (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ}
    (hl : IsState φ rk m u l) : ∀ v ∈ u, l v ≤ br φ (top rk u) (l (top rk u)) v := by
  intro v hv
  by_cases hvt : v = top rk u
  · rw [hvt]; simp only [br, if_true]; exact le_rfl
  · simp only [br, hvt, if_false]
    exact state_upper hl (top_mem ⟨v, hv⟩) (fun w hw => hR.φtop u hu w hw) hv
      (rk_lt_top (hR.fd u hu).inj hv hvt)

theorem br_mono (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces) {a b : ℕ}
    (hab : a ≤ b) : ∀ v ∈ u, br φ (top rk u) a v ≤ br φ (top rk u) b v := by
  intro v _
  by_cases hvt : v = top rk u
  · rw [hvt]; simp only [br, if_true]; exact hab
  · simp only [br, hvt, if_false]; exact (hR.fd u hu).mono v _ hab

/-- The fill data of the heights at a state of positive top level. -/
theorem Ah_fillData (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ}
    (hl : IsState φ rk m u l) (hpos : 0 < l (top rk u)) :
    FillData (convexHull ℝ (↑u : Set E)) (convexHull ℝ (↑(u.erase (top rk u)) : Set E))
      (fun p => bc u p (top rk u)) (rad u (top rk u)) (Ξ (top rk u) (l (top rk u) - 1))
      (Ξ (top rk u) (l (top rk u))) := by
  have hct := hl.1 _ (top_mem (rk := rk) (L.nonempty_of_mem_faces hu))
  exact simplexFillData (L.indep hu) (top_mem (L.nonempty_of_mem_faces hu))
    (hR.cont u hu _ (by omega)) (hR.cont u hu _ hct)
    (fun p hp => by
      have := hR.step u hu (l (top rk u) - 1) (by omega) p hp
      rwa [Nat.sub_add_cancel hpos] at this)
    (fun p hp hs => by
      have := hR.stepLt u hu (l (top rk u) - 1) (by omega) p hp hs
      rwa [Nat.sub_add_cancel hpos] at this)

/-- The face data of the heights lie between the two branches. -/
theorem Ah_face_bounds (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ} (hl : IsState φ rk m u l)
    (hpos : 0 < l (top rk u)) :
    ∀ q ∈ convexHull ℝ (↑(u.erase (top rk u)) : Set E),
      Ξ (top rk u) (l (top rk u) - 1) q ≤ Ah rk φ Ξ h (u.erase (top rk u)) l q ∧
        Ah rk φ Ξ h (u.erase (top rk u)) l q ≤ Ξ (top rk u) (l (top rk u)) q := by
  intro q hq
  have hne : (u.erase (top rk u)).Nonempty := by
    by_contra hcon; rw [Finset.not_nonempty_iff_eq_empty.1 hcon] at hq; simp at hq
  have hsub := Finset.erase_subset (top rk u) u
  have hu'f := L.down_closed hu hsub hne
  obtain ⟨-, ilo, ihi⟩ := Ah_inv hR hh _ _ hu'f rfl l (hl.mono hsub)
  have ht'u := Finset.mem_of_mem_erase (top_mem (rk := rk) hne)
  have ht't := Finset.ne_of_mem_erase (top_mem (rk := rk) hne)
  have hct := hl.1 _ (top_mem (rk := rk) (L.nonempty_of_mem_faces hu))
  constructor
  · rw [hR.restr u hu _ hsub hne ht't _ (by omega) q hq]
    exact ilo _ (hR.φle u hu _ ht'u _) (fun v hv => by
      rw [br_restr hR hu hne _ v hv]
      exact state_br_lo hR hu hl hpos v (Finset.mem_of_mem_erase hv)) q hq
  · rw [hR.restr u hu _ hsub hne ht't _ hct q hq]
    exact ihi _ (hR.φle u hu _ ht'u _) (fun v hv => by
      rw [br_restr hR hu hne _ v hv]
      exact state_br_hi hR hu hl v (Finset.mem_of_mem_erase hv)) q hq

/-- **Monotonicity of the heights in the state.** -/
theorem Ah_mono (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (n : ℕ) :
    ∀ u ∈ L.faces, u.card = n → ∀ l l', IsState φ rk m u l → IsState φ rk m u l' →
      (∀ v ∈ u, l v ≤ l' v) → ∀ p ∈ convexHull ℝ (↑u : Set E),
        Ah rk φ Ξ h u l p ≤ Ah rk φ Ξ h u l' p ∧
          ((∀ v ∈ u, 0 < bc u p v) → (∃ w ∈ u, l w < l' w) →
            Ah rk φ Ξ h u l p < Ah rk φ Ξ h u l' p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu hcard l l' hl hl' hll p hp
  have hne := L.nonempty_of_mem_faces hu
  have ht : top rk u ∈ u := top_mem hne
  have hcc : l (top rk u) ≤ l' (top rk u) := hll _ ht
  have hmt : l' (top rk u) ≤ m (top rk u) := hl'.1 _ ht
  rcases Nat.lt_or_ge (l (top rk u)) (l' (top rk u)) with hlt | hge
  · -- different top levels
    have hpos' : 0 < l' (top rk u) := by omega
    obtain ⟨-, -, ihi⟩ := Ah_inv hR hh _ u hu rfl l hl
    obtain ⟨-, ilo', -⟩ := Ah_inv hR hh _ u hu rfl l' hl'
    have h1 := ihi _ (hl.1 _ ht) (state_br_hi hR hu hl) p hp
    have h2 := Xi_mono hR hu (show l (top rk u) ≤ l' (top rk u) - 1 by omega) (by omega) hp
    have h3 := ilo' _ (by omega) (state_br_lo hR hu hl' hpos') p hp
    refine ⟨h1.trans (h2.trans h3), fun hall _ => lt_of_le_of_lt (h1.trans h2) ?_⟩
    have hfd := Ah_fillData hR hu hl' hpos'
    have hBb := Ah_face_bounds hR hh hu hl' hpos'
    have hst : 0 < bc u p (top rk u) := hall _ ht
    rw [Ah_succ hne (by omega : l' (top rk u) ≠ 0)]
    refine fill_gt_lo hfd hBb hp hst ?_
    unfold thet
    refine div_pos (sub_pos.2 (Yb_lt hp hh (state_br_lo hR hu hl' hpos') ht ?_ hst))
      (thet_den_pos hh ht hpos' (state_br_lo hR hu hl' hpos') (state_br_hi hR hu hl')
        (br_mono hR hu (by omega)) hp hst)
    simp only [br, if_true]; omega
  · -- the same top level
    have heq : l (top rk u) = l' (top rk u) := le_antisymm hcc hge
    by_cases h0 : l (top rk u) = 0
    · have hz := state_zero hR hφ0 hu hl h0
      have hz' := state_zero hR hφ0 hu hl' (heq ▸ h0)
      rw [Ah_zero hne h0, Ah_zero hne (heq ▸ h0)]
      refine ⟨le_rfl, fun _ ⟨w, hw, hlt⟩ => ?_⟩
      rw [hz w hw, hz' w hw] at hlt; exact absurd hlt (lt_irrefl 0)
    have hpos : 0 < l (top rk u) := Nat.pos_of_ne_zero h0
    have hfd := Ah_fillData hR hu hl hpos
    have hmono := fun v => (hh v).monotone
    have hden : 0 ≤ Yb h u (br φ (top rk u) (l (top rk u))) p -
        Yb h u (br φ (top rk u) (l (top rk u) - 1)) p :=
      sub_nonneg.2 (Yb_le hp hmono (br_mono hR hu (Nat.sub_le _ _)))
    have hθle : thet h φ u (top rk u) l p ≤ thet h φ u (top rk u) l' p ∧
        (0 < bc u p (top rk u) → (∃ w ∈ u, l w < l' w) → (∀ v ∈ u, 0 < bc u p v) →
          thet h φ u (top rk u) l p < thet h φ u (top rk u) l' p) := by
      unfold thet
      rw [← heq]
      refine ⟨div_le_div_of_nonneg_right (sub_le_sub_right (Yb_le hp hmono hll) _) hden,
        fun hst ⟨w, hw, hlt⟩ hall => div_lt_div_of_pos_right
          (sub_lt_sub_right (Yb_lt hp hh hll hw hlt (hall w hw)) _)
          (thet_den_pos hh ht hpos (state_br_lo hR hu hl hpos) (state_br_hi hR hu hl)
            (br_mono hR hu (Nat.sub_le _ _)) hp hst)⟩
    have hBB : bc u p (top rk u) ≠ 1 → Ah rk φ Ξ h (u.erase (top rk u)) l (rad u (top rk u) p) ≤
        Ah rk φ Ξ h (u.erase (top rk u)) l' (rad u (top rk u) p) := by
      intro hs
      have hr := rad_mem ht hp hs
      have hne' : (u.erase (top rk u)).Nonempty := by
        by_contra hc; rw [Finset.not_nonempty_iff_eq_empty.1 hc] at hr; simp at hr
      have hsub := Finset.erase_subset (top rk u) u
      exact (ih _ (hcard ▸ Finset.card_erase_lt_of_mem ht) _ (L.down_closed hu hsub hne') rfl l l'
        (hl.mono hsub) (hl'.mono hsub) (fun v hv => hll v (Finset.mem_of_mem_erase hv)) _ hr).1
    rw [Ah_succ hne h0, Ah_succ hne (heq ▸ h0), ← heq]
    obtain ⟨m1, m2⟩ := fill_mono' hfd hp hBB hθle.1
    exact ⟨m1, fun hall hex => m2 (hall _ ht) (hθle.2 (hall _ ht) hex hall)⟩

end SemialgMoments.Families.OMin
