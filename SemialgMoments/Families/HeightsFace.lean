module

public import SemialgMoments.Families.HeightsRec

/-!
# Face consistency of the heights

Triangulation, stage T5m.

* `bc_sub`, `Yb_sub`, `thet_sub`, `rad_sub`: barycentric data restrict to faces.
* `state_zero`: a state with top level `0` vanishes, when the branch maps fix `0`.
* **`Ah_face`**: on a face `w ⊆ u`, `Ah u l = Ah w l`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem bc_sub {u w : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (hw : w ⊆ u) {p : E}
    (hp : p ∈ convexHull ℝ (↑w : Set E)) {v : E} (hv : v ∈ u) :
    bc u p v = if v ∈ w then bc w p v else 0 := by
  obtain ⟨h0, h1, hx⟩ := bc_spec hp
  have hc : IsCoord u p fun v => if v ∈ w then bc w p v else 0 := by
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · dsimp only; split_ifs with h
      · exact h0 v h
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hw]; exact h1
    · simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hw]; exact hx
  exact bc_unique hu hc v hv

theorem bc_sub_mem {u w : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (hw : w ⊆ u)
    {p : E} (hp : p ∈ convexHull ℝ (↑w : Set E)) {v : E} (hv : v ∈ w) : bc u p v = bc w p v := by
  rw [bc_sub hu hw hp (hw hv), if_pos hv]

theorem Yb_sub {u w : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (hw : w ⊆ u) {p : E}
    (hp : p ∈ convexHull ℝ (↑w : Set E)) (h : ℕ → E → ℝ) (l : E → ℕ) :
    Yb h u l p = Yb h w l p := by
  unfold Yb
  rw [Finset.sum_congr rfl fun v hv => by rw [bc_sub hu hw hp hv]]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hw]

theorem thet_sub {u w : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (hw : w ⊆ u) {p : E}
    (hp : p ∈ convexHull ℝ (↑w : Set E)) (h : ℕ → E → ℝ) (φ : E → E → ℕ → ℕ) (t : E)
    (l : E → ℕ) : thet h φ u t l p = thet h φ w t l p := by
  simp only [thet, Yb_sub hu hw hp]

theorem rad_sub {u w : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (hw : w ⊆ u) {p : E}
    (hp : p ∈ convexHull ℝ (↑w : Set E)) {t : E} (ht : t ∈ w) : rad u t p = rad w t p := by
  simp only [rad, bc_sub_mem hu hw hp ht]

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem state_zero (hR : RootData L rk m φ Ξ) (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0)
    {u : Finset E} (hu : u ∈ L.faces) {l : E → ℕ} (hl : IsState φ rk m u l)
    (h0 : l (top rk u) = 0) : ∀ v ∈ u, l v = 0 := by
  intro v hv
  have hne : u.Nonempty := ⟨v, hv⟩
  by_cases hvt : v = top rk u
  · rw [hvt, h0]
  · have := state_upper hl (top_mem hne) (fun w hw => hR.φtop u hu w hw) hv
      (rk_lt_top (hR.fd u hu).inj hv hvt)
    rw [h0, hφ0 u hu v hv] at this; omega

/-- **Face consistency.** -/
theorem Ah_face (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (n : ℕ) :
    ∀ u ∈ L.faces, u.card = n → ∀ l, IsState φ rk m u l → ∀ w ⊆ u, w.Nonempty →
      ∀ p ∈ convexHull ℝ (↑w : Set E), Ah rk φ Ξ h u l p = Ah rk φ Ξ h w l p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu hcard l hl w hwu hwne p hp
  have hne : u.Nonempty := L.nonempty_of_mem_faces hu
  have hwf : w ∈ L.faces := L.down_closed hu hwu hwne
  have hinj := (hR.fd u hu).inj
  have hindep := L.indep hu
  have hpu : p ∈ convexHull ℝ (↑u : Set E) := convexHull_mono (by exact_mod_cast hwu) hp
  set t := top rk u with ht_def
  have ht : t ∈ u := top_mem hne
  by_cases htw : t ∈ w
  · -- the top vertex is shared
    have htop : top rk w = t := top_sub hinj hwu htw
    by_cases h0 : l t = 0
    · rw [Ah_zero hne h0, Ah_zero hwne (by rw [htop]; exact h0), htop]
    rw [Ah_succ hne h0, Ah_succ hwne (by rw [htop]; exact h0), htop]
    simp only [← ht_def]
    have hs : bc u p t = bc w p t := bc_sub_mem hindep hwu hp htw
    have hr : rad u t p = rad w t p := rad_sub hindep hwu hp htw
    have hθ : thet h φ u t l p = thet h φ w t l p := thet_sub hindep hwu hp h φ t l
    unfold fill
    simp only [hs, hr, hθ]
    by_cases hs1 : bc w p t = 1
    · simp [hs1]
    -- the face data agree at `rad w t p`
    have hrw : rad w t p ∈ convexHull ℝ (↑(w.erase t) : Set E) := rad_mem htw hp hs1
    have hwe : (w.erase t).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty.1 hcon] at hrw; simp at hrw
    have hsub : u.erase t ⊆ u := Finset.erase_subset t u
    have hu'ne : (u.erase t).Nonempty :=
      hwe.mono (Finset.erase_subset_erase t hwu)
    have hlt : (u.erase t).card < n := hcard ▸ Finset.card_erase_lt_of_mem ht
    rw [ih _ hlt (u.erase t) (L.down_closed hu hsub hu'ne) rfl l (hl.mono hsub) (w.erase t)
      (Finset.erase_subset_erase t hwu) hwe _ hrw]
  · -- the face lies in the opposite face
    have hwu' : w ⊆ u.erase t := fun v hv => Finset.mem_erase.2 ⟨fun he => htw (he ▸ hv), hwu hv⟩
    have hpu' : p ∈ convexHull ℝ (↑(u.erase t) : Set E) :=
      convexHull_mono (by exact_mod_cast hwu') hp
    have hu'ne : (u.erase t).Nonempty := hwne.mono hwu'
    have hsub : u.erase t ⊆ u := Finset.erase_subset t u
    have hu'f := L.down_closed hu hsub hu'ne
    have hlt : (u.erase t).card < n := hcard ▸ Finset.card_erase_lt_of_mem ht
    have ih' := ih _ hlt (u.erase t) hu'f rfl l (hl.mono hsub) w hwu' hwne p hp
    by_cases h0 : l t = 0
    · -- everything is the bottom branch
      have hz := state_zero hR hφ0 hu hl h0
      have htw' : top rk w ∈ u := hwu (top_mem hwne)
      have hne' : top rk w ≠ t := fun he => htw (he ▸ top_mem hwne)
      rw [Ah_zero hne h0, Ah_zero hwne (hz _ htw'),
        hR.restr u hu w hwu hwne hne' 0 (Nat.zero_le _) p hp, hφ0 u hu _ htw']
    · -- on the opposite face the fill is the face data
      obtain ⟨ic, ilo, ihi⟩ := Ah_inv hR hh _ (u.erase t) hu'f rfl l (hl.mono hsub)
      have hpos : 0 < l t := Nat.pos_of_ne_zero h0
      have hct : l t ≤ m t := hl.1 t ht
      have hfd := simplexFillData hindep ht (hR.cont u hu (l t - 1) (by rw [← ht_def]; omega))
        (hR.cont u hu (l t) hct)
        (fun p hp => by
          have := hR.step u hu (l t - 1) (by rw [← ht_def]; omega) p hp
          rwa [Nat.sub_add_cancel hpos] at this)
        (fun p hp hs => by
          have := hR.stepLt u hu (l t - 1) (by rw [← ht_def]; omega) p hp hs
          rwa [Nat.sub_add_cancel hpos] at this)
      have hlo : ∀ v ∈ u, br φ t (l t - 1) v ≤ l v := by
        intro v hv
        by_cases hvt : v = t
        · rw [hvt]; simp only [br, if_true]; omega
        · simp only [br, hvt, if_false]
          exact state_lower hl ht (fun w hw c => hR.φle u hu w hw c) hpos hv
            (rk_lt_top hinj hv hvt)
      have hhi : ∀ v ∈ u, l v ≤ br φ t (l t) v := by
        intro v hv
        by_cases hvt : v = t
        · rw [hvt]; simp only [br, if_true]; exact le_rfl
        · simp only [br, hvt, if_false]
          exact state_upper hl ht (fun w hw => hR.φtop u hu w hw) hv (rk_lt_top hinj hv hvt)
      have ht'u : top rk (u.erase t) ∈ u := Finset.mem_of_mem_erase (top_mem hu'ne)
      have ht't : top rk (u.erase t) ≠ t := Finset.ne_of_mem_erase (top_mem hu'ne)
      have hBb : ∀ q ∈ convexHull ℝ (↑(u.erase t) : Set E),
          Ξ t (l t - 1) q ≤ Ah rk φ Ξ h (u.erase t) l q ∧
            Ah rk φ Ξ h (u.erase t) l q ≤ Ξ t (l t) q := by
        intro q hq
        constructor
        · rw [hR.restr u hu (u.erase t) hsub hu'ne ht't (l t - 1) (by rw [← ht_def]; omega) q hq]
          exact ilo _ (hR.φle u hu _ ht'u _) (fun v hv => by
            rw [br_restr hR hu hu'ne _ v hv]; exact hlo v (Finset.mem_of_mem_erase hv)) q hq
        · rw [hR.restr u hu (u.erase t) hsub hu'ne ht't (l t) hct q hq]
          exact ihi _ (hR.φle u hu _ ht'u _) (fun v hv => by
            rw [br_restr hR hu hu'ne _ v hv]; exact hhi v (Finset.mem_of_mem_erase hv)) q hq
      rw [Ah_succ hne h0]
      simp only [← ht_def]
      rw [fill_face hfd hBb _ hpu', ih']

end SemialgMoments.Families.OMin
