module

public import SemialgMoments.Families.Heights

/-!
# The recursive heights

Triangulation, stage T5l.

* `Ah rk φ Ξ h u l`: the height function over the flag simplex `u` for the state `l`.
* `RootData`: the hypotheses on the branches `Ξ` and the branch maps `φ`.
* **`Ah_inv`**: `Ah u l` is continuous on `conv u`. It lies above `Ξ t a` whenever
  `br t a ≤ l`, and below `Ξ t b` whenever `l ≤ br t b`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The fill reaches the upper bound when the face data and the interior data do. -/
theorem fill_ge_hi {D F : Set E} {s : E → ℝ} {r : E → E} {lo hi : E → ℝ}
    (hd : FillData D F s r lo hi) {B θ : E → ℝ} {p : E} (hp : p ∈ D)
    (hB : s p ≠ 1 → hi (r p) ≤ B (r p)) (hθ : 0 < s p → θ p = 1) :
    hi p ≤ fill s r lo hi B θ p := by
  obtain ⟨hs0, hs1⟩ := hd.s01 p hp
  have hg := sub_nonneg.2 (hd.le p hp)
  unfold fill
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · have hpF := (hd.sF p hp).1 h0.symm
    have hr := hd.rid p hpF
    rw [← h0, hr, max_self, min_self, sub_zero, one_mul, one_mul, sub_self, zero_mul, add_zero]
    have hBp := hB (by rw [← h0]; norm_num)
    rw [hr] at hBp
    rcases eq_or_lt_of_le hg with hg0 | hgpos
    · rw [← hg0]; simp; linarith
    · rw [mul_div_assoc, div_self hgpos.ne', mul_one]; linarith
  · rw [hθ hpos, mul_one]
    by_cases hs : s p = 1
    · rw [hs]; simp
    · have hBp := hB hs
      have hrF := hd.rF p hp hs
      have hgr := sub_nonneg.2 (hd.le _ (hd.sub hrF))
      have hT : min (hi p - lo p) (hi (r p) - lo (r p)) ≤
          (B (r p) - lo (r p)) * (hi p - lo p) / max (hi (r p) - lo (r p)) (hi p - lo p) := by
        rw [min_comm, ← mul_div_max hgr hg]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg)
          (le_max_of_le_left hgr)
      have := mul_le_mul_of_nonneg_left hT (sub_nonneg.2 hs1)
      linarith

/-- The recursive height function. -/
def Ah (rk : E → ℕ) (φ : E → E → ℕ → ℕ) (Ξ : E → ℕ → E → ℝ) (h : ℕ → E → ℝ) (u : Finset E)
    (l : E → ℕ) (p : E) : ℝ :=
  if hu : u.Nonempty then
    if l (top rk u) = 0 then Ξ (top rk u) 0 p
    else fill (fun q => bc u q (top rk u)) (rad u (top rk u)) (Ξ (top rk u) (l (top rk u) - 1))
      (Ξ (top rk u) (l (top rk u))) (fun q => Ah rk φ Ξ h (u.erase (top rk u)) l q)
      (thet h φ u (top rk u) l) p
  else 0
termination_by u.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (by rw [top, dif_pos hu]; exact (u.exists_max_image rk hu).choose_spec.1)

variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}

theorem Ah_zero {u : Finset E} (hu : u.Nonempty) {l : E → ℕ} (h0 : l (top rk u) = 0) (p : E) :
    Ah rk φ Ξ h u l p = Ξ (top rk u) 0 p := by
  rw [Ah, dif_pos hu, if_pos h0]

theorem Ah_succ {u : Finset E} (hu : u.Nonempty) {l : E → ℕ} (h0 : l (top rk u) ≠ 0) :
    Ah rk φ Ξ h u l = fill (fun q => bc u q (top rk u)) (rad u (top rk u))
      (Ξ (top rk u) (l (top rk u) - 1)) (Ξ (top rk u) (l (top rk u)))
      (Ah rk φ Ξ h (u.erase (top rk u)) l) (thet h φ u (top rk u) l) := by
  funext p; rw [Ah, dif_pos hu, if_neg h0]

/-- The hypotheses on the branches. -/
structure RootData (L : Geometry.SimplicialComplex ℝ E) (rk m : E → ℕ) (φ : E → E → ℕ → ℕ)
    (Ξ : E → ℕ → E → ℝ) : Prop where
  fd : ∀ u ∈ L.faces, FlagData φ rk u
  cont : ∀ u ∈ L.faces, ∀ c ≤ m (top rk u),
    ContinuousOn (Ξ (top rk u) c) (convexHull ℝ (↑u : Set E))
  step : ∀ u ∈ L.faces, ∀ c < m (top rk u), ∀ p ∈ convexHull ℝ (↑u : Set E),
    Ξ (top rk u) c p ≤ Ξ (top rk u) (c + 1) p
  stepLt : ∀ u ∈ L.faces, ∀ c < m (top rk u), ∀ p ∈ convexHull ℝ (↑u : Set E),
    0 < bc u p (top rk u) → Ξ (top rk u) c p < Ξ (top rk u) (c + 1) p
  restr : ∀ u ∈ L.faces, ∀ w ⊆ u, w.Nonempty → top rk w ≠ top rk u → ∀ c ≤ m (top rk u),
    ∀ p ∈ convexHull ℝ (↑w : Set E),
      Ξ (top rk u) c p = Ξ (top rk w) (φ (top rk u) (top rk w) c) p
  φle : ∀ u ∈ L.faces, ∀ v ∈ u, ∀ c, φ (top rk u) v c ≤ m v
  φtop : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v (m (top rk u)) = m v

variable {L : Geometry.SimplicialComplex ℝ E}

theorem Xi_mono (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m (top rk u)) {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) :
    Ξ (top rk u) a p ≤ Ξ (top rk u) b p := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (hR.step u hu b (by omega) p hp)

/-- Branch states restrict to branch states. -/
theorem br_restr (hR : RootData L rk m φ Ξ) {u : Finset E} (hu : u ∈ L.faces)
    (hne : (u.erase (top rk u)).Nonempty) (a : ℕ) :
    ∀ v ∈ u.erase (top rk u), br φ (top rk (u.erase (top rk u)))
      (φ (top rk u) (top rk (u.erase (top rk u))) a) v = br φ (top rk u) a v := by
  intro v hv
  have hinj := (hR.fd u hu).inj
  set t := top rk u
  set t' := top rk (u.erase t)
  have ht'u : t' ∈ u := Finset.mem_of_mem_erase (top_mem hne)
  have ht't : t' ≠ t := Finset.ne_of_mem_erase (top_mem hne)
  have hvt : v ≠ t := Finset.ne_of_mem_erase hv
  simp only [br, hvt, if_false]
  split_ifs with hv'
  · rw [hv']
  · have hinj' : Set.InjOn rk ↑(u.erase t) := hinj.mono (by simp)
    exact (hR.fd u hu).comp v (Finset.mem_of_mem_erase hv) t' ht'u t
      (top_mem ⟨v, Finset.mem_of_mem_erase hv⟩) (rk_lt_top hinj' hv hv')
      (rk_lt_top hinj ht'u ht't) a

/-- **The main invariant of the heights.** -/
theorem Ah_inv (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v) (n : ℕ) :
    ∀ u ∈ L.faces, u.card = n → ∀ l, IsState φ rk m u l →
      ContinuousOn (Ah rk φ Ξ h u l) (convexHull ℝ (↑u : Set E)) ∧
      (∀ a ≤ m (top rk u), (∀ v ∈ u, br φ (top rk u) a v ≤ l v) →
        ∀ p ∈ convexHull ℝ (↑u : Set E), Ξ (top rk u) a p ≤ Ah rk φ Ξ h u l p) ∧
      (∀ b ≤ m (top rk u), (∀ v ∈ u, l v ≤ br φ (top rk u) b v) →
        ∀ p ∈ convexHull ℝ (↑u : Set E), Ah rk φ Ξ h u l p ≤ Ξ (top rk u) b p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu hcard l hl
  have hne : u.Nonempty := L.nonempty_of_mem_faces hu
  set t := top rk u with ht_def
  have ht : t ∈ u := top_mem hne
  have hinj := (hR.fd u hu).inj
  have hindep := L.indep hu
  have hct : l t ≤ m t := hl.1 t ht
  have hbrt : ∀ a, br φ t a t = a := fun a => by simp [br]
  by_cases h0 : l t = 0
  · have hA : Ah rk φ Ξ h u l = Ξ t 0 := funext (Ah_zero hne h0)
    rw [hA]
    refine ⟨hR.cont u hu 0 (Nat.zero_le _), fun a ha hle p hp => ?_,
      fun b hb _ p hp => Xi_mono hR hu (Nat.zero_le b) hb hp⟩
    have : a = 0 := by have := hle t ht; rw [hbrt, h0] at this; omega
    rw [this]
  have hpos : 0 < l t := Nat.pos_of_ne_zero h0
  set u' := u.erase t with hu'_def
  have hsub : u' ⊆ u := Finset.erase_subset t u
  -- state bounds on `u`
  have hlo : ∀ v ∈ u, br φ t (l t - 1) v ≤ l v := by
    intro v hv
    by_cases hvt : v = t
    · rw [hvt, hbrt]; omega
    · simp only [br, hvt, if_false]
      exact state_lower hl ht (fun w hw c => hR.φle u hu w hw c) hpos hv (rk_lt_top hinj hv hvt)
  have hhi : ∀ v ∈ u, l v ≤ br φ t (l t) v := by
    intro v hv
    by_cases hvt : v = t
    · rw [hvt, hbrt]
    · simp only [br, hvt, if_false]
      exact state_upper hl ht (fun w hw => hR.φtop u hu w hw) hv (rk_lt_top hinj hv hvt)
  have hbr : ∀ v ∈ u, br φ t (l t - 1) v ≤ br φ t (l t) v := by
    intro v hv
    by_cases hvt : v = t
    · rw [hvt, hbrt, hbrt]; omega
    · simp only [br, hvt, if_false]; exact (hR.fd u hu).mono v t (by omega)
  have hfd := simplexFillData hindep ht (hR.cont u hu (l t - 1) (by rw [← ht_def]; omega)) (hR.cont u hu (l t) hct)
    (fun p hp => by
      have := hR.step u hu (l t - 1) (by rw [← ht_def]; omega) p hp; rwa [Nat.sub_add_cancel hpos] at this)
    (fun p hp hs => by
      have := hR.stepLt u hu (l t - 1) (by rw [← ht_def]; omega) p hp hs; rwa [Nat.sub_add_cancel hpos] at this)
  -- the face
  have hface : ContinuousOn (Ah rk φ Ξ h u' l) (convexHull ℝ (↑u' : Set E)) ∧
      (∀ a ≤ m t, (∀ v ∈ u, br φ t a v ≤ l v) →
        ∀ p ∈ convexHull ℝ (↑u' : Set E), Ξ t a p ≤ Ah rk φ Ξ h u' l p) ∧
      (∀ b ≤ m t, (∀ v ∈ u, l v ≤ br φ t b v) →
        ∀ p ∈ convexHull ℝ (↑u' : Set E), Ah rk φ Ξ h u' l p ≤ Ξ t b p) := by
    by_cases hne' : u'.Nonempty
    · have hu'f : u' ∈ L.faces := L.down_closed hu hsub hne'
      have hlt : u'.card < n := hcard ▸ Finset.card_erase_lt_of_mem ht
      obtain ⟨ic, ilo, ihi⟩ := ih _ hlt u' hu'f rfl l (hl.mono hsub)
      have ht'u : top rk u' ∈ u := Finset.mem_of_mem_erase (top_mem hne')
      have ht't : top rk u' ≠ t := Finset.ne_of_mem_erase (top_mem hne')
      refine ⟨ic, fun a ha hle p hp => ?_, fun b hb hle p hp => ?_⟩
      · rw [hR.restr u hu u' hsub hne' ht't a ha p hp]
        exact ilo _ (hR.φle u hu _ ht'u a)
          (fun v hv => by rw [br_restr hR hu hne' a v hv]; exact hle v (Finset.mem_of_mem_erase hv))
          p hp
      · rw [hR.restr u hu u' hsub hne' ht't b hb p hp]
        exact ihi _ (hR.φle u hu _ ht'u b)
          (fun v hv => by rw [br_restr hR hu hne' b v hv]; exact hle v (Finset.mem_of_mem_erase hv))
          p hp
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne']
      simp
  obtain ⟨hfc, hflo, hfhi⟩ := hface
  have hBb : ∀ p ∈ convexHull ℝ (↑u' : Set E),
      Ξ t (l t - 1) p ≤ Ah rk φ Ξ h u' l p ∧ Ah rk φ Ξ h u' l p ≤ Ξ t (l t) p :=
    fun p hp => ⟨hflo _ (by omega) hlo p hp, hfhi _ hct hhi p hp⟩
  have hθc := continuousOn_thet hh ht hpos hlo hhi hbr hindep
  have hθb := fun p (hp : p ∈ convexHull ℝ (↑u : Set E)) => thet_mem hh ht hpos hlo hhi hbr hp
  rw [Ah_succ hne h0]
  refine ⟨continuousOn_fill hfd hBb hfc hθc hθb, fun a ha hle p hp => ?_,
    fun b hb hle p hp => ?_⟩
  · have hat : a ≤ l t := by have := hle t ht; rwa [hbrt] at this
    rcases Nat.lt_or_ge a (l t) with hlt | hge
    · exact (Xi_mono hR hu (by omega : a ≤ l t - 1) (by rw [← ht_def]; omega) hp).trans
        (fill_mem hfd hBb hθb hp).1
    · have ha' : a = l t := le_antisymm hat hge
      rw [ha'] at hle ⊢
      refine fill_ge_hi hfd hp (fun hs => hflo (l t) hct hle _ (rad_mem ht hp hs)) (fun hs => ?_)
      have hleq : ∀ v ∈ u, l v = br φ t (l t) v := fun v hv => le_antisymm (hhi v hv) (hle v hv)
      unfold thet
      have hY : Yb h u l p = Yb h u (br φ t (l t)) p :=
        Finset.sum_congr rfl fun v hv => by rw [hleq v hv]
      rw [hY]; exact div_self (thet_den_pos hh ht hpos hlo hhi hbr hp hs).ne'
  · have hbt : l t ≤ b := by have := hle t ht; rwa [hbrt] at this
    exact (fill_mem hfd hBb hθb hp).2.trans (Xi_mono hR hu hbt hb hp)

end SemialgMoments.Families.OMin
