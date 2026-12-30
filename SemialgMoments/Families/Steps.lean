module

public import SemialgMoments.Families.Stairs

/-!
# The step order on a flag

Triangulation, stage T5e. Each vertex `v` has levels `0, …, m v` (the roots over it). For vertices
`p` below `q` (`rk p < rk q`), `φ q p` sends the levels of `q` to the levels of `p` (limits of
root branches). A step `(v, a)` raises `v` from level `a` to `a + 1`.

* `Prec φ rk x y`: step `x` comes before step `y`. For `rk p < rk q`, `(p, a)` comes before
  `(q, c)` iff `a < φ q p c`.
* `prec_trans`, `prec_total`, `prec_irrefl`: on the steps over a face this is a strict total
  order.
* `IsState φ rk m u l`: `l` is the state after an initial segment of the steps of `u`.
* `isState_total`, `IsState.mono`: the hypotheses of `Gen.prism`.
* `exists_bump`: every state other than the top state can be raised by one step.
-/

@[expose] public section
noncomputable section

open Set Finset

namespace SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The order on steps. -/
def Prec (φ : E → E → ℕ → ℕ) (rk : E → ℕ) (x y : E × ℕ) : Prop :=
  if x.1 = y.1 then x.2 < y.2 else if rk x.1 < rk y.1 then x.2 < φ y.1 x.1 y.2
  else φ x.1 y.1 x.2 ≤ y.2

variable {φ : E → E → ℕ → ℕ} {rk : E → ℕ}

/-- The level of `v₀` reached by a step above it. -/
def prj (φ : E → E → ℕ → ℕ) (v₀ : E) (y : E × ℕ) : ℕ := if y.1 = v₀ then y.2 else φ y.1 v₀ y.2

/-- Axioms on the branch maps over a face `u`. -/
structure FlagData (φ : E → E → ℕ → ℕ) (rk : E → ℕ) (u : Finset E) : Prop where
  inj : Set.InjOn rk u
  mono : ∀ p q, Monotone (φ q p)
  comp : ∀ p ∈ u, ∀ q ∈ u, ∀ r ∈ u, rk p < rk q → rk q < rk r → ∀ c, φ q p (φ r q c) = φ r p c

section

variable {u : Finset E} (hd : FlagData φ rk u)
include hd

theorem low_prec {v₀ s : E} (hv₀ : v₀ ∈ u) (hs : s ∈ u) (hle : rk v₀ ≤ rk s) (a d : ℕ) :
    Prec φ rk (v₀, a) (s, d) ↔ a < prj φ v₀ (s, d) := by
  by_cases hsv : s = v₀
  · subst hsv; simp [Prec, prj]
  · have hlt : rk v₀ < rk s := lt_of_le_of_ne hle fun h => hsv (hd.inj hs hv₀ h.symm)
    simp [Prec, prj, hsv, Ne.symm hsv, hlt]

theorem prec_low {v₀ s : E} (hv₀ : v₀ ∈ u) (hs : s ∈ u) (hle : rk v₀ ≤ rk s) (a d : ℕ) :
    Prec φ rk (s, d) (v₀, a) ↔ prj φ v₀ (s, d) ≤ a ∧ (s, d) ≠ (v₀, a) := by
  by_cases hsv : s = v₀
  · subst hsv; simp only [Prec, prj, ite_true, ne_eq, Prod.mk.injEq, true_and]; omega
  · have hlt : rk v₀ < rk s := lt_of_le_of_ne hle fun h => hsv (hd.inj hs hv₀ h.symm)
    have hnlt : ¬ rk s < rk v₀ := not_lt.2 hle
    simp [Prec, prj, hsv, hnlt]

theorem prj_mono {v₀ s s' : E} (hv₀ : v₀ ∈ u) (hs : s ∈ u) (hs' : s' ∈ u) (hle : rk v₀ ≤ rk s)
    (hle' : rk v₀ ≤ rk s') {d d' : ℕ} (h : Prec φ rk (s, d) (s', d')) :
    prj φ v₀ (s, d) ≤ prj φ v₀ (s', d') := by
  unfold Prec at h
  simp only at h
  by_cases hss : s = s'
  · subst hss; rw [ite_eq_left rfl] at h
    unfold prj; split_ifs
    · exact h.le
    · exact hd.mono _ _ h.le
  · rw [ite_eq_right hss] at h
    have hne : rk s ≠ rk s' := fun he => hss (hd.inj hs hs' he)
    by_cases hlt : rk s < rk s'
    · rw [ite_eq_left hlt] at h
      unfold prj
      by_cases h1 : s = v₀
      · subst h1
        have : s' ≠ s := Ne.symm hss
        simp only [ite_true, this, ite_false]; exact h.le
      · have h1' : rk v₀ < rk s := lt_of_le_of_ne hle fun he => h1 (hd.inj hs hv₀ he.symm)
        have h2 : s' ≠ v₀ := fun he => by subst he; omega
        simp only [h1, h2, ite_false]
        rw [← hd.comp v₀ hv₀ s hs s' hs' h1' hlt]
        exact hd.mono _ _ h.le
    · rw [ite_eq_right hlt] at h
      have hgt : rk s' < rk s := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
      unfold prj
      by_cases h1 : s' = v₀
      · subst h1
        have : s ≠ s' := hss
        simp only [ite_true, this, ite_false]; exact h
      · have h1' : rk v₀ < rk s' := lt_of_le_of_ne hle' fun he => h1 (hd.inj hs' hv₀ he.symm)
        have h2 : s ≠ v₀ := fun he => by subst he; omega
        simp only [h1, h2, ite_false]
        rw [← hd.comp v₀ hv₀ s' hs' s hs h1' hgt]
        exact hd.mono _ _ h

theorem prec_irrefl (x : E × ℕ) : ¬ Prec φ rk x x := by simp [Prec]

theorem prec_total {x y : E × ℕ} (hx : x.1 ∈ u) (hy : y.1 ∈ u) (hxy : x ≠ y) :
    Prec φ rk x y ∨ Prec φ rk y x := by
  obtain ⟨p, a⟩ := x; obtain ⟨q, c⟩ := y
  simp only at hx hy
  unfold Prec; simp only
  by_cases hpq : p = q
  · subst hpq
    have : a ≠ c := fun h => hxy (by rw [h])
    simp only [ite_true]; omega
  · have hne : rk p ≠ rk q := fun he => hpq (hd.inj hx hy he)
    simp only [hpq, Ne.symm hpq, ite_false]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [h, ite_true, not_lt.2 h.le, ite_false]; omega
    · simp only [h, ite_true, not_lt.2 h.le, ite_false]; omega

theorem prec_trans {x y z : E × ℕ} (hx : x.1 ∈ u) (hy : y.1 ∈ u) (hz : z.1 ∈ u)
    (hxy : Prec φ rk x y) (hyz : Prec φ rk y z) : Prec φ rk x z := by
  obtain ⟨p, a⟩ := x; obtain ⟨q, b⟩ := y; obtain ⟨r, c⟩ := z
  simp only at hx hy hz
  rcases le_total (rk p) (rk q) with hpq | hqp
  · rcases le_total (rk p) (rk r) with hpr | hrp
    · -- `p` lowest
      rw [low_prec hd hx hy hpq] at hxy
      rw [low_prec hd hx hz hpr]
      exact lt_of_lt_of_le hxy (prj_mono hd hx hy hz hpq hpr hyz)
    · -- `r` lowest
      have hrq : rk r ≤ rk q := hrp.trans hpq
      rw [prec_low hd hz hy hrq] at hyz
      rw [prec_low hd hz hx hrp]
      have h1 := prj_mono hd hz hx hy hrp hrq hxy
      refine ⟨h1.trans hyz.1, fun he => ?_⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [low_prec hd hz hy hrq] at hxy
      have : prj φ p (p, a) = a := by simp [prj]
      omega
  · rcases le_total (rk q) (rk r) with hqr | hrq
    · -- `q` lowest
      rw [prec_low hd hy hx hqp] at hxy
      rw [low_prec hd hy hz hqr] at hyz
      by_cases hxz : (p, a) = (r, c)
      · simp only [Prod.mk.injEq] at hxz; obtain ⟨rfl, rfl⟩ := hxz
        omega
      rcases prec_total hd hx hz hxz with h | h
      · exact h
      · have := prj_mono hd hy hz hx hqr hqp h; omega
    · -- `r` lowest
      have hrp : rk r ≤ rk p := hrq.trans hqp
      rw [prec_low hd hz hy hrq] at hyz
      rw [prec_low hd hz hx hrp]
      have h1 := prj_mono hd hz hx hy hrp hrq hxy
      refine ⟨h1.trans hyz.1, fun he => ?_⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [low_prec hd hz hy hrq] at hxy
      have : prj φ p (p, a) = a := by simp [prj]
      omega

end

/-! ## States -/

/-- `l` is the state after an initial segment of the steps over `u`. -/
def IsState (φ : E → E → ℕ → ℕ) (rk : E → ℕ) (m : E → ℕ) (u : Finset E) (l : E → ℕ) : Prop :=
  (∀ v ∈ u, l v ≤ m v) ∧ ∀ v ∈ u, ∀ a < l v, ∀ q ∈ u, ∀ c < m q,
    Prec φ rk (q, c) (v, a) → c < l q

variable {m : E → ℕ}

theorem IsState.mono {s u : Finset E} {l : E → ℕ} (h : IsState φ rk m s l) (hu : u ⊆ s) :
    IsState φ rk m u l :=
  ⟨fun v hv => h.1 v (hu hv), fun v hv a ha q hq c hc hp => h.2 v (hu hv) a ha q (hu hq) c hc hp⟩

theorem isState_total {u : Finset E} (hd : FlagData φ rk u) {l l' : E → ℕ}
    (hl : IsState φ rk m u l) (hl' : IsState φ rk m u l') : LeOn u l l' ∨ LeOn u l' l := by
  by_contra hcon
  simp only [LeOn, not_or, not_forall, not_le] at hcon
  obtain ⟨⟨v, hv, h1⟩, ⟨v', hv', h2⟩⟩ := hcon
  -- `(v, l' v)` is done in `l` but not in `l'`, and `(v', l v')` the other way round
  have hne : (v, l' v) ≠ (v', l v') := fun he => by
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, he⟩ := he; omega
  rcases prec_total hd hv hv' hne with h | h
  · have := hl'.2 v' hv' (l v') h2 v hv (l' v) (lt_of_lt_of_le h1 (hl.1 v hv)) h
    omega
  · have := hl.2 v hv (l' v) h1 v' hv' (l v') (lt_of_lt_of_le h2 (hl'.1 v' hv')) h
    omega

theorem isState_zero (u : Finset E) : IsState φ rk m u fun _ => 0 :=
  ⟨fun _ _ => Nat.zero_le _, fun _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩

theorem isState_top (u : Finset E) : IsState φ rk m u m :=
  ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ _ hc _ => hc⟩

/-- **Raising a state by one step.** -/
theorem exists_bump {u : Finset E} (hd : FlagData φ rk u) {l : E → ℕ} (hl : IsState φ rk m u l)
    (hex : ∃ v ∈ u, l v < m v) :
    ∃ w ∈ u, l w < m w ∧ IsState φ rk m u (bump l w) := by
  classical
  set P := (u.filter fun v => l v < m v).image fun v => (v, l v)
  have hP : P.Nonempty := by
    obtain ⟨v, hv, hlt⟩ := hex
    exact ⟨(v, l v), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hlt⟩)⟩
  -- a minimal pending step
  have hmin : ∃ x ∈ P, ∀ y ∈ P, ¬ Prec φ rk y x := by
    by_contra hcon
    push Not at hcon
    -- an infinite descending chain in a finite set: contradiction via a minimal element of
    -- the number of predecessors
    obtain ⟨x, hx, hxmin⟩ := P.exists_min_image (fun x => (P.filter fun y => Prec φ rk y x).card) hP
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    have hsub : (P.filter fun z => Prec φ rk z y) ⊂ (P.filter fun z => Prec φ rk z x) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun he => ?_⟩
      · obtain ⟨hzP, hzy⟩ := Finset.mem_filter.1 hz
        have hzu : z.1 ∈ u := by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hzP; exact (Finset.mem_filter.1 hv).1
        have hyu : y.1 ∈ u := by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy; exact (Finset.mem_filter.1 hv).1
        have hxu : x.1 ∈ u := by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_filter.1 hv).1
        exact Finset.mem_filter.2 ⟨hzP, prec_trans hd hzu hyu hxu hzy hyx⟩
      · have : y ∈ P.filter fun z => Prec φ rk z x := Finset.mem_filter.2 ⟨hy, hyx⟩
        rw [← he] at this
        exact prec_irrefl hd y (Finset.mem_filter.1 this).2
    exact absurd (hxmin y hy) (not_le.2 (Finset.card_lt_card hsub))
  obtain ⟨x, hx, hxmin⟩ := hmin
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hwu, hwlt⟩ := Finset.mem_filter.1 hw
  refine ⟨w, hwu, hwlt, fun v hv => ?_, fun v hv a ha q hq c hc hp => ?_⟩
  · by_cases hvw : v = w
    · subst hvw; rw [bump_self]; omega
    · rw [bump_of_ne _ hvw]; exact hl.1 v hv
  · -- is `(q, c)` done?
    by_contra hcq
    push Not at hcq
    have hcq' : bump l w q ≤ c := hcq
    have hlq : l q ≤ c := (le_bump u l w q hq).trans hcq'
    -- the pending step `(q, l q)` precedes `(v, a)`
    have hpend : Prec φ rk (q, l q) (v, a) := by
      rcases eq_or_lt_of_le hlq with he | hlt
      · rw [he]; exact hp
      · have : Prec φ rk (q, l q) (q, c) := by simp [Prec, hlt]
        exact prec_trans hd hq hq hv this hp
    have hqP : (q, l q) ∈ P :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, lt_of_le_of_lt hlq hc⟩)
    by_cases hvw : v = w
    · subst hvw
      rw [bump_self] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
      · have := hl.2 v hv a ha q hq (l q) (lt_of_le_of_lt hlq hc) hpend; omega
      · subst ha
        by_cases hqv : q = v
        · subst hqv; rw [bump_self] at hcq'; simp [Prec] at hp; omega
        · exact hxmin _ hqP hpend
    · rw [bump_of_ne _ hvw] at ha
      have := hl.2 v hv a ha q hq (l q) (lt_of_le_of_lt hlq hc) hpend
      omega

end SemialgMoments.Families.OMin
