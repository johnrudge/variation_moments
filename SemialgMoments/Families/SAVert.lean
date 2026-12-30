module

public import SemialgMoments.Families.SAAh

/-!
# The vertical map is semialgebraic

Stage S6, in `ℝᵐ`. The heights depend only on the level function on the face, so the choice
in `V` ranges over finitely many level functions; **`sa_V`**.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m : ℕ}

local notation "Em" => Fin m → ℝ

variable {rk : (Fin m → ℝ) → ℕ} {φ : (Fin m → ℝ) → (Fin m → ℝ) → ℕ → ℕ}
  {Ξ : (Fin m → ℝ) → ℕ → (Fin m → ℝ) → ℝ} {h : ℕ → (Fin m → ℝ) → ℝ} {M : (Fin m → ℝ) → ℕ}

/-! ## Dependence on the face only -/

theorem Yb_congr' {u : Finset Em} {l l' : Em → ℕ} (he : ∀ v ∈ u, l v = l' v) :
    Yb h u l = Yb h u l' := funext (Yb_congr he)

theorem bump_congr {u : Finset Em} {l l' : Em → ℕ} (he : ∀ v ∈ u, l v = l' v) (w : Em) :
    ∀ v ∈ u, bump l w v = bump l' w v := fun v hv => by
  unfold bump; split_ifs <;> rw [he v hv]

theorem isState_congr {u : Finset Em} {l l' : Em → ℕ} (he : ∀ v ∈ u, l v = l' v)
    (hl : IsState φ rk M u l) : IsState φ rk M u l' := by
  refine ⟨fun v hv => (he v hv) ▸ hl.1 v hv, fun v hv a ha q hq c hc hp => ?_⟩
  rw [← he q hq]
  exact hl.2 v hv a (by rw [he v hv]; exact ha) q hq c hc hp

theorem vf_congr {u : Finset Em} {l l' : Em → ℕ} (he : ∀ v ∈ u, l v = l' v) (w : Em) :
    vf rk φ Ξ h u l w = vf rk φ Ξ h u l' w := by
  unfold vf
  rw [Ah_congr _ u rfl l l' he, Ah_congr _ u rfl _ _ (bump_congr he w), Yb_congr' he,
    Yb_congr' (bump_congr he w)]

/-- Restriction of a level function to a face. -/
def rs (u : Finset Em) (l : Em → ℕ) : Em → ℕ := fun v => if v ∈ u then l v else 0

theorem rs_eq (u : Finset Em) (l : Em → ℕ) : ∀ v ∈ u, l v = rs u l v := fun v hv => by
  simp [rs, hv]

/-- The finitely many level functions supported on `u` and bounded by `N`. -/
def Fu (u : Finset Em) (N : ℕ) : Set (Em → ℕ) := {l | (∀ v, v ∉ u → l v = 0) ∧ ∀ v, l v ≤ N}

theorem Fu_finite (u : Finset Em) (N : ℕ) : (Fu u N).Finite := by
  classical
  refine (Set.finite_range fun f : u → Fin (N + 1) =>
    fun v => if hv : v ∈ u then (f ⟨v, hv⟩ : ℕ) else 0).subset fun l hl => ?_
  refine ⟨fun v => ⟨l v, Nat.lt_succ_of_le (hl.2 v)⟩, funext fun v => ?_⟩
  by_cases hv : v ∈ u
  · simp [hv]
  · simp [hv, hl.1 v hv]

/-- A valid pair `(l, w)` for `V` over the face `u`. -/
def Wv (rk : Em → ℕ) (φ : Em → Em → ℕ → ℕ) (h : ℕ → Em → ℝ) (M : Em → ℕ) (u : Finset Em)
    (l : Em → ℕ) (w : Em) (x : Em) (y : ℝ) : Prop :=
  w ∈ u ∧ IsState φ rk M u l ∧ IsState φ rk M u (bump l w) ∧ Yb h u l x ≤ y ∧
    y ≤ Yb h u (bump l w) x

theorem Wv_rs {u : Finset Em} {l : Em → ℕ} {w : Em} {x : Em} {y : ℝ}
    (hW : Wv rk φ h M u l w x y) :
    Wv rk φ h M u (rs u l) w x y ∧ rs u l ∈ Fu u (u.sup M) := by
  have he := rs_eq u l
  obtain ⟨hw, h1, h2, h3, h4⟩ := hW
  refine ⟨⟨hw, isState_congr he h1, isState_congr (bump_congr he w) h2, ?_, ?_⟩, ?_, fun v => ?_⟩
  · rwa [← Yb_congr' he]
  · rwa [← Yb_congr' (bump_congr he w)]
  · intro v hv; simp [rs, hv]
  · by_cases hv : v ∈ u
    · rw [← he v hv]; exact (h1.1 v hv).trans (Finset.le_sup hv)
    · simp [rs, hv]

theorem carrier_empty {L : Geometry.SimplicialComplex ℝ Em} {x : Em}
    (hx : ¬ ∃ u ∈ L.faces, x ∈ openSimplex u) : carrier L x = ∅ := by
  unfold carrier; rw [dite_eq_right hx]

theorem V_iff {L : Geometry.SimplicialComplex ℝ Em} (hR : RootData L rk M φ Ξ)
    (hh : ∀ v, StrictMono fun c => h c v) {u : Finset Em} (hu : u ∈ L.faces) {x : Em}
    (hx : x ∈ openSimplex u) (y z : ℝ) :
    V L rk φ Ξ h M x y = z ↔
      (∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 x y ∧ vf rk φ Ξ h u q.1 q.2 x y = z) ∨
      ((¬ ∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 x y) ∧ z = 0) := by
  have hc := carrier_eq hu hx
  have hV0 : (¬ ∃ l w, Wv rk φ h M u l w x y) → V L rk φ Ξ h M x y = 0 := fun hn => by
    unfold V; rw [dite_eq_right]; rw [hc]; exact fun ⟨l, w, hW⟩ => hn ⟨l, w, hW⟩
  have hVq : ∀ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 x y →
      V L rk φ Ξ h M x y = vf rk φ Ξ h u q.1 q.2 x y := fun q hW =>
    V_eq_carrier hR hh hu hx hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2
  constructor
  · rintro rfl
    by_cases hp : ∃ l w, Wv rk φ h M u l w x y
    · obtain ⟨l, w, hW⟩ := hp
      obtain ⟨hW', hF⟩ := Wv_rs hW
      exact Or.inl ⟨(⟨rs u l, hF⟩, ⟨w, hW.1⟩), hW', (hVq (⟨rs u l, hF⟩, ⟨w, hW.1⟩) hW').symm⟩
    · exact Or.inr ⟨fun ⟨q, hq⟩ => hp ⟨_, _, hq⟩, hV0 hp⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨hn, rfl⟩)
    · exact hVq q hq
    · refine hV0 fun ⟨l, w, hW⟩ => hn ?_
      obtain ⟨hW', hF⟩ := Wv_rs hW
      exact ⟨(⟨rs u l, hF⟩, ⟨w, hW.1⟩), hW'⟩

/-- **The vertical map is semialgebraic.** -/
theorem sa_V {L : Geometry.SimplicialComplex ℝ Em} (hL : L.faces.Finite)
    (hR : RootData L rk M φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hΞ : ∀ u ∈ L.faces, ∀ v ∈ u, ∀ c, SA U (Ξ v c)) :
    SA U fun z : Em × ℝ => V L rk φ Ξ h M z.1 z.2 := by
  have hsu : ∀ u ∈ hL.toFinset, SA U fun p : (Em × ℝ) × ℝ =>
      p.1.1 ∈ openSimplex u ∧
      ((∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 p.1.1 p.1.2 ∧
        vf rk φ Ξ h u q.1 q.2 p.1.1 p.1.2 = p.2) ∨
      ((¬ ∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 p.1.1 p.1.2) ∧ p.2 = 0)) := by
    intro u hu
    have hu' := (Set.Finite.mem_toFinset _).1 hu
    have hai := L.indep hu'
    haveI : Finite (Fu u (u.sup M)) := (Fu_finite u _).to_subtype
    have ho := sa_openSimplex u
    have hY : ∀ l, SA U (Yb h u l) := sa_Yb hai h
    have hv : ∀ l w, SA U fun z : Em × ℝ => vf rk φ Ξ h u l w z.1 z.2 :=
      fun l w => sa_vf rk φ h hai (hΞ u hu') l w
    have hS : ∀ l, SA U fun _ : (Em × ℝ) × ℝ => IsState φ rk M u l := fun _ => SA.prop_const
    have hw : ∀ w, SA U fun _ : (Em × ℝ) × ℝ => w ∈ u := fun _ => SA.prop_const
    unfold Wv
    sadef
  refine SA.of_iff (fun x z => (∃ u ∈ hL.toFinset, x.1 ∈ openSimplex u ∧
      ((∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 x.1 x.2 ∧
        vf rk φ Ξ h u q.1 q.2 x.1 x.2 = z) ∨
      ((¬ ∃ q : Fu u (u.sup M) × u, Wv rk φ h M u q.1 q.2 x.1 x.2) ∧ z = 0))) ∨
      ((¬ ∃ u ∈ hL.toFinset, x.1 ∈ openSimplex u) ∧ z = 0)) ?_ fun x z => ?_
  · have h1 := SA.exists_mem_finset (k := U) hsu
    have h2 : SA U fun p : (Em × ℝ) × ℝ => ∃ u ∈ hL.toFinset, p.1.1 ∈ openSimplex u :=
      SA.exists_mem_finset fun u _ => by have := sa_openSimplex u; sadef
    exact h1.or (h2.not.and (by sadef))
  · constructor
    · rintro rfl
      by_cases hx : ∃ u ∈ hL.toFinset, x.1 ∈ openSimplex u
      · obtain ⟨u, hu, hxu⟩ := hx
        exact Or.inl ⟨u, hu, hxu, (V_iff hR hh ((Set.Finite.mem_toFinset _).1 hu) hxu _ _).1 rfl⟩
      · refine Or.inr ⟨hx, ?_⟩
        have : ¬ ∃ u ∈ L.faces, x.1 ∈ openSimplex u := fun ⟨u, hu, hxu⟩ =>
          hx ⟨u, (Set.Finite.mem_toFinset _).2 hu, hxu⟩
        unfold V; rw [dite_eq_right]; rw [carrier_empty this]; simp
    · rintro (⟨u, hu, hxu, hq⟩ | ⟨hx, rfl⟩)
      · exact (V_iff hR hh ((Set.Finite.mem_toFinset _).1 hu) hxu _ _).2 hq
      · have : ¬ ∃ u ∈ L.faces, x.1 ∈ openSimplex u := fun ⟨u, hu, hxu⟩ =>
          hx ⟨u, (Set.Finite.mem_toFinset _).2 hu, hxu⟩
        unfold V; rw [dite_eq_right]; rw [carrier_empty this]; simp

end SemialgMoments.Families.OMin
