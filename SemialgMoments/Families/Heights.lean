module

public import SemialgMoments.Families.SimplexFill

/-!
# Heights over a flag simplex

Triangulation, stage T5k. The recursive construction of the actual heights `A u l` over a flag
simplex `u` for a state `l`. The top vertex `t = top rk u` carries branches `Ξ t c`. For
`c = l t ≥ 1`, `A u l` is the radial filling between `Ξ t (c - 1)` and `Ξ t c`, with face data
`A (u.erase t) l` and interior data the PL ratio `thet`.

* `top`, `top_mem`, `le_top`, `top_eq`;
* `br t c`: the branch state of level `c` at `t`;
* `state_lower`, `state_upper`: a state with `l t = c` lies between `br t (c - 1)` and `br t c`;
* `thet_mem`, `continuousOn_thet`: the PL ratio.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The vertex of maximal rank. -/
def top (rk : E → ℕ) (u : Finset E) : E :=
  if h : u.Nonempty then (u.exists_max_image rk h).choose else 0

variable {rk : E → ℕ}

theorem top_mem {u : Finset E} (hu : u.Nonempty) : top rk u ∈ u := by
  rw [top, dif_pos hu]; exact (u.exists_max_image rk hu).choose_spec.1

theorem le_top {u : Finset E} {v : E} (hv : v ∈ u) : rk v ≤ rk (top rk u) := by
  have hu : u.Nonempty := ⟨v, hv⟩
  rw [top, dif_pos hu]; exact (u.exists_max_image rk hu).choose_spec.2 v hv

theorem top_eq {u : Finset E} (hinj : Set.InjOn rk u) {t : E} (ht : t ∈ u)
    (hle : ∀ v ∈ u, rk v ≤ rk t) : top rk u = t :=
  hinj (top_mem ⟨t, ht⟩) ht (le_antisymm (hle _ (top_mem ⟨t, ht⟩)) (le_top ht))

theorem top_sub {u w : Finset E} (hinj : Set.InjOn rk u) (hw : w ⊆ u) (ht : top rk u ∈ w) :
    top rk w = top rk u :=
  top_eq (hinj.mono (by exact_mod_cast hw)) ht fun v hv => le_top (hw hv)

theorem rk_lt_top {u : Finset E} (hinj : Set.InjOn rk u) {v : E} (hv : v ∈ u)
    (hne : v ≠ top rk u) : rk v < rk (top rk u) :=
  lt_of_le_of_ne (le_top hv) fun he => hne (hinj hv (top_mem ⟨v, hv⟩) he)

/-- The branch state of level `c` at `t`. -/
def br (φ : E → E → ℕ → ℕ) (t : E) (c : ℕ) : E → ℕ := fun v => if v = t then c else φ t v c

variable {φ : E → E → ℕ → ℕ} {m : E → ℕ}

/-- **Lower bound for states.** -/
theorem state_lower {u : Finset E} {l : E → ℕ} (hl : IsState φ rk m u l) {t : E} (ht : t ∈ u)
    (hφm : ∀ v ∈ u, ∀ c, φ t v c ≤ m v) (hpos : 0 < l t) {v : E} (hv : v ∈ u)
    (hrk : rk v < rk t) : φ t v (l t - 1) ≤ l v := by
  by_contra hcon
  push Not at hcon
  have ha : l v < m v := lt_of_lt_of_le hcon (hφm v hv _)
  have hp : Prec φ rk (v, l v) (t, l t - 1) := by
    have hvt : v ≠ t := fun he => by rw [he] at hrk; exact lt_irrefl _ hrk
    simp only [Prec, hvt, if_false, hrk, if_true]; exact hcon
  have := hl.2 t ht (l t - 1) (by omega) v hv (l v) ha hp
  omega

/-- **Upper bound for states.** -/
theorem state_upper {u : Finset E} {l : E → ℕ} (hl : IsState φ rk m u l) {t : E} (ht : t ∈ u)
    (hφtop : ∀ v ∈ u, φ t v (m t) = m v) {v : E} (hv : v ∈ u) (hrk : rk v < rk t) :
    l v ≤ φ t v (l t) := by
  rcases eq_or_lt_of_le (hl.1 t ht) with he | hlt
  · rw [he, hφtop v hv]; exact hl.1 v hv
  by_contra hcon
  push Not at hcon
  have hp : Prec φ rk (t, l t) (v, φ t v (l t)) := by
    have hvt : t ≠ v := fun he => by rw [he] at hrk; exact lt_irrefl _ hrk
    simp only [Prec, hvt, if_false, not_lt.2 hrk.le, if_false]; exact le_rfl
  have := hl.2 v hv (φ t v (l t)) hcon t ht (l t) hlt hp
  omega

/-- The PL height of a level function at `p`. -/
def Yb (h : ℕ → E → ℝ) (u : Finset E) (l : E → ℕ) (p : E) : ℝ := ∑ v ∈ u, bc u p v * h (l v) v

/-- The PL ratio. -/
def thet (h : ℕ → E → ℝ) (φ : E → E → ℕ → ℕ) (u : Finset E) (t : E) (l : E → ℕ) (p : E) : ℝ :=
  (Yb h u l p - Yb h u (br φ t (l t - 1)) p) /
    (Yb h u (br φ t (l t)) p - Yb h u (br φ t (l t - 1)) p)

theorem continuousOn_Yb {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E))
    (h : ℕ → E → ℝ) (l : E → ℕ) : ContinuousOn (Yb h u l) (convexHull ℝ (↑u : Set E)) :=
  continuousOn_finset_sum _ fun v _ => (continuousOn_bc hu v).mul continuousOn_const

theorem Yb_le {u : Finset E} {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) {h : ℕ → E → ℝ}
    (hh : ∀ v, Monotone fun c => h c v) {l l' : E → ℕ} (hll : ∀ v ∈ u, l v ≤ l' v) :
    Yb h u l p ≤ Yb h u l' p :=
  Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hh v (hll v hv)) ((bc_spec hp).1 v hv)

theorem Yb_lt {u : Finset E} {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) {h : ℕ → E → ℝ}
    (hh : ∀ v, StrictMono fun c => h c v) {l l' : E → ℕ} (hll : ∀ v ∈ u, l v ≤ l' v) {w : E}
    (hw : w ∈ u) (hlt : l w < l' w) (hpos : 0 < bc u p w) : Yb h u l p < Yb h u l' p :=
  Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left ((hh v).monotone (hll v hv))
    ((bc_spec hp).1 v hv)) ⟨w, hw, mul_lt_mul_of_pos_left ((hh w) hlt) hpos⟩

section thet
variable {h : ℕ → E → ℝ} (hh : ∀ v, StrictMono fun c => h c v) {u : Finset E} {t : E} (ht : t ∈ u)
  {l : E → ℕ} (hpos : 0 < l t)
  (hlo : ∀ v ∈ u, br φ t (l t - 1) v ≤ l v) (hhi : ∀ v ∈ u, l v ≤ br φ t (l t) v)
  (hbr : ∀ v ∈ u, br φ t (l t - 1) v ≤ br φ t (l t) v)
include hh ht hpos hlo hhi hbr

theorem thet_den_pos {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) (hs : 0 < bc u p t) :
    0 < Yb h u (br φ t (l t)) p - Yb h u (br φ t (l t - 1)) p := by
  refine sub_pos.2 (Yb_lt hp hh hbr ht ?_ hs)
  simp only [br, if_true]; omega

theorem thet_mem {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) :
    0 ≤ thet h φ u t l p ∧ thet h φ u t l p ≤ 1 := by
  have hm := fun v => (hh v).monotone
  have h1 := Yb_le hp hm hlo
  have h2 := Yb_le hp hm hhi
  unfold thet
  rcases eq_or_lt_of_le (sub_nonneg.2 (h1.trans h2)) with h0 | hpos'
  · rw [← h0, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (sub_nonneg.2 h1) hpos'.le, (div_le_one hpos').2 (by linarith)⟩

theorem continuousOn_thet (hu : AffineIndependent ℝ ((↑) : u → E)) :
    ContinuousOn (thet h φ u t l) (convexHull ℝ (↑u : Set E) ∩ {p | 0 < bc u p t}) := by
  refine ContinuousOn.div ?_ ?_ fun p hp => (thet_den_pos hh ht hpos hlo hhi hbr hp.1 hp.2).ne'
  · exact ((continuousOn_Yb hu h l).sub (continuousOn_Yb hu h _)).mono inter_subset_left
  · exact ((continuousOn_Yb hu h _).sub (continuousOn_Yb hu h _)).mono inter_subset_left

end thet

end SemialgMoments.Families.OMin
