module

public import SemialgMoments.Families.CHBasic
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Normalised cubical homology over `ℤ`, II: homotopy invariance, points, empty spaces

* `prism F`: the prism over a homotopy `F : f₀ ≃ f₁` (new coordinate first), with
  `∂ (prism F z) = f₀ z - f₁ z - prism F (∂ z)` (`bd_prism`).
* `push_sub_mem_bnd`: homotopic maps agree on cycles modulo `bnd`.
* `FG.of_hequiv`: finite generation is invariant under homotopy equivalence.
* `fg_unit`, `fg_empty`.
-/

@[expose] public section
noncomputable section

open Set unitInterval

namespace SemialgMoments.CubHom

variable {q : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Prisms -/

/-- The prism cube over `c` along `F`. -/
def prismCu (F : C(I × X, Y)) (c : Cu q X) : Cu (q + 1) Y :=
  ⟨fun x => F (x 0, c (Fin.tail x)),
    F.continuous.comp ((continuous_apply 0).prodMk (c.continuous.comp
      (continuous_pi fun i => continuous_apply i.succ)))⟩

@[simp] theorem prismCu_apply (F : C(I × X, Y)) (c : Cu q X) (x : Fin (q + 1) → I) :
    prismCu F c x = F (x 0, c (Fin.tail x)) := rfl

/-- The prism operator. -/
def prism (F : C(I × X, Y)) : Ch q X →ₗ[ℤ] Ch (q + 1) Y :=
  Finsupp.lmapDomain ℤ ℤ (prismCu F)

theorem prism_single (F : C(I × X, Y)) (c : Cu q X) (r : ℤ) :
    prism F (Finsupp.single c r) = Finsupp.single (prismCu F c) r := by
  simp [prism]

/-- The time-`t` map of a homotopy. -/
def slice (F : C(I × X, Y)) (t : I) : C(X, Y) :=
  ⟨fun x => F (t, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem fc_zero_prismCu (F : C(I × X, Y)) (c : Cu q X) (ε : I) :
    fc 0 ε (prismCu F c) = (slice F ε).comp c := by
  ext x
  simp [slice, Fin.tail_def]

theorem tail_insertNth_succ {α : Type*} (j : Fin (q + 1)) (ε : α) (x : Fin (q + 1) → α) :
    Fin.tail (Fin.insertNth j.succ ε x : Fin (q + 2) → α) = Fin.insertNth j ε (Fin.tail x) := by
  funext k
  simp only [Fin.tail_def]
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨m, rfl⟩
  · simp
  · rw [← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem insertNth_succ_zero {α : Type*} (j : Fin (q + 1)) (ε : α) (x : Fin (q + 1) → α) :
    (Fin.insertNth j.succ ε x : Fin (q + 2) → α) 0 = x 0 := by
  rw [← Fin.succ_succAbove_zero j, Fin.insertNth_apply_succAbove]

theorem fc_succ_prismCu (F : C(I × X, Y)) (c : Cu (q + 1) X) (j : Fin (q + 1)) (ε : I) :
    fc j.succ ε (prismCu F c) = prismCu F (fc j ε c) := by
  ext x
  simp only [fc_apply, prismCu_apply]
  rw [insertNth_succ_zero, tail_insertNth_succ]

theorem bdryCu_prismCu_zero (F : C(I × X, Y)) (c : Cu 0 X) :
    bdryCu (prismCu F c) = Finsupp.single ((slice F 0).comp c) 1 -
      Finsupp.single ((slice F 1).comp c) 1 := by
  simp [bdryCu, fc_zero_prismCu]

theorem bdryCu_prismCu_succ (F : C(I × X, Y)) (c : Cu (q + 1) X) :
    bdryCu (prismCu F c) = Finsupp.single ((slice F 0).comp c) 1 -
      Finsupp.single ((slice F 1).comp c) 1 - prism F (bdryCu c) := by
  rw [bdryCu, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, fc_zero_prismCu, Fin.val_succ, pow_succ,
    fc_succ_prismCu]
  rw [sub_eq_add_neg (_ - _), bdryCu, map_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, map_sub, prism_single]
  rw [mul_neg_one, neg_smul, ← smul_neg]

theorem bd_prism_zero (F : C(I × X, Y)) (z : Ch 0 X) :
    bd (prism F z) = push (slice F 0) z - push (slice F 1) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c r =>
    rw [prism_single, bd_single, bdryCu_prismCu_zero, push_single, push_single, smul_sub]
    simp

theorem bd_prism_succ (F : C(I × X, Y)) (z : Ch (q + 1) X) :
    bd (prism F z) = push (slice F 0) z - push (slice F 1) z - prism F (bd z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single c r =>
    rw [prism_single, bd_single, bdryCu_prismCu_succ, push_single, push_single, bd_single,
      map_smul, smul_sub, smul_sub]
    simp

theorem prism_Dg (F : C(I × X, Y)) {z : Ch q X} (hz : z ∈ Dg q X) : prism F z ∈ Dg (q + 1) Y := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, ⟨j, hj⟩, rfl⟩ := hx
    rw [prism_single]
    refine single_mem_Dg ⟨j.succ, fun x t => ?_⟩ 1
    have h1 : Function.update x j.succ t 0 = x 0 :=
      Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
    rw [prismCu_apply, prismCu_apply, h1, Fin.tail_update_succ, hj]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **Homotopy invariance.** -/
theorem push_sub_mem_bnd {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) {z : Ch q X}
    (hz : z ∈ cyc X q) : push f₀ z - push f₁ z ∈ bnd q Y := by
  have h0 : slice H.toContinuousMap 0 = f₀ := by ext x; simp [slice]
  have h1 : slice H.toContinuousMap 1 = f₁ := by ext x; simp [slice]
  have e0 : push (slice H.toContinuousMap 0) z = push f₀ z := by rw [h0]
  have e1 : push (slice H.toContinuousMap 1) z = push f₁ z := by rw [h1]
  cases q with
  | zero =>
    rw [← e0, ← e1, ← bd_prism_zero]
    exact bd_mem_bnd _
  | succ q =>
    have := bd_prism_succ H.toContinuousMap z
    rw [e0, e1] at this
    have he : push f₀ z - push f₁ z = bd (prism H.toContinuousMap z) +
        prism H.toContinuousMap (bd z) := by rw [this]; abel
    rw [he]
    exact Submodule.add_mem _ (bd_mem_bnd _) (Submodule.mem_sup_right (prism_Dg _ hz))

/-- **Finite generation is a homotopy invariant.** -/
theorem FG.of_hequiv (h : FG q X) (e : ContinuousMap.HomotopyEquiv X Y) : FG q Y := by
  classical
  obtain ⟨s, hs, hsp⟩ := h
  refine ⟨s.image (push e.toFun), fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact push_cyc _ (hs hw)
  · obtain ⟨H⟩ := e.right_inv
    have h1 : push (e.toFun.comp e.invFun) z - push (ContinuousMap.id Y) z ∈ bnd q Y :=
      push_sub_mem_bnd H hz
    rw [push_id, push_comp] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsp (push_cyc e.invFun hz))
    have hz' : z = push e.toFun a + (push e.toFun b - (push e.toFun (push e.invFun z) - z)) := by
      rw [← hab, map_add]; abel
    rw [hz']
    refine Submodule.add_mem_sup ?_ (Submodule.sub_mem _ (push_bnd _ hb) h1)
    have : Submodule.map (push e.toFun) (Submodule.span ℤ ↑s) =
        Submodule.span ℤ ((s.image (push e.toFun) : Finset (Ch q Y)) : Set (Ch q Y)) := by
      rw [Submodule.map_span, Finset.coe_image]
    rw [← this]
    exact ⟨a, ha, rfl⟩

/-! ## Points and empty spaces -/

theorem degen_of_unit (c : Cu (q + 1) Unit) : Degen c :=
  ⟨0, fun _ _ => Subsingleton.elim _ _⟩

theorem fg_unit (q : ℕ) : FG q Unit := by
  classical
  cases q with
  | zero =>
    refine ⟨{Finsupp.single (ContinuousMap.const _ ()) 1}, by simp [cyc], fun z _ => ?_⟩
    refine Submodule.mem_sup_left ?_
    have hz : z = (z (ContinuousMap.const _ ())) • Finsupp.single (ContinuousMap.const _ ()) 1 := by
      ext c
      have : c = ContinuousMap.const _ () := by ext x
      subst this
      simp
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | succ q =>
    have hall : ∀ z : Ch (q + 1) Unit, z ∈ Dg (q + 1) Unit := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add a b ha hb => exact Submodule.add_mem _ ha hb
      | single c r => exact single_mem_Dg (degen_of_unit c) r
    exact ⟨∅, by simp, fun z _ => Submodule.mem_sup_right (Submodule.mem_sup_right (hall z))⟩

theorem fg_empty [IsEmpty X] (q : ℕ) : FG q X := by
  refine ⟨∅, by simp, fun z _ => ?_⟩
  have : z = 0 := by
    ext c
    exact isEmptyElim (c (fun _ => 0))
  rw [this]
  exact Submodule.zero_mem _

end SemialgMoments.CubHom
