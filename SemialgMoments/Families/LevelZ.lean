module

public import SemialgMoments.Families.LevelTri

/-!
# The root set of the inductive step

Hardt over `(0, ε)`, stage H11.

* `OmH b`: the level-preserving polynomial homeomorphism `ℝⁿ⁺¹ × ℝ ≃ₜ ℝⁿ⁺²`, `(x, t) ↦ Om b x t`.
* `fibFr_subset_frontier`, `frontier_fibre_inter`: fibrewise frontiers.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

/-- The inverse of `Om b`. -/
def Omi {n : ℕ} (b : ℕ) (w : Fin (n + 2) → ℝ) : (Fin (n + 1) → ℝ) × ℝ :=
  (Fin.cons (w 0) (fun i : Fin n => w i.succ.succ - (w 1) ^ (b ^ (i.val + 1))), w 1)

/-- **The level-preserving polynomial homeomorphism.** -/
def OmH {n : ℕ} (b : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) ≃ₜ (Fin (n + 2) → ℝ) where
  toFun z := Om b z.1 z.2
  invFun := Omi b
  left_inv z := by
    obtain ⟨x, t⟩ := z
    have h0 : cp b (Fin.cons 0 (Fin.tail x) : Fin (n + 1) → ℝ) t 0 = t := by simp [cp]
    have hs : ∀ i : Fin n, cp b (Fin.cons 0 (Fin.tail x) : Fin (n + 1) → ℝ) t i.succ =
        t ^ (b ^ (i.val + 1)) + x i.succ := by intro i; simp [cp, Fin.tail]
    have h1 : (Om b x t : Fin (n + 2) → ℝ) 1 = t := h0
    have h2 : ∀ i : Fin n, (Om b x t : Fin (n + 2) → ℝ) i.succ.succ =
        t ^ (b ^ (i.val + 1)) + x i.succ := hs
    have h3 : (Om b x t : Fin (n + 2) → ℝ) 0 = x 0 := rfl
    simp only [Omi, Prod.mk.injEq, h1, h2, h3]
    refine ⟨funext fun j => ?_, trivial⟩
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp
  right_inv w := by
    funext j
    cases j using Fin.cases with
    | zero => simp [Omi, Om]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [Omi, Om, cp]
      | succ i => simp [Omi, Om, cp, Fin.tail]
  continuous_toFun := continuous_Om b
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_apply 1)
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop

theorem OmH_apply {n : ℕ} (b : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ) : OmH b z = Om b z.1 z.2 := rfl

theorem OmH_zero {n : ℕ} (b : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ) : OmH b z 0 = z.1 0 := by
  simp [OmH_apply, Om]

/-- At level `0`, `Om` is the curve through the slice. -/
theorem Om_level_zero {n : ℕ} (b : ℕ) {x : Fin (n + 1) → ℝ} (hx : x 0 = 0) (t : ℝ) :
    Om b x t = Fin.cons 0 (cp b (Fin.cons 0 (Fin.tail x)) t) := by
  simp only [Om, hx]

theorem continuous_cp {m : ℕ} (b : ℕ) (c : Fin m → ℝ) : Continuous (cp b c) := by
  unfold cp; fun_prop

/-- A fibrewise frontier point is a frontier point. -/
theorem fibFr_subset_frontier {Y : Type*} [TopologicalSpace Y] (P : Set (Y × ℝ)) :
    fibFr P ⊆ frontier P := by
  rintro ⟨x, t⟩ hw
  simp only [fibFr, Set.mem_ofPred_eq] at hw
  have hc : Continuous fun y : ℝ => (x, y) := Continuous.prodMk_right x
  have h := hc.frontier_preimage_subset P
  exact h hw

/-- The fibrewise frontier of an intersection. -/
theorem frontier_fibre_inter {Y : Type*} (P Q : Set (Y × ℝ)) (x : Y) :
    frontier {y | (x, y) ∈ P ∩ Q} ⊆ frontier {y | (x, y) ∈ P} ∪ frontier {y | (x, y) ∈ Q} := by
  have : {y | (x, y) ∈ P ∩ Q} = {y | (x, y) ∈ P} ∩ {y | (x, y) ∈ Q} := rfl
  rw [this]; exact frontier_inter_subset _ _ |>.trans (union_subset_union inter_subset_left
    inter_subset_right)

/-- A fibrewise frontier point lies in the closure. -/
theorem fibFr_subset_closure {Y : Type*} [TopologicalSpace Y] (P : Set (Y × ℝ)) :
    fibFr P ⊆ closure P := fun w hw => frontier_subset_closure (fibFr_subset_frontier P hw)

/-- The part of `OmH⁻¹ S` over the slab `0 ≤ r ≤ ε`. -/
def Sl {n : ℕ} (b : ℕ) (ε : ℝ) (S : Set (Fin (n + 2) → ℝ)) : Set ((Fin (n + 1) → ℝ) × ℝ) :=
  OmH b ⁻¹' S ∩ {z | 0 ≤ z.1 0 ∧ z.1 0 ≤ ε}

/-- The part of `OmH⁻¹ T` in `Sl`. -/
def Tl {n : ℕ} (b : ℕ) (ε : ℝ) (S T : Set (Fin (n + 2) → ℝ)) : Set ((Fin (n + 1) → ℝ) × ℝ) :=
  OmH b ⁻¹' T ∩ Sl b ε S

/-- The root set: the closure of the fibrewise frontiers. -/
def Zs {n : ℕ} {ι : Type*} (b : ℕ) (ε : ℝ) (S : Set (Fin (n + 2) → ℝ))
    (T : ι → Set (Fin (n + 2) → ℝ)) : Set ((Fin (n + 1) → ℝ) × ℝ) :=
  closure (fibFr (Sl b ε S) ∪ ⋃ i, fibFr (Tl b ε S (T i)))

theorem isClosed_Sl {n : ℕ} (b : ℕ) (ε : ℝ) {S : Set (Fin (n + 2) → ℝ)} (hS : IsClosed S) :
    IsClosed (Sl b ε S) :=
  (hS.preimage (OmH b).continuous).inter
    ((isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply 0).comp continuous_fst) continuous_const))

theorem Zs_subset {n : ℕ} {ι : Type*} (b : ℕ) (ε : ℝ) {S : Set (Fin (n + 2) → ℝ)} (hS : IsClosed S)
    (T : ι → Set (Fin (n + 2) → ℝ)) : Zs b ε S T ⊆ Sl b ε S := by
  refine closure_minimal (union_subset ((fibFr_subset_closure _).trans
    (closure_minimal subset_rfl (isClosed_Sl b ε hS)))
    (iUnion_subset fun i => (fibFr_subset_closure _).trans
      (closure_minimal inter_subset_right (isClosed_Sl b ε hS)))) (isClosed_Sl b ε hS)

/-- The vertical fibre of `Sl` over a point of the slab. -/
theorem Sl_fibre {n : ℕ} (b : ℕ) (ε : ℝ) (S : Set (Fin (n + 2) → ℝ)) {x : Fin (n + 1) → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ ε) : {t | (x, t) ∈ Sl b ε S} = {t | Om b x t ∈ S} := by
  ext t; simp [Sl, OmH_apply, hx]

/-- Off the slab the fibres of `Sl` are empty. -/
theorem Sl_fibre_empty {n : ℕ} (b : ℕ) (ε : ℝ) (S : Set (Fin (n + 2) → ℝ))
    {x : Fin (n + 1) → ℝ} (hx : ¬ (0 ≤ x 0 ∧ x 0 ≤ ε)) : {t | (x, t) ∈ Sl b ε S} = ∅ := by
  ext t; simp only [Sl, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false,
    iff_false, not_and]; exact fun _ h1 h2 => hx ⟨h1, h2⟩

end SemialgMoments.Families.OMin
