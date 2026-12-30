module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Normalised cubical homology over `ℤ`, I: chains, boundary, degenerate cubes

For a topological space `X`, a `q`-cube is a continuous map `I^q → X` (`I = [0, 1]`), and
`Ch q X` is the `ℤ`-vector space of finite formal combinations of `q`-cubes.

* `bd`: the cubical boundary, `∂ c = Σ_i (-1)^i (c ∘ ins i 0 - c ∘ ins i 1)`; `bd_bd`: `∂∂ = 0`.
* `Degen c`: `c` does not depend on one coordinate; `Dg q X` is the span of degenerate cubes, and
  `bd_Dg`: `∂ Dg ⊆ Dg`.
* `cyc q X`: chains with degenerate boundary (all chains for `q = 0`); `bnd q X`: boundaries plus
  degenerate chains; `bnd_le_cyc`.
* `push f`: push-forward along a continuous map, a chain map preserving degenerate chains.
* `FG q X`: the normalised homology in degree `q` is finitely generated, phrased without
  quotients: finitely many cycles span the cycles modulo `bnd`.
-/

@[expose] public section
noncomputable section

open Set unitInterval

namespace SemialgMoments.CubHom

/-! ## Cubes and faces -/

/-- `q`-cubes in `X`. -/
abbrev Cu (q : ℕ) (X : Type*) [TopologicalSpace X] := C(Fin q → I, X)

/-- `q`-chains with rational coefficients. -/
abbrev Ch (q : ℕ) (X : Type*) [TopologicalSpace X] := Cu q X →₀ ℤ

variable {q : ℕ}
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Insertion of a coordinate. -/
def ins (i : Fin (q + 1)) (ε : I) : C(Fin q → I, Fin (q + 1) → I) :=
  ⟨fun x => Fin.insertNth i ε x, continuous_const.finInsertNth i continuous_id⟩

@[simp] theorem ins_apply (i : Fin (q + 1)) (ε : I) (x : Fin q → I) :
    ins i ε x = Fin.insertNth i ε x := rfl

/-- A face of a cube. -/
def fc (i : Fin (q + 1)) (ε : I) (c : Cu (q + 1) X) : Cu q X := c.comp (ins i ε)

@[simp] theorem fc_apply (i : Fin (q + 1)) (ε : I) (c : Cu (q + 1) X) (x : Fin q → I) :
    fc i ε c x = c (Fin.insertNth i ε x) := rfl

/-- The boundary of one cube. -/
def bdryCu (c : Cu (q + 1) X) : Ch q X :=
  ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.single (fc i 0 c) 1 - Finsupp.single (fc i 1 c) 1)

/-- The cubical boundary. -/
def bd : Ch (q + 1) X →ₗ[ℤ] Ch q X := Finsupp.linearCombination ℤ bdryCu

theorem bd_single (c : Cu (q + 1) X) (r : ℤ) : bd (Finsupp.single c r) = r • bdryCu c := by
  simp [bd]

/-- The value of a face parameter. -/
def ev (b : Bool) : I := if b then 1 else 0

/-- The sign of a face parameter. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

theorem bdryCu_eq_sum (c : Cu (q + 1) X) :
    bdryCu c = ∑ p : Fin (q + 1) × Bool,
      ((-1 : ℤ) ^ (p.1 : ℕ) * sg p.2) • Finsupp.single (fc p.1 (ev p.2) c) 1 := by
  rw [bdryCu, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, sg, ev, ite_true, ite_false]
  rw [smul_sub, mul_neg, mul_one, neg_smul, sub_eq_add_neg, add_comm]
  norm_num

/-! ## `∂∂ = 0` -/

theorem insertNth_insertNth {α : Type*} {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (ε δ : α)
    (x : Fin n → α) :
    (Fin.insertNth i ε (Fin.insertNth j δ x : Fin (n + 1) → α) : Fin (n + 2) → α) =
      Fin.insertNth (i.succAbove j) δ (Fin.insertNth (j.predAbove i) ε x : Fin (n + 1) → α) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m₁, rfl⟩
  · rw [Fin.insertNth_apply_same]
    have h := Fin.succAbove_succAbove_predAbove m j
    generalize m.succAbove j = l at h ⊢
    generalize j.predAbove m = k at h ⊢
    subst h
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove j m₁ with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove, ← Fin.succAbove_succAbove_succAbove_predAbove,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem fc_fc (c : Cu (q + 2) X) (i : Fin (q + 2)) (j : Fin (q + 1)) (ε δ : I) :
    fc j δ (fc i ε c) = fc (j.predAbove i) ε (fc (i.succAbove j) δ c) := by
  ext x
  simp only [fc_apply]
  rw [insertNth_insertNth]

theorem parity_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = (i : ℕ) + j) ∨
      ((i.succAbove j : ℕ) + (j.predAbove i : ℕ) = (i : ℕ) + j + 1) := by
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> lia

theorem neg_one_pow_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) = -(-1 : ℤ) ^ ((i : ℕ) + j) := by
  rcases parity_swap i j with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

theorem bd_bdryCu (c : Cu (q + 2) X) : bd (bdryCu c) = 0 := by
  classical
  set T : Fin (q + 2) × Fin (q + 1) × Bool × Bool → Ch q X := fun p =>
    ((-1 : ℤ) ^ ((p.1 : ℕ) + p.2.1) * (sg p.2.2.1 * sg p.2.2.2)) •
      Finsupp.single (fc p.2.1 (ev p.2.2.2) (fc p.1 (ev p.2.2.1) c)) 1 with hT
  have hexp : bd (bdryCu c) = ∑ p, T p := by
    rw [bdryCu_eq_sum, map_sum]
    simp only [map_smul, bd_single, bdryCu_eq_sum, Finset.smul_sum, smul_smul, one_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun p => (p.1.1, p.2.1, p.1.2, p.2.2)
        invFun := fun p => ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun p => ?_
    simp only [hT, Equiv.coe_fn_mk, pow_add]
    congr 1
    ring
  rw [hexp]
  refine Finset.sum_involution
    (fun p _ => (p.1.succAbove p.2.1, p.2.1.predAbove p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · intro p _
    obtain ⟨i, j, ε, δ⟩ := p
    simp only [hT]
    rw [← fc_fc, neg_one_pow_swap, ← add_smul]
    have : -(-1 : ℤ) ^ ((i : ℕ) + j) * (sg δ * sg ε) =
        -((-1 : ℤ) ^ ((i : ℕ) + j) * (sg ε * sg δ)) := by ring
    rw [this, add_neg_cancel, zero_smul]
  · intro p _ _ h
    have h1 := congrArg Prod.fst h
    exact Fin.succAbove_ne p.1 p.2.1 h1
  · intro p _; exact Finset.mem_univ _
  · intro p _
    obtain ⟨i, j, ε, δ⟩ := p
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

/-- **`∂∂ = 0`.** -/
theorem bd_bd (e : Ch (q + 2) X) : bd (bd e) = 0 := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single c r => rw [bd_single, map_smul, bd_bdryCu, smul_zero]

/-! ## Degenerate cubes -/

/-- A cube independent of one coordinate. -/
def Degen (c : Cu q X) : Prop := ∃ j : Fin q, ∀ (x : Fin q → I) (t : I), c (Function.update x j t) = c x

variable (q X) in
/-- Degenerate chains. -/
def Dg : Submodule ℤ (Ch q X) := Submodule.span ℤ {z | ∃ c : Cu q X, Degen c ∧ z = Finsupp.single c 1}

theorem single_mem_Dg {c : Cu q X} (hc : Degen c) (r : ℤ) : Finsupp.single c r ∈ Dg q X := by
  have : Finsupp.single c r = r • Finsupp.single c 1 := by simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)

theorem fc_degen_self {c : Cu (q + 1) X} {j : Fin (q + 1)}
    (hj : ∀ (x : Fin (q + 1) → I) (t : I), c (Function.update x j t) = c x) (ε ε' : I) :
    fc j ε c = fc j ε' c := by
  ext x
  simp only [fc_apply]
  rw [← hj (Fin.insertNth j ε x) ε', Fin.update_insertNth]

theorem fc_degen_other {c : Cu (q + 1) X} {j' : Fin q} (i : Fin (q + 1))
    (hj : ∀ (x : Fin (q + 1) → I) (t : I), c (Function.update x (i.succAbove j') t) = c x)
    (ε : I) : Degen (fc i ε c) := by
  refine ⟨j', fun x t => ?_⟩
  simp only [fc_apply]
  rw [Fin.insertNth_update, hj]

theorem bdryCu_mem_Dg {c : Cu (q + 1) X} (hc : Degen c) : bdryCu c ∈ Dg q X := by
  obtain ⟨j, hj⟩ := hc
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  by_cases hij : i = j
  · subst hij
    rw [fc_degen_self hj 0 1, sub_self]
    exact Submodule.zero_mem _
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    exact Submodule.sub_mem _ (single_mem_Dg (fc_degen_other i hj 0) 1)
      (single_mem_Dg (fc_degen_other i hj 1) 1)

theorem bd_Dg {z : Ch (q + 1) X} (hz : z ∈ Dg (q + 1) X) : bd z ∈ Dg q X := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [bd_single, one_smul]
    exact bdryCu_mem_Dg hc
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ## Cycles and boundaries -/

variable (X) in
/-- Cycles modulo degenerate chains. -/
def cyc : (q : ℕ) → Submodule ℤ (Ch q X)
  | 0 => ⊤
  | q + 1 => (Dg q X).comap bd

variable (q X) in
/-- Boundaries plus degenerate chains. -/
def bnd : Submodule ℤ (Ch q X) := (LinearMap.range (bd : Ch (q + 1) X →ₗ[ℤ] Ch q X)) ⊔ Dg q X

theorem Dg_le_cyc : Dg q X ≤ cyc X q := by
  cases q with
  | zero => exact le_top
  | succ q => exact fun z hz => bd_Dg hz

theorem bnd_le_cyc : bnd q X ≤ cyc X q := by
  refine sup_le ?_ Dg_le_cyc
  rintro _ ⟨e, rfl⟩
  cases q with
  | zero => trivial
  | succ q =>
    show bd (bd e) ∈ Dg q X
    rw [bd_bd]; exact Submodule.zero_mem _

theorem bd_mem_bnd (e : Ch (q + 1) X) : bd e ∈ bnd q X :=
  Submodule.mem_sup_left ⟨e, rfl⟩

/-! ## Push-forward -/

/-- Push-forward of chains. -/
def push (f : C(X, Y)) : Ch q X →ₗ[ℤ] Ch q Y := Finsupp.lmapDomain ℤ ℤ fun c => f.comp c

theorem push_single (f : C(X, Y)) (c : Cu q X) (r : ℤ) :
    push f (Finsupp.single c r) = Finsupp.single (f.comp c) r := by
  simp [push]

theorem push_bdryCu (f : C(X, Y)) (c : Cu (q + 1) X) : push f (bdryCu c) = bdryCu (f.comp c) := by
  simp only [bdryCu, map_sum, map_smul, map_sub, push_single]
  rfl

theorem push_bd (f : C(X, Y)) (z : Ch (q + 1) X) : push f (bd z) = bd (push f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r => rw [bd_single, map_smul, push_bdryCu, push_single, bd_single]

theorem push_Dg (f : C(X, Y)) {z : Ch q X} (hz : z ∈ Dg q X) : push f z ∈ Dg q Y := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, ⟨j, hj⟩, rfl⟩ := hx
    rw [push_single]
    exact single_mem_Dg ⟨j, fun x t => by simp [hj]⟩ 1
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem push_cyc (f : C(X, Y)) {z : Ch q X} (hz : z ∈ cyc X q) : push f z ∈ cyc Y q := by
  cases q with
  | zero => trivial
  | succ q =>
    show bd (push f z) ∈ Dg q Y
    rw [← push_bd]; exact push_Dg f hz

theorem push_bnd (f : C(X, Y)) {z : Ch q X} (hz : z ∈ bnd q X) : push f z ∈ bnd q Y := by
  obtain ⟨a, ⟨e, rfl⟩, d, hd, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, push_bd]
  exact Submodule.add_mem _ (bd_mem_bnd _) (Submodule.mem_sup_right (push_Dg f hd))

theorem push_comp (g : C(Y, Z)) (f : C(X, Y)) (z : Ch q X) :
    push (g.comp f) z = push g (push f z) := by
  simp only [push, ← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp]
  rfl

theorem push_id (z : Ch q X) : push (ContinuousMap.id X) z = z := by
  simp only [push]
  have : (fun c : Cu q X => (ContinuousMap.id X).comp c) = id := funext fun c => rfl
  rw [this, Finsupp.lmapDomain_id]; rfl

/-! ## Finite generation -/

variable (q X) in
/-- The normalised homology in degree `q` is finitely generated. -/
def FG : Prop :=
  ∃ s : Finset (Ch q X), (↑s ⊆ (cyc X q : Set (Ch q X))) ∧
    cyc X q ≤ Submodule.span ℤ ↑s ⊔ bnd q X

/-- A submodule squeezed between `B` and `span s ⊔ B` is finitely generated modulo `B`, by
elements of itself. -/
theorem fg_between {R : Type*} [CommRing R] [IsNoetherianRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {B M : Submodule R V} {s : Finset V}
    (hBM : B ≤ M) (hM : M ≤ Submodule.span R ↑s ⊔ B) :
    ∃ t : Finset V, ↑t ⊆ (M : Set V) ∧ M ≤ Submodule.span R ↑t ⊔ B := by
  classical
  set π := B.mkQ
  have hfg : (M.map π).FG := by
    have h1 : M.map π ≤ (Submodule.span R (↑s : Set V)).map π := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hM hx)
      refine ⟨a, ha, ?_⟩
      rw [map_add, show π b = 0 from (Submodule.Quotient.mk_eq_zero B).2 hb, add_zero]
    have hfin : ((Submodule.span R (↑s : Set V)).map π).FG :=
      (Submodule.fg_span (Finset.finite_toSet s)).map _
    have hN : IsNoetherian R ((Submodule.span R (↑s : Set V)).map π) :=
      isNoetherian_of_fg_of_noetherian _ hfin
    have := (IsNoetherian.noetherian ((M.map π).comap
      ((Submodule.span R (↑s : Set V)).map π).subtype)).map
        ((Submodule.span R (↑s : Set V)).map π).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 h1] at this
  obtain ⟨u, hu⟩ := hfg
  have hlift : ∀ y ∈ u, ∃ x ∈ M, π x = y := fun y hy => by
    have : y ∈ M.map π := hu ▸ Submodule.subset_span hy
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, rfl⟩
  choose! g hgM hg using hlift
  refine ⟨u.image g, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hgM y hy
  · have hπx : π x ∈ Submodule.span R (↑u : Set (V ⧸ B)) := by
      rw [hu]; exact ⟨x, hx, rfl⟩
    have hsp : Submodule.span R (↑u : Set (V ⧸ B)) =
        (Submodule.span R (↑(u.image g) : Set V)).map π := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hy; exact ⟨g y, ⟨y, hy, rfl⟩, hg y hy⟩
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rw [hg y' hy']; exact hy'
    rw [hsp] at hπx
    obtain ⟨a, ha, hax⟩ := hπx
    have : x - a ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 hax.symm
    have hx' : x = a + (x - a) := by abel
    rw [hx']
    exact Submodule.add_mem_sup ha this

end SemialgMoments.CubHom
