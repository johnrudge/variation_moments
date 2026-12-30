module

public import SemialgMoments.Families.CHHtpy
public import Mathlib.Topology.Algebra.Algebra

/-!
# Normalised cubical homology over `ℤ`, III: subdivision

* `Sd`: dyadic subdivision of cubes into `2^q` half-size cubes; a natural chain map preserving
  degenerate chains (`bd_Sd`, `push_Sd`, `Sd_Dg`).
* **`sd_sub_mem_bnd`**: on cycles, `z - Sd z` is a boundary modulo degenerate chains.

The chain homotopy is built by acyclic models, explicitly: on the model cube `Q q = I^q` put
`t₀ = 0` and `t_{q+1} = prism F R`, where `F` is the coordinatewise contraction of `Q (q+1)` to `0`
and `R = ι - Sd ι - T(∂ι)`; then `T c = c_* t_q`. Naturality reduces the homotopy identity to the
model, where it follows from the prism formula. Degenerate cubes are sent to degenerate chains
because collapsing a coordinate `j` of the model cancels the two faces `ins j 0`, `ins j 1` of
`∂ι` (`dc`).
-/

@[expose] public section
noncomputable section

open Set unitInterval

namespace SemialgMoments.CubHom

variable {q : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Half intervals -/

/-- The half-interval map `x ↦ (x + b) / 2`. -/
def hf (b : Bool) (x : I) : I :=
  ⟨((x : ℝ) + (if b then 1 else 0)) / 2, by
    have h0 := x.2.1; have h1 := x.2.2
    constructor <;> split_ifs <;> linarith⟩

@[simp] theorem coe_hf (b : Bool) (x : I) : (hf b x : ℝ) = ((x : ℝ) + (if b then 1 else 0)) / 2 :=
  rfl

theorem continuous_hf (b : Bool) : Continuous (hf b) :=
  Continuous.subtype_mk ((continuous_subtype_val.add continuous_const).div_const _) _

theorem hf_false_zero : hf false 0 = 0 := by ext; simp
theorem hf_true_one : hf true 1 = 1 := by ext; simp
theorem hf_false_one : hf false 1 = hf true 0 := by ext; simp

/-- The half-size subcube with corner `ε / 2`. -/
def affI (ε : Fin q → Bool) : C(Fin q → I, Fin q → I) :=
  ⟨fun x i => hf (ε i) (x i), continuous_pi fun i => (continuous_hf _).comp (continuous_apply i)⟩

@[simp] theorem affI_apply (ε : Fin q → Bool) (x : Fin q → I) (i : Fin q) :
    affI ε x i = hf (ε i) (x i) := rfl

theorem affI_insertNth (i : Fin (q + 1)) (β : Bool) (ε : Fin q → Bool) (u : I) (y : Fin q → I) :
    affI (Fin.insertNth i β ε) (Fin.insertNth i u y) = Fin.insertNth i (hf β u) (affI ε y) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m', rfl⟩
  · simp
  · simp

/-! ## Subdivision -/

/-- The subdivision of one cube. -/
def sdCu (c : Cu q X) : Ch q X := ∑ ε : Fin q → Bool, Finsupp.single (c.comp (affI ε)) 1

/-- **Dyadic subdivision.** -/
def Sd : Ch q X →ₗ[ℤ] Ch q X := Finsupp.linearCombination ℤ sdCu

theorem Sd_single (c : Cu q X) (r : ℤ) : Sd (Finsupp.single c r) = r • sdCu c := by
  simp [Sd]

theorem push_sdCu (f : C(X, Y)) (c : Cu q X) : push f (sdCu c) = sdCu (f.comp c) := by
  simp only [sdCu, map_sum, push_single]
  rfl

theorem push_Sd (f : C(X, Y)) (z : Ch q X) : push f (Sd z) = Sd (push f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r => rw [Sd_single, map_smul, push_sdCu, push_single, Sd_single]

theorem sum_insertNth_bool {M : Type*} [AddCommMonoid M] (i : Fin (q + 1))
    (F : (Fin (q + 1) → Bool) → M) :
    ∑ ε : Fin (q + 1) → Bool, F ε =
      ∑ ε' : Fin q → Bool, (F (Fin.insertNth i false ε') + F (Fin.insertNth i true ε')) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε' _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

theorem fc_comp_affI (c : Cu (q + 1) X) (i : Fin (q + 1)) (β : Bool) (ε' : Fin q → Bool) (u : I) :
    fc i u (c.comp (affI (Fin.insertNth i β ε'))) = (fc i (hf β u) c).comp (affI ε') := by
  ext y
  simp only [fc_apply, ContinuousMap.comp_apply, affI_insertNth]

theorem bdryCu_sdCu (c : Cu (q + 1) X) : bd (sdCu c) = Sd (bdryCu c) := by
  have hL : bd (sdCu c) = ∑ ε : Fin (q + 1) → Bool, bdryCu (c.comp (affI ε)) := by
    simp only [sdCu, map_sum, bd_single, one_smul]
  have hR : Sd (bdryCu c) = ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      (sdCu (fc i 0 c) - sdCu (fc i 1 c)) := by
    simp only [bdryCu, map_sum, map_smul, map_sub, Sd_single, one_smul]
  rw [hL, hR]
  simp only [bdryCu]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, sum_insertNth_bool i]
  congr 1
  simp only [fc_comp_affI, sdCu, ← Finset.sum_sub_distrib, hf_false_zero, hf_true_one,
    hf_false_one]
  refine Finset.sum_congr rfl fun ε' _ => ?_
  abel

/-- **Subdivision is a chain map.** -/
theorem bd_Sd (z : Ch (q + 1) X) : bd (Sd z) = Sd (bd z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r => rw [Sd_single, map_smul, bdryCu_sdCu, bd_single, map_smul]

theorem degen_comp_affI {c : Cu q X} (hc : Degen c) (ε : Fin q → Bool) : Degen (c.comp (affI ε)) := by
  obtain ⟨j, hj⟩ := hc
  refine ⟨j, fun x t => ?_⟩
  simp only [ContinuousMap.comp_apply]
  have : affI ε (Function.update x j t) = Function.update (affI ε x) j (hf (ε j) t) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [this, hj]

theorem Sd_Dg {z : Ch q X} (hz : z ∈ Dg q X) : Sd z ∈ Dg q X := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [Sd_single, one_smul]
    exact Submodule.sum_mem _ fun ε _ => single_mem_Dg (degen_comp_affI hc ε) 1
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem Sd_zero (z : Ch 0 X) : Sd z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single c r =>
    rw [Sd_single, sdCu, Fintype.sum_unique]
    have : ∀ ε : Fin 0 → Bool, c.comp (affI ε) = c := fun ε => by
      ext x; simp only [ContinuousMap.comp_apply]; congr 1; funext i; exact i.elim0
    rw [this, Finsupp.smul_single_one]

/-! ## The model -/

/-- The model `q`-cube. -/
abbrev Q (q : ℕ) := Fin q → I

/-- The identity cube of the model. -/
def ιq (q : ℕ) : Cu q (Q q) := ContinuousMap.id _

/-- The coordinatewise contraction of the model to `0`. -/
def contr (q : ℕ) : C(I × Q q, Q q) :=
  ⟨fun p j => σ p.1 * p.2 j,
    continuous_pi fun j => (continuous_symm.comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)⟩

theorem slice_contr_zero : slice (contr q) 0 = ContinuousMap.id _ := by
  ext x j; simp [slice, contr]

/-- Collapse of the `j`-th coordinate. -/
def upd (j : Fin q) : C(Q q, Q q) :=
  ⟨fun x => Function.update x j 0, continuous_id.update j continuous_const⟩

theorem degen_iff_comp_upd {c : Cu q X} {j : Fin q}
    (hj : ∀ (x : Fin q → I) (t : I), c (Function.update x j t) = c x) : c.comp (upd j) = c := by
  ext x; exact hj x 0

theorem degen_upd (j : Fin q) : Degen (upd j) :=
  ⟨j, fun x t => by ext i; simp [upd, Function.update_idem]⟩

/-- Pushing along a constant map gives degenerate chains in positive degree. -/
theorem push_const_Dg (y : Y) (z : Ch (q + 1) X) : push (ContinuousMap.const X y) z ∈ Dg (q + 1) Y := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single c r =>
    rw [push_single]
    exact single_mem_Dg ⟨0, fun _ _ => rfl⟩ r

theorem slice_contr_one : slice (contr q) 1 = ContinuousMap.const _ (0 : Q q) := by
  ext x j; simp [slice, contr]

theorem push_prism {F : C(I × X, X)} {G : C(I × Y, Y)} (g : C(X, Y))
    (h : ∀ u x, g (F (u, x)) = G (u, g x)) (z : Ch q X) :
    push g (prism F z) = prism G (push g z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r =>
    rw [prism_single, push_single, push_single, prism_single]
    congr 1
    ext x
    simp [h]

theorem upd_contr (j : Fin q) (u : I) (x : Q q) : upd j (contr q (u, x)) = contr q (u, upd j x) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [upd, contr]
  · simp [upd, contr, hi]

/-! ## The chain homotopy -/

/-- The natural operator determined by a model chain. -/
def Tq (tq : Ch (q + 1) (Q q)) : Ch q X →ₗ[ℤ] Ch (q + 1) X :=
  Finsupp.linearCombination ℤ fun c : Cu q X => push c tq

theorem Tq_single (tq : Ch (q + 1) (Q q)) (c : Cu q X) (r : ℤ) :
    Tq tq (Finsupp.single c r) = r • push c tq := by
  simp [Tq]

theorem push_Tq (tq : Ch (q + 1) (Q q)) (f : C(X, Y)) (z : Ch q X) :
    push f (Tq tq z) = Tq tq (push f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r => rw [Tq_single, map_smul, push_single, Tq_single, push_comp]

/-- The model chains. -/
def tt : (q : ℕ) → Ch (q + 1) (Q q)
  | 0 => 0
  | q + 1 => prism (contr (q + 1)) (Finsupp.single (ιq (q + 1)) 1 -
      Sd (Finsupp.single (ιq (q + 1)) 1) - Tq (tt q) (bd (Finsupp.single (ιq (q + 1)) 1)))

/-- The `T ∂` term. -/
def Tb : (q : ℕ) → Ch q X →ₗ[ℤ] Ch q X
  | 0 => 0
  | q + 1 => (Tq (tt q)).comp bd

theorem push_Tb (f : C(X, Y)) (z : Ch q X) : push f (Tb q z) = Tb q (push f z) := by
  cases q with
  | zero => simp [Tb]
  | succ q => simp only [Tb, LinearMap.comp_apply, push_Tq, push_bd]

theorem Tb_bd (z : Ch (q + 1) X) : Tb q (bd z) = 0 := by
  cases q with
  | zero => simp [Tb]
  | succ q => simp [Tb, bd_bd]

/-- The homotopy identity on the model. -/
def Model (q : ℕ) : Prop :=
  bd (tt q) + Tb q (Finsupp.single (ιq q) 1) -
    (Finsupp.single (ιq q) 1 - Sd (Finsupp.single (ιq q) 1)) ∈ Dg q (Q q)

theorem push_ιq (c : Cu q X) : push c (Finsupp.single (ιq q) 1) = Finsupp.single c 1 := by
  rw [push_single]; rfl

/-- **The homotopy identity**, from the model. -/
theorem spec_of_model (hM : Model q) (w : Ch q X) :
    bd (Tq (tt q) w) + Tb q w - (w - Sd w) ∈ Dg q X := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have : bd (Tq (tt q) (a + b)) + Tb q (a + b) - (a + b - Sd (a + b)) =
        (bd (Tq (tt q) a) + Tb q a - (a - Sd a)) + (bd (Tq (tt q) b) + Tb q b - (b - Sd b)) := by
      simp only [map_add]; abel
    rw [this]; exact Submodule.add_mem _ ha hb
  | single c r =>
    have hc := push_Dg c hM
    have : bd (Tq (tt q) (Finsupp.single c r)) + Tb q (Finsupp.single c r) -
        (Finsupp.single c r - Sd (Finsupp.single c r)) =
        r • push c (bd (tt q) + Tb q (Finsupp.single (ιq q) 1) -
          (Finsupp.single (ιq q) 1 - Sd (Finsupp.single (ιq q) 1))) := by
      have hs : Finsupp.single c r = r • Finsupp.single c 1 := by simp
      rw [hs]
      simp only [map_smul, map_sub, map_add, Tq_single, one_smul, push_Tb, push_ιq, push_Sd]
      cases q with
      | zero =>
        simp only [Tb, LinearMap.zero_apply, add_zero, smul_zero, push_bd, smul_sub,
          Finsupp.smul_single_one]
      | succ q => rw [push_bd]; simp only [smul_sub, smul_add]
    rw [this]
    exact Submodule.smul_mem _ _ hc

theorem model_zero : Model 0 := by
  simp only [Model, tt, map_zero, zero_add, Tb, LinearMap.zero_apply, Sd_zero, sub_self]
  exact Submodule.zero_mem _

theorem model_succ (hM : Model q) : Model (q + 1) := by
  set ι := Finsupp.single (ιq (q + 1)) (1 : ℤ)
  set R := ι - Sd ι - Tq (tt q) (bd ι) with hR
  have hbdR : bd R ∈ Dg q (Q (q + 1)) := by
    have h := spec_of_model hM (bd ι)
    rw [Tb_bd, add_zero, ← bd_Sd] at h
    have : bd R = -(bd (Tq (tt q) (bd ι)) - (bd ι - bd (Sd ι))) := by
      rw [hR, map_sub, map_sub]; abel
    rw [this]; exact Submodule.neg_mem _ h
  have htt : tt (q + 1) = prism (contr (q + 1)) R := rfl
  have hb := bd_prism_succ (contr (q + 1)) R
  rw [slice_contr_zero, slice_contr_one, push_id] at hb
  show bd (tt (q + 1)) + Tq (tt q) (bd ι) - (ι - Sd ι) ∈ _
  rw [htt, hb]
  have : R - push (ContinuousMap.const (Q (q + 1)) (0 : Q (q + 1))) R -
      prism (contr (q + 1)) (bd R) + Tq (tt q) (bd ι) - (ι - Sd ι) =
      -(push (ContinuousMap.const (Q (q + 1)) (0 : Q (q + 1))) R +
        prism (contr (q + 1)) (bd R)) := by
    rw [hR]; abel
  rw [this]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (push_const_Dg _ _) (prism_Dg _ hbdR))

theorem model (q : ℕ) : Model q := by
  induction q with
  | zero => exact model_zero
  | succ q ih => exact model_succ ih

/-! ## Degenerate cubes -/

/-- The model chain collapses with a coordinate. -/
def DC (q : ℕ) : Prop := ∀ j : Fin q, push (upd j) (tt q) ∈ Dg (q + 1) (Q q)

theorem push_tt_Dg (hD : DC q) {c : Cu q X} (hc : Degen c) : push c (tt q) ∈ Dg (q + 1) X := by
  obtain ⟨j, hj⟩ := hc
  rw [← degen_iff_comp_upd hj, push_comp]
  exact push_Dg c (hD j)

theorem Tq_Dg (hD : DC q) {z : Ch q X} (hz : z ∈ Dg q X) : Tq (tt q) z ∈ Dg (q + 1) X := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [Tq_single, one_smul]
    exact push_tt_Dg hD hc
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem dc_zero : DC 0 := fun j => j.elim0

theorem dc_succ (hD : DC q) : DC (q + 1) := by
  intro j
  set ι := Finsupp.single (ιq (q + 1)) (1 : ℤ)
  have hupd : push (upd j) ι = Finsupp.single (upd j) 1 := push_ιq _
  show push (upd j) (prism (contr (q + 1)) (ι - Sd ι - Tq (tt q) (bd ι))) ∈ _
  rw [push_prism (G := contr (q + 1)) (upd j) (upd_contr j)]
  refine prism_Dg _ ?_
  rw [map_sub, map_sub, push_Sd, push_Tq, push_bd, hupd]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (single_mem_Dg (degen_upd j) 1)
    (Sd_Dg (single_mem_Dg (degen_upd j) 1))) (Tq_Dg hD ?_)
  rw [bd_single, one_smul]
  exact bdryCu_mem_Dg (degen_upd j)

theorem dc (q : ℕ) : DC q := by
  induction q with
  | zero => exact dc_zero
  | succ q ih => exact dc_succ ih

/-- **Subdivision is homotopic to the identity on cycles**, modulo degenerate chains. -/
theorem sd_sub_mem_bnd {z : Ch q X} (hz : z ∈ cyc X q) : z - Sd z ∈ bnd q X := by
  have h := spec_of_model (model q) z
  have hTb : Tb q z ∈ Dg q X := by
    cases q with
    | zero => simp [Tb]
    | succ q => exact Tq_Dg (dc q) hz
  have : z - Sd z = bd (Tq (tt q) z) + (Tb q z - (bd (Tq (tt q) z) + Tb q z - (z - Sd z))) := by
    abel
  rw [this]
  exact Submodule.add_mem _ (bd_mem_bnd _)
    (Submodule.mem_sup_right (Submodule.sub_mem _ hTb h))

theorem sd_iter_sub_mem_bnd (m : ℕ) {z : Ch q X} (hz : z ∈ cyc X q) :
    z - Sd^[m] z ∈ bnd q X := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcyc : Sd^[m] z ∈ cyc X q := by
      have := Submodule.sub_mem _ hz (bnd_le_cyc ih)
      rwa [sub_sub_cancel] at this
    rw [Function.iterate_succ_apply']
    have := Submodule.add_mem _ ih (sd_sub_mem_bnd hcyc)
    rwa [sub_add_sub_cancel] at this

end SemialgMoments.CubHom
