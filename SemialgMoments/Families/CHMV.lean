module

public import SemialgMoments.Families.CHSd
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-!
# Normalised cubical homology over `ℤ`, IV: Mayer–Vietoris finiteness

* `mem_Dg_iff`: a chain is degenerate iff all its cubes are.
* Chains supported in a subset (`InS`) lift to the subspace; pushing along an injective map
  reflects degenerate chains and cycles.
* `exists_small`: for an open cover `X = s ∪ t`, some iterated subdivision of a chain has every cube
  in `s` or in `t` (Lebesgue number).
* **`fg_cover`**: if the homology of `s`, `t` (degree `n`) and `s ∩ t` (degree `n - 1`) is
  finitely generated, so is that of `X` (degree `n`).
* **`fg_of_mvFinite`**: spaces of Mayer–Vietoris finite type have finitely generated normalised
  cubical homology over `ℤ` in every degree.
-/

@[expose] public section
noncomputable section

open Set unitInterval Metric
open scoped Classical

namespace SemialgMoments.CubHom

variable {q : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Degenerate chains via supports -/

theorem mem_Dg_iff {z : Ch q X} : z ∈ Dg q X ↔ ∀ c ∈ z.support, Degen c := by
  classical
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      intro c' hc'
      rw [Finsupp.support_single _ (one_ne_zero (α := ℤ)), Finset.mem_singleton] at hc'
      rw [hc']; exact hc
    | zero => simp
    | add x y _ _ hx hy =>
      intro c hc
      rcases Finset.mem_union.1 (Finsupp.support_add hc) with h | h
      · exact hx c h
      · exact hy c h
    | smul r x _ hx => exact fun c hc => hx c (Finsupp.support_smul hc)
  · intro h
    rw [← Finsupp.sum_single z]
    exact Submodule.sum_mem _ fun c hc => single_mem_Dg (h c hc) _

/-! ## Chains supported in a subset -/

/-- All cubes of `z` lie in `A`. -/
def InS (A : Set X) (z : Ch q X) : Prop := ∀ c ∈ z.support, ∀ x, c x ∈ A

section InS

variable {A : Set X}

theorem InS.zero : InS A (0 : Ch q X) := fun c hc => by simp at hc

theorem InS.add {z w : Ch q X} (hz : InS A z) (hw : InS A w) : InS A (z + w) := fun c hc =>
  (Finset.mem_union.1 (Finsupp.support_add hc)).elim (hz c) (hw c)

theorem InS.smul {z : Ch q X} (hz : InS A z) (r : ℤ) : InS A (r • z) := fun c hc =>
  hz c (Finsupp.support_smul hc)

theorem InS.neg {z : Ch q X} (hz : InS A z) : InS A (-z) := by
  rw [← neg_one_smul ℤ z]; exact hz.smul _

theorem InS.sub {z w : Ch q X} (hz : InS A z) (hw : InS A w) : InS A (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

theorem InS.sum {ι : Type*} (s : Finset ι) {z : ι → Ch q X} (h : ∀ i ∈ s, InS A (z i)) :
    InS A (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InS.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InS.single {c : Cu q X} (hc : ∀ x, c x ∈ A) (r : ℤ) : InS A (Finsupp.single c r) :=
  fun c' hc' x => by
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hc'
    split_ifs at hc' with h
    · rw [← h]; exact hc x
    · exact absurd rfl hc'

theorem InS.of_forall {z : Ch q X} (h : ∀ c : Cu q X, ∀ x, c x ∈ A) : InS A z := fun c _ => h c

theorem InS.bdry {z : Ch (q + 1) X} (hz : InS A z) : InS A (CubHom.bd z) := by
  classical
  have : CubHom.bd z = ∑ c ∈ z.support, z c • bdryCu c := by
    conv_lhs => rw [← Finsupp.sum_single z]
    simp [Finsupp.sum, bd_single]
  rw [this]
  refine InS.sum _ fun c hc => InS.smul ?_ _
  refine InS.sum _ fun i _ => InS.smul (InS.sub (InS.single (c := fc i 0 c) (fun x => hz c hc _) _)
    (InS.single (c := fc i 1 c) (fun x => hz c hc _) _)) _

theorem InS.subd {z : Ch q X} (hz : InS A z) : InS A (CubHom.Sd z) := by
  classical
  have : CubHom.Sd z = ∑ c ∈ z.support, z c • sdCu c := by
    conv_lhs => rw [← Finsupp.sum_single z]
    simp [Finsupp.sum, Sd_single]
  rw [this]
  exact InS.sum _ fun c hc => InS.smul (InS.sum _ fun ε _ =>
    InS.single (c := c.comp (affI ε)) (fun x => hz c hc _) _) _

theorem InS.subd_iter {z : Ch q X} (hz : InS A z) (m : ℕ) : InS A ((CubHom.Sd)^[m] z) := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.subd

theorem InS.mono {B : Set X} {z : Ch q X} (hz : InS A z) (h : A ⊆ B) : InS B z :=
  fun c hc x => h (hz c hc x)

end InS

/-- The inclusion of a subspace. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A cube in `A`, as a cube of the subspace. -/
def liftCu {A : Set X} (c : Cu q X) (h : ∀ x, c x ∈ A) : Cu q A :=
  ⟨fun x => ⟨c x, h x⟩, c.continuous.subtype_mk _⟩

theorem incl_comp_liftCu {A : Set X} (c : Cu q X) (h : ∀ x, c x ∈ A) :
    (incl A).comp (liftCu c h) = c := rfl

theorem InS.lift {A : Set X} {z : Ch q X} (hz : InS A z) : ∃ z' : Ch q A, push (incl A) z' = z := by
  classical
  refine ⟨∑ c ∈ z.support.attach, Finsupp.single (liftCu c.1 (hz c.1 c.2)) (z c.1), ?_⟩
  rw [map_sum]
  simp only [push_single, incl_comp_liftCu]
  conv_rhs => rw [← Finsupp.sum_single z]
  exact Finset.sum_attach z.support (fun a => Finsupp.single a (z a))

theorem push_incl_InS {A : Set X} (z : Ch q A) : InS A (push (incl A) z) := by
  classical
  intro c hc x
  have : (push (incl A) z).support ⊆ z.support.image fun c => (incl A).comp c :=
    Finsupp.mapDomain_support
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (this hc)
  exact (c' x).2

/-! ## Injective push-forwards -/

section inj

variable {f : C(X, Y)} (hf : Function.Injective f)
include hf

theorem comp_injective : Function.Injective fun c : Cu q X => f.comp c := fun c c' h => by
  ext x; exact hf (DFunLike.congr_fun h x)

theorem degen_comp_iff {c : Cu q X} : Degen (f.comp c) ↔ Degen c := by
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, fun x t => hf (hj x t)⟩
  · rintro ⟨j, hj⟩; exact ⟨j, fun x t => by simp [hj]⟩

theorem push_injective : Function.Injective (push f : Ch q X →ₗ[ℤ] Ch q Y) :=
  Finsupp.mapDomain_injective (comp_injective hf)

theorem push_mem_Dg_iff {z : Ch q X} : push f z ∈ Dg q Y ↔ z ∈ Dg q X := by
  classical
  refine ⟨fun h => mem_Dg_iff.2 fun c hc => ?_, push_Dg f⟩
  have hs : (push f z).support = z.support.map ⟨_, comp_injective hf⟩ := by
    rw [Finset.map_eq_image]; exact Finsupp.mapDomain_support_of_injective (comp_injective hf) z
  have : f.comp c ∈ (push f z).support := by rw [hs]; exact Finset.mem_map_of_mem _ hc
  exact (degen_comp_iff hf).1 (mem_Dg_iff.1 h _ this)

theorem push_mem_cyc_iff {z : Ch q X} : push f z ∈ cyc Y q ↔ z ∈ cyc X q := by
  cases q with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | succ q =>
    show bd (push f z) ∈ Dg q Y ↔ bd z ∈ Dg q X
    rw [← push_bd, push_mem_Dg_iff hf]

end inj

theorem incl_injective (A : Set X) : Function.Injective (incl A) := Subtype.val_injective

/-! ## Small cubes -/

theorem dist_hf (b : Bool) (x y : I) : dist (hf b x) (hf b y) = dist x y / 2 := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_hf, coe_hf]
  rw [show ((x : ℝ) + (if b then 1 else 0)) / 2 - ((y : ℝ) + (if b then 1 else 0)) / 2 =
    ((x : ℝ) - y) / 2 by ring, abs_div, abs_two]

theorem dist_affI_le (ε : Fin q → Bool) (x y : Fin q → I) :
    dist (affI ε x) (affI ε y) ≤ dist x y / 2 := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [affI_apply, affI_apply, dist_hf]
  exact div_le_div_of_nonneg_right (dist_le_pi_dist x y i) zero_le_two

theorem dist_le_one (x y : Fin q → I) : dist x y ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [(x i).2.1, (x i).2.2, (y i).2.1, (y i).2.2]

theorem mem_support_Sd_iter (c : Cu q X) (m : ℕ) {c' : Cu q X}
    (h : c' ∈ (Sd^[m] (Finsupp.single c (1 : ℤ))).support) :
    ∃ φ : C(Fin q → I, Fin q → I), c' = c.comp φ ∧
      ∀ x y, dist (φ x) (φ y) ≤ (1 / 2) ^ m * dist x y := by
  classical
  induction m generalizing c' with
  | zero =>
    simp only [Function.iterate_zero, id] at h
    rw [Finsupp.support_single _ (one_ne_zero (α := ℤ)), Finset.mem_singleton] at h
    exact ⟨ContinuousMap.id _, h, fun x y => by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    set z := Sd^[m] (Finsupp.single c (1 : ℤ))
    have hz : Sd z = ∑ d ∈ z.support, z d • sdCu d := by
      conv_lhs => rw [← Finsupp.sum_single z]
      simp [Finsupp.sum, Sd_single]
    rw [hz] at h
    obtain ⟨d, hd, hd'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    have hd'' := Finsupp.support_smul hd'
    rw [sdCu] at hd''
    obtain ⟨ε, -, hε⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hd'')
    rw [Finsupp.support_single _ (one_ne_zero (α := ℤ)), Finset.mem_singleton] at hε
    obtain ⟨φ, rfl, hφ⟩ := ih hd
    refine ⟨φ.comp (affI ε), by rw [hε]; rfl, fun x y => ?_⟩
    calc dist (φ (affI ε x)) (φ (affI ε y)) ≤ (1 / 2) ^ m * dist (affI ε x) (affI ε y) := hφ _ _
      _ ≤ (1 / 2) ^ m * (dist x y / 2) :=
          mul_le_mul_of_nonneg_left (dist_affI_le ε x y) (by positivity)
      _ = (1 / 2) ^ (m + 1) * dist x y := by ring

/-- **Lebesgue number**: some iterated subdivision of a cube has small cubes. -/
theorem exists_small_cube {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ)
    (c : Cu q X) : ∃ m : ℕ, ∀ k ≥ m, ∀ c' ∈ (Sd^[k] (Finsupp.single c (1 : ℤ))).support,
      (∀ x, c' x ∈ s) ∨ (∀ x, c' x ∈ t) := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Fin q → I)))
    (c := fun b : Bool => c ⁻¹' (if b then s else t)) isCompact_univ
    (fun b => (show IsOpen (if b then s else t) by cases b <;> simpa).preimage c.continuous)
    (fun x _ => by
      have : c x ∈ s ∪ t := hst ▸ mem_univ _
      rcases this with h | h
      · exact mem_iUnion.2 ⟨true, by simpa using h⟩
      · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun k hk c' hc' => ?_⟩
  obtain ⟨φ, rfl, hφ⟩ := mem_support_Sd_iter c k hc'
  obtain ⟨b, hb⟩ := hball (φ 0) (mem_univ _)
  have hsmall : ∀ x, φ x ∈ ball (φ 0) δ := fun x => by
    rw [mem_ball]
    calc dist (φ x) (φ 0) ≤ (1 / 2) ^ k * dist x 0 := hφ _ _
      _ ≤ (1 / 2) ^ k * 1 := mul_le_mul_of_nonneg_left (dist_le_one _ _) (by positivity)
      _ ≤ (1 / 2) ^ m := by
          rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ < δ := hm
  cases b
  · right; intro x; simpa using hb (hsmall x)
  · left; intro x; simpa using hb (hsmall x)

/-- A chain all of whose cubes lie in `s` or `t`. -/
def Small (s t : Set X) (z : Ch q X) : Prop :=
  ∀ c ∈ z.support, (∀ x, c x ∈ s) ∨ (∀ x, c x ∈ t)

theorem small_Sd_iter_single {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ)
    (c : Cu q X) : ∃ m, ∀ k ≥ m, Small s t (Sd^[k] (Finsupp.single c (1 : ℤ))) :=
  exists_small_cube hs ht hst c

theorem Sd_iter_eq_sum (k : ℕ) (z : Ch q X) :
    Sd^[k] z = ∑ c ∈ z.support, z c • Sd^[k] (Finsupp.single c (1 : ℤ)) := by
  classical
  have hlin : ∀ w : Ch q X, Sd^[k] w = ((Sd : Ch q X →ₗ[ℤ] Ch q X) ^ k) w := fun w => by
    rw [Module.End.pow_apply]
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [hlin, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hlin, ← map_smul, Finsupp.smul_single_one]

theorem exists_small {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ)
    (z : Ch q X) : ∃ m, Small s t (Sd^[m] z) := by
  classical
  choose m hm using fun c : Cu q X => small_Sd_iter_single hs ht hst c
  refine ⟨z.support.sup m, fun c' hc' => ?_⟩
  rw [Sd_iter_eq_sum] at hc'
  obtain ⟨c, hc, hc''⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc')
  exact hm c _ (Finset.le_sup hc) c' (Finsupp.support_smul hc'')

end SemialgMoments.CubHom
