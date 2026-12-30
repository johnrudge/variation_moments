module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Linear differential operators over a differential field

An abstract field `F` with an additive map `δ` satisfying the Leibniz rule, whose constants are
exactly the image of a field `k`.

* `wr_key`: the Wronskian lemma. If `u_j` are `k`-linearly independent and `a_j ∈ F`, with at most
  `K` of them nonzero, satisfy `∑_j a_j δ^i u_j = 0` for all `i < K`, then all `a_j = 0`.
* `sol_card_le`: the solutions of a monic operator of order `m` contain at most `m` linearly
  independent elements (the fact (F) of the manuscript, in a differential field).
* `exists_unique_monic`: a `k`-linearly independent family `u_1, …, u_d` is annihilated by a unique
  monic operator of order `d` (Lemma operators (1), existence and uniqueness).
* `ker_monic`: its solutions are exactly the `k`-span of the `u_j`.
* `monic_fixed`: the coefficients are fixed by every differential automorphism which preserves the
  span.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace SemialgMoments.DiffWr

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A derivation-like map: additive, Leibniz, constants exactly `k`. -/
structure DF (k F : Type*) [Field k] [Field F] [Algebra k F] where
  δ : F →+ F
  leib : ∀ x y, δ (x * y) = δ x * y + x * δ y
  const : ∀ x, δ x = 0 ↔ x ∈ Set.range (algebraMap k F)

variable (D : DF k F)

namespace DF

theorem map_one : D.δ 1 = 0 := (D.const 1).2 ⟨1, _root_.map_one _⟩

theorem map_alg (c : k) : D.δ (algebraMap k F c) = 0 := (D.const _).2 ⟨c, rfl⟩

theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → F) : D.δ (∑ i ∈ s, f i) = ∑ i ∈ s, D.δ (f i) :=
  _root_.map_sum D.δ f s

theorem iter_add (i : ℕ) (x y : F) : D.δ^[i] (x + y) = D.δ^[i] x + D.δ^[i] y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

theorem iter_zero (i : ℕ) : D.δ^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem iter_smul (i : ℕ) (c : k) (x : F) : D.δ^[i] (algebraMap k F c * x) =
    algebraMap k F c * D.δ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.leib, D.map_alg, zero_mul,
      zero_add, ih]

theorem iter_sum (i : ℕ) {ι : Type*} (s : Finset ι) (f : ι → F) :
    D.δ^[i] (∑ j ∈ s, f j) = ∑ j ∈ s, D.δ^[i] (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iter_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, iter_add, ih]

end DF

/-! ### The Wronskian lemma -/

/-- **The Wronskian lemma.** -/
theorem wr_key {ι : Type*} [Fintype ι] (u : ι → F) (hu : LinearIndependent k u) :
    ∀ (K : ℕ) (a : ι → F), (univ.filter fun j => a j ≠ 0).card ≤ K →
      (∀ i < K, ∑ j, a j * D.δ^[i] (u j) = 0) → a = 0 := by
  intro K
  induction K with
  | zero =>
    intro a ha _
    funext j
    by_contra hj
    have : j ∈ univ.filter fun j => a j ≠ 0 := by
      simp only [mem_filter, mem_univ, true_and]; exact hj
    have := card_pos.2 ⟨j, this⟩
    omega
  | succ K ih =>
    intro a ha heq
    by_contra hne
    obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    set b : ι → F := fun j => a j / a j₀ with hb
    have hbj₀ : b j₀ = 1 := div_self hj₀
    have hbeq : ∀ i < K + 1, ∑ j, b j * D.δ^[i] (u j) = 0 := by
      intro i hi
      have h := heq i hi
      have : ∑ j, b j * D.δ^[i] (u j) = (a j₀)⁻¹ * ∑ j, a j * D.δ^[i] (u j) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [hb]; field_simp
      rw [this, h, mul_zero]
    set c : ι → F := fun j => D.δ (b j) with hc
    have hsupp : (univ.filter fun j => c j ≠ 0) ⊆ (univ.filter fun j => a j ≠ 0).erase j₀ := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; apply hj; simp only [hc, hbj₀, D.map_one]
      · simp only [mem_filter, mem_univ, true_and]
        intro haj; apply hj; simp only [hc, hb, haj, zero_div, map_zero]
    have hcard : (univ.filter fun j => c j ≠ 0).card ≤ K := by
      have h1 := card_le_card hsupp
      rw [card_erase_of_mem (by simpa using hj₀)] at h1
      omega
    have hceq : ∀ i < K, ∑ j, c j * D.δ^[i] (u j) = 0 := by
      intro i hi
      have h1 := congrArg D.δ (hbeq i (by omega))
      rw [map_zero, D.map_sum] at h1
      have h2 := hbeq (i + 1) (by omega)
      simp only [D.leib] at h1
      rw [sum_add_distrib] at h1
      have h3 : ∑ j, b j * D.δ (D.δ^[i] (u j)) = 0 := by
        rw [← h2]; refine sum_congr rfl fun j _ => ?_
        rw [Function.iterate_succ_apply']
      rw [h3, add_zero] at h1
      exact h1
    have hc0 := ih c hcard hceq
    have hconst : ∀ j, ∃ β : k, algebraMap k F β = b j := fun j =>
      (D.const (b j)).1 (congrFun hc0 j)
    choose β hβ using hconst
    have h0 := hbeq 0 (by omega)
    simp only [Function.iterate_zero, id] at h0
    have hlin : ∑ j, β j • u j = 0 := by
      rw [← h0]; refine sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, hβ]
    have := (Fintype.linearIndependent_iff.1 hu) β hlin j₀
    have h1 : algebraMap k F (β j₀) = 1 := (hβ j₀).trans hbj₀
    rw [this, map_zero] at h1
    exact zero_ne_one h1

/-- The Wronskian matrix `W i j = δ^i u_j`. -/
def wr {d : ℕ} (u : Fin d → F) : Matrix (Fin d) (Fin d) F := fun i j => D.δ^[i] (u j)

theorem wr_isUnit {d : ℕ} (u : Fin d → F) (hu : LinearIndependent k u) : IsUnit (wr D u) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h := wr_key D u hu d (a - b) (by
    calc _ ≤ (univ : Finset (Fin d)).card := card_le_card (filter_subset _ _)
      _ = d := by simp) (fun i hi => ?_)
  · exact sub_eq_zero.1 h
  · have := congrFun hab ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, wr] at this
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← this]; refine sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply]; ring

/-! ### Monic operators -/

/-- The monic operator `δ^d + ∑ c_i δ^i`. -/
def app {d : ℕ} (c : Fin d → F) (y : F) : F := D.δ^[d] y + ∑ i, c i * D.δ^[i] y

theorem app_add {d : ℕ} (c : Fin d → F) (x y : F) : app D c (x + y) = app D c x + app D c y := by
  simp only [app, D.iter_add, mul_add, sum_add_distrib]; ring

theorem app_smul {d : ℕ} (c : Fin d → F) (a : k) (y : F) :
    app D c (algebraMap k F a * y) = algebraMap k F a * app D c y := by
  simp only [app, D.iter_smul, mul_add, mul_sum]
  congr 1; refine sum_congr rfl fun i _ => ?_; ring

theorem app_zero {d : ℕ} (c : Fin d → F) : app D c 0 = 0 := by
  simp [app, D.iter_zero]

/-- The kernel of a monic operator, as a `k`-subspace. -/
def ker {d : ℕ} (c : Fin d → F) : Submodule k F where
  carrier := {y | app D c y = 0}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [app_add, hx, hy, add_zero]
  zero_mem' := app_zero D c
  smul_mem' a y hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [Algebra.smul_def, app_smul, hy, mul_zero]

/-- **(F)**: a monic operator of order `m` has no `m + 1` independent solutions. -/
theorem sol_card_lt {m : ℕ} (a : Fin m → F) (y : Fin (m + 1) → F) (hy : LinearIndependent k y)
    (hsol : ∀ j, app D a (y j) = 0) : False := by
  have hU := wr_isUnit D y hy
  rw [← Matrix.vecMul_injective_iff_isUnit] at hU
  set e : Fin (m + 1) → F := Fin.snoc a 1 with he
  have h1 : Matrix.vecMul e (wr D y) = Matrix.vecMul 0 (wr D y) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, wr, Pi.zero_apply, zero_mul, sum_const_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [he, Fin.snoc_castSucc, Fin.snoc_last, one_mul, Fin.val_last, Fin.val_castSucc]
    have := hsol j
    simp only [app] at this
    linear_combination this
  have h2 := congrFun (hU h1) (Fin.last m)
  simp [he] at h2

theorem sol_card_le {m : ℕ} (a : Fin m → F) {ι : Type*} [Fintype ι] (y : ι → F)
    (hy : LinearIndependent k y) (hsol : ∀ j, app D a (y j) = 0) : Fintype.card ι ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨f⟩ : Nonempty (Fin (m + 1) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact sol_card_lt D a (y ∘ f) (hy.comp f f.injective) (fun j => hsol (f j))

theorem app_eq_wr {d : ℕ} (c : Fin d → F) (u : Fin d → F) (j : Fin d) :
    app D c (u j) = D.δ^[d] (u j) + ((wr D u).transpose.mulVec c) j := by
  simp only [app, Matrix.mulVec, dotProduct, Matrix.transpose_apply, wr]
  congr 1; refine sum_congr rfl fun i _ => ?_; ring

/-- **Lemma operators (1), existence and uniqueness.** -/
theorem exists_unique_monic {d : ℕ} (u : Fin d → F) (hu : LinearIndependent k u) :
    ∃! c : Fin d → F, ∀ j, app D c (u j) = 0 := by
  have hU := wr_isUnit D u hu
  have hT : IsUnit (wr D u).transpose := (Matrix.isUnit_transpose _).2 hU
  have hdet : IsUnit (wr D u).transpose.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  set r : Fin d → F := fun j => -D.δ^[d] (u j) with hr
  refine ⟨(wr D u).transpose⁻¹.mulVec r, fun j => ?_, fun c' hc' => ?_⟩
  · rw [app_eq_wr, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, hr]
    ring
  · have hinj := (Matrix.mulVec_injective_iff_isUnit (A := (wr D u).transpose)).2 hT
    apply hinj
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    funext j
    have := hc' j
    rw [app_eq_wr] at this
    rw [hr]; simp only
    linear_combination this

/-- **Lemma operators (1)**: the solutions are exactly the span. -/
theorem ker_monic {d : ℕ} (u : Fin d → F) (hu : LinearIndependent k u) (c : Fin d → F)
    (hc : ∀ j, app D c (u j) = 0) : ker D c = Submodule.span k (Set.range u) := by
  apply le_antisymm
  · intro y hy
    by_contra hns
    have hind : LinearIndependent k (Fin.cons y u : Fin (d + 1) → F) :=
      linearIndependent_finCons.2 ⟨hu, hns⟩
    refine sol_card_lt D c _ hind fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hy
    · simp only [Fin.cons_succ]; exact hc j
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hc j

/-- `σ` commutes with the operator. -/
theorem app_map (σ : F ≃+* F) (hσ : ∀ x, σ (D.δ x) = D.δ (σ x)) {d : ℕ} (c : Fin d → F) (y : F) :
    σ (app D c y) = app D (fun i => σ (c i)) (σ y) := by
  have hit : ∀ i x, σ (D.δ^[i] x) = D.δ^[i] (σ x) := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hσ, ih]
  simp only [app, map_add, map_sum, map_mul, hit]

/-- **The coefficients are fixed** by differential automorphisms preserving the span. -/
theorem monic_fixed {d : ℕ} (u : Fin d → F) (hu : LinearIndependent k u) (c : Fin d → F)
    (hc : ∀ j, app D c (u j) = 0) (σ : F ≃+* F) (hσ : ∀ x, σ (D.δ x) = D.δ (σ x))
    (hσk : ∀ a : k, σ (algebraMap k F a) = algebraMap k F a)
    (hσU : ∀ j, σ (u j) ∈ Submodule.span k (Set.range u)) : (fun i => σ (c i)) = c := by
  set U := Submodule.span k (Set.range u)
  have hσlin : ∀ (a : k) (x : F), σ (a • x) = a • σ x := by
    intro a x; rw [Algebra.smul_def, Algebra.smul_def, map_mul, hσk]
  have hmapU : ∀ x ∈ U, σ x ∈ U := by
    intro x hx
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
    rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [hσlin]; exact U.smul_mem _ (hσU j)
  let f : U →ₗ[k] U :=
    { toFun := fun x => ⟨σ (x : F), hmapU x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add σ (x : F) (y : F))
      map_smul' := fun a x => Subtype.ext (hσlin a (x : F)) }
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range u)
  have hfs := LinearMap.injective_iff_surjective.1 hf
  obtain ⟨c', hc'⟩ := exists_unique_monic D u hu
  have h1 : c = c' := hc'.2 c hc
  refine (hc'.2 _ fun j => ?_).trans h1.symm
  obtain ⟨x, hx⟩ := hfs ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hxσ : σ x = u j := congrArg Subtype.val hx
  have hxker : app D c x = 0 := by
    have : (x : F) ∈ ker D c := by rw [ker_monic D u hu c hc]; exact x.2
    exact this
  rw [← hxσ, ← app_map D σ hσ, hxker, map_zero]

end SemialgMoments.DiffWr
