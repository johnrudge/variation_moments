module

public import SemialgMoments.New.ArithVarNDefs

/-!
# Cubical chains to simplicial chains (Freudenthal subdivision)

A singular cube `c : [0,1]^n → ℂ^N` is cut into the `n!` simplices
`{t ∘ e⁻¹ : 1 ≥ t₀ ≥ ⋯ ≥ t_{n-1} ≥ 0}`, `e ∈ S_n`, each a singular simplex in the descending time
coordinates of the OAI library (`Betti.ordered`, faces `Betti.faceTM`, formula `faceTM_coord`).

* `thetaR c = Σ_e sign(e) [c(· ∘ e⁻¹)]`, extended additively as `thetaL`;
* `sbdry`: the simplicial boundary `Σ_j (-1)^j [σ ∘ d_j]`, with `d_j = sfm j`;
* **`sbdry_thetaL`**: `sbdry (thetaL Z) = - thetaL (bdry Z)`: the inner faces cancel in pairs
  (`e ↔ e · (k k+1)`), the faces `d_0`, `d_n` give the cube faces `x_i = 1`, `x_i = 0`.
-/

@[expose] public section
noncomputable section

open Equiv Finset
open scoped Classical

namespace SemialgMoments.CubeSimp

open SemialgMoments.ArithVar.VarN

variable {n N : ℕ}

/-- The `j`-th face of the time simplex (`faceTM_coord`). -/
def sfm (j : Fin (n + 2)) (t : Fin n → ℝ) : Fin (n + 1) → ℝ := fun k =>
  if k.castSucc < j then Fin.snoc (α := fun _ => ℝ) t 0 k else Fin.cons (α := fun _ => ℝ) 1 t k

theorem sfm_zero (t : Fin n → ℝ) : sfm 0 t = Fin.cons (α := fun _ => ℝ) 1 t := by
  funext k; simp [sfm, Fin.not_lt_zero]

theorem sfm_last (t : Fin n → ℝ) : sfm (Fin.last (n + 1)) t = Fin.snoc (α := fun _ => ℝ) t 0 := by
  funext k; simp [sfm, Fin.castSucc_lt_last]

theorem sfm_inner_swap (k : Fin n) (t : Fin n → ℝ) :
    sfm k.castSucc.succ t ∘ swap k.castSucc k.succ = sfm k.castSucc.succ t := by
  have h1 : sfm k.castSucc.succ t k.castSucc = t k := by
    simp only [sfm]
    rw [ite_eq_left (by rw [Fin.lt_def]; simp)]
    simp
  have h2 : sfm k.castSucc.succ t k.succ = t k := by
    simp only [sfm]
    rw [ite_eq_right (by rw [Fin.lt_def]; simp)]
    simp
  funext m
  simp only [Function.comp_apply]
  by_cases hm1 : m = k.castSucc
  · subst hm1; rw [swap_apply_left, h1, h2]
  by_cases hm2 : m = k.succ
  · subst hm2; rw [swap_apply_right, h1, h2]
  rw [swap_apply_of_ne_of_ne hm1 hm2]

/-! ### Permutations of `Fin (n + 1)` -/

/-- `0 ↦ i`, `j.succ ↦ i.succAbove (σ j)`. -/
def dsymm (i : Fin (n + 1)) (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  i.cycleRange.symm * Perm.decomposeFin.symm (0, σ)

theorem dsymm_zero (i : Fin (n + 1)) (σ : Perm (Fin n)) : dsymm i σ 0 = i := by
  simp [dsymm, Fin.cycleRange_symm_zero]

theorem dsymm_succ (i : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin n) :
    dsymm i σ j.succ = i.succAbove (σ j) := by
  simp [dsymm, Fin.cycleRange_symm_succ]

theorem sign_dsymm (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm.sign (dsymm i σ) = (-1) ^ (i : ℕ) * Perm.sign σ := by
  simp [dsymm, Fin.sign_cycleRange]

theorem dsymm_symm_self (i : Fin (n + 1)) (σ : Perm (Fin n)) : (dsymm i σ).symm i = 0 := by
  rw [Equiv.symm_apply_eq, dsymm_zero]

theorem dsymm_symm_succAbove (i : Fin (n + 1)) (σ : Perm (Fin n)) (m : Fin n) :
    (dsymm i σ).symm (i.succAbove m) = (σ.symm m).succ := by
  rw [Equiv.symm_apply_eq, dsymm_succ, Equiv.apply_symm_apply]

theorem dsymm_injective : Function.Injective fun p : Fin (n + 1) × Perm (Fin n) => dsymm p.1 p.2 := by
  rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
  simp only at h
  have hi : i = i' := by rw [← dsymm_zero i σ, h, dsymm_zero]
  subst hi
  have hσ : σ = σ' := by
    ext j
    have := congrArg (fun e : Perm (Fin (n + 1)) => e j.succ) h
    simp only [dsymm_succ] at this
    exact congrArg Fin.val (Fin.succAbove_right_injective this)
  rw [hσ]

/-- The bijection `Fin (n + 1) × S_n ≃ S_{n+1}`. -/
def dEquiv : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨dsymm_injective, by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

/-- The bijection twisted by the rotation: `last ↦ i`, `j.castSucc ↦ i.succAbove (σ j)`. -/
def dEquiv' : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  dEquiv.trans (Equiv.mulRight (finRotate (n + 1)))

theorem dEquiv'_apply (p : Fin (n + 1) × Perm (Fin n)) :
    dEquiv' p = dsymm p.1 p.2 * finRotate (n + 1) := rfl

theorem sign_dEquiv' (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm.sign (dEquiv' (i, σ)) = (-1) ^ (i : ℕ) * Perm.sign σ * (-1) ^ n := by
  rw [dEquiv'_apply, Perm.sign_mul, sign_dsymm, sign_finRotate]
  simp

theorem dEquiv'_symm_self (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    (dEquiv' (i, σ)).symm i = Fin.last n := by
  rw [Equiv.symm_apply_eq, dEquiv'_apply, Perm.mul_apply, finRotate_last, dsymm_zero]

theorem dEquiv'_symm_succAbove (i : Fin (n + 1)) (σ : Perm (Fin n)) (m : Fin n) :
    (dEquiv' (i, σ)).symm (i.succAbove m) = (σ.symm m).castSucc := by
  rw [Equiv.symm_apply_eq, dEquiv'_apply, Perm.mul_apply, finRotate_apply,
    Fin.coeSucc_eq_succ, dsymm_succ, Equiv.apply_symm_apply]

/-! ### The subdivision and the boundary -/

/-- The raw subdivision of one cube. -/
def thetaR (c : Cub n N) : Chain n N :=
  ∑ e : Perm (Fin n), ((Perm.sign e : ℤˣ) : ℤ) • Finsupp.single (fun t => c (t ∘ e.symm)) 1

/-- The subdivision of chains. -/
def thetaL : Chain n N →+ Chain n N :=
  Finsupp.liftAddHom fun c => zmultiplesHom (Chain n N) (thetaR c)

theorem thetaL_single (c : Cub n N) (k : ℤ) : thetaL (Finsupp.single c k) = k • thetaR c := by
  simp [thetaL, Finsupp.liftAddHom_apply_single]

/-- The simplicial boundary of one simplex. -/
def sbdryS (σ : Cub (n + 1) N) : Chain n N :=
  ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (fun t => σ (sfm j t)) 1

/-- The simplicial boundary. -/
def sbdry : Chain (n + 1) N →+ Chain n N :=
  Finsupp.liftAddHom fun σ => zmultiplesHom (Chain n N) (sbdryS σ)

theorem sbdry_single (σ : Cub (n + 1) N) (k : ℤ) :
    sbdry (Finsupp.single σ k) = k • sbdryS σ := by
  simp [sbdry, Finsupp.liftAddHom_apply_single]

/-- The term of the boundary of the subdivision at a face. -/
def faceSum (c : Cub (n + 1) N) (j : Fin (n + 2)) : Chain n N :=
  ∑ e : Perm (Fin (n + 1)),
    ((Perm.sign e : ℤˣ) : ℤ) • Finsupp.single (fun t => c (sfm j t ∘ e.symm)) 1

theorem sbdry_thetaR (c : Cub (n + 1) N) :
    sbdry (thetaR c) = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • faceSum c j := by
  simp only [thetaR, map_sum, map_zsmul, sbdry_single, one_smul, sbdryS, faceSum,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  congr 1; ring

theorem faceSum_inner (c : Cub (n + 1) N) (k : Fin n) : faceSum c k.castSucc.succ = 0 := by
  set s : Perm (Fin (n + 1)) := swap k.castSucc k.succ
  have hs : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  set F : Perm (Fin (n + 1)) → Chain n N := fun e =>
    ((Perm.sign e : ℤˣ) : ℤ) • Finsupp.single (fun t => c (sfm k.castSucc.succ t ∘ e.symm)) 1
  have hF : ∀ e, F (e * s) = - F e := fun e => by
    have hfun : (fun t => c (sfm k.castSucc.succ t ∘ (e * s).symm)) =
        fun t => c (sfm k.castSucc.succ t ∘ e.symm) := by
      funext t
      congr 1
      rw [show ((e * s).symm : Fin (n + 1) → Fin (n + 1)) = s ∘ e.symm by
        funext x; simp [s, Perm.mul_def, Equiv.symm_swap]]
      rw [← Function.comp_assoc, sfm_inner_swap]
    show ((Perm.sign (e * s) : ℤˣ) : ℤ) •
        Finsupp.single (fun t => c (sfm k.castSucc.succ t ∘ (e * s).symm)) 1 = - F e
    rw [hfun, Perm.sign_mul, Perm.sign_swap hs]
    simp only [F, Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul]
  have h1 : faceSum c k.castSucc.succ = ∑ e, F e := rfl
  have h2 : ∑ e, F e = ∑ e, F (e * s) := (Equiv.sum_comp (Equiv.mulRight s) F).symm
  simp only [hF, Finset.sum_neg_distrib] at h2
  rw [h1]
  exact self_eq_neg.1 h2

theorem faceSum_zero (c : Cub (n + 1) N) :
    faceSum c 0 = ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • thetaR (face i 1 c) := by
  rw [faceSum, ← Equiv.sum_comp dEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thetaR, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfun : (fun t => c (sfm 0 t ∘ (dsymm i σ).symm)) = fun t => face i 1 c (t ∘ σ.symm) := by
    funext t
    simp only [face]
    congr 1
    funext x
    rw [sfm_zero]
    refine Fin.succAboveCases i ?_ (fun m => ?_) x
    · simp [dsymm_symm_self]
    · simp [dsymm_symm_succAbove]
  show ((Perm.sign (dsymm i σ) : ℤˣ) : ℤ) •
      Finsupp.single (fun t => c (sfm 0 t ∘ (dsymm i σ).symm)) 1 = _
  rw [hfun, sign_dsymm, smul_smul]
  congr 1

theorem faceSum_last (c : Cub (n + 1) N) :
    faceSum c (Fin.last (n + 1)) =
      ((-1 : ℤ) ^ n) • ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • thetaR (face i 0 c) := by
  rw [faceSum, ← Equiv.sum_comp dEquiv', Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thetaR, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfun : (fun t => c (sfm (Fin.last (n + 1)) t ∘ (dEquiv' (i, σ)).symm)) =
      fun t => face i 0 c (t ∘ σ.symm) := by
    funext t
    simp only [face]
    congr 1
    funext x
    rw [sfm_last]
    refine Fin.succAboveCases i ?_ (fun m => ?_) x
    · simp [dEquiv'_symm_self]
    · simp [dEquiv'_symm_succAbove]
  rw [hfun, sign_dEquiv', smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **The subdivision anticommutes with the boundaries** (one cube). -/
theorem sbdry_thetaR_eq (c : Cub (n + 1) N) :
    sbdry (thetaR c) = - thetaL (bdryCube c) := by
  rw [sbdry_thetaR, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [faceSum_inner, smul_zero, Finset.sum_const_zero, zero_add]
  rw [Fin.succ_last, faceSum_last, faceSum_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_last,
    smul_smul, Finset.smul_sum]
  have h : (-1 : ℤ) ^ (n + 1) * (-1) ^ n = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩
  simp only [smul_smul, h]
  simp only [bdryCube, map_sum, map_zsmul, map_sub, thetaL_single, one_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

/-- **The subdivision anticommutes with the boundaries.** -/
theorem sbdry_thetaL (Z : Chain (n + 1) N) : sbdry (thetaL Z) = - thetaL (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add Z Z' h h' => rw [map_add, map_add, h, h', map_add, map_add, neg_add]
  | single c k =>
    rw [thetaL_single, map_zsmul, sbdry_thetaR_eq]
    simp [bdry, map_zsmul, smul_neg]

end SemialgMoments.CubeSimp
