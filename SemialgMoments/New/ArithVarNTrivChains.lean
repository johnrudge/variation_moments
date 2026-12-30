module

public import SemialgMoments.New.ArithVarNDefs

/-!
# Cubical chains: `∂∂ = 0`, push-forwards and prisms

General facts about the smooth cubical chains of `New/ArithVarNDefs.lean`, used to transport
chains along an isotopy (`New/ArithVarNTrivHyp.lean`):

* `bdry_bdry`: `∂ ∘ ∂ = 0` (the faces `face j δ (face i ε c)` cancel in pairs, via the involution
  `(i, j) ↦ (i.succAbove j, j.predAbove i)`).
* `push f`: the push-forward of chains along a map `f : ℂ^N → ℂ^N`; it commutes with `∂`.
* `prism H`: the prism over a homotopy `H : ℝ → ℂ^N → ℂ^N` (the new coordinate is the first one),
  with `∂ (prism H Z) = push (H 0) Z - push (H 1) Z - prism H (∂ Z)` (`bdry_prism`).
* `mem_support_bdry`: every cube of `∂ Z` is a face of a cube of `Z`.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.ArithVar.VarN

namespace TrivChains

/-! ## Basic boundary lemmas -/

theorem bdry_single' {q N : ℕ} (c : Cub (q + 1) N) (n : ℤ) :
    bdry (Finsupp.single c n) = n • bdryCube c := by
  simp [bdry, Finsupp.liftAddHom_apply_single]

/-- The value of a face parameter. -/
def ev (b : Bool) : ℝ := if b then 1 else 0

/-- The sign of a face parameter. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

theorem bdryCube_eq_sum {q N : ℕ} (c : Cub (q + 1) N) :
    bdryCube c = ∑ p : Fin (q + 1) × Bool,
      ((-1 : ℤ) ^ (p.1 : ℕ) * sg p.2) • Finsupp.single (face p.1 (ev p.2) c) 1 := by
  rw [bdryCube, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, sg, ev, ite_true, ite_false]
  rw [smul_sub, mul_neg, mul_one, neg_smul, sub_eq_add_neg, add_comm]
  norm_num

/-! ## `∂∂ = 0` -/

theorem insertNth_insertNth {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (ε δ : ℝ)
    (x : Fin n → ℝ) :
    (Fin.insertNth i ε (Fin.insertNth j δ x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) =
      Fin.insertNth (i.succAbove j) δ (Fin.insertNth (j.predAbove i) ε x : Fin (n + 1) → ℝ) := by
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

theorem face_face {q N : ℕ} (c : Cub (q + 2) N) (i : Fin (q + 2)) (j : Fin (q + 1)) (ε δ : ℝ) :
    face j δ (face i ε c) = face (j.predAbove i) ε (face (i.succAbove j) δ c) := by
  funext x
  simp only [face]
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

theorem bdry_bdryCube {q N : ℕ} (c : Cub (q + 2) N) : bdry (bdryCube c) = 0 := by
  classical
  set T : Fin (q + 2) × Fin (q + 1) × Bool × Bool → Chain q N := fun p =>
    ((-1 : ℤ) ^ ((p.1 : ℕ) + p.2.1) * (sg p.2.2.1 * sg p.2.2.2)) •
      Finsupp.single (face p.2.1 (ev p.2.2.2) (face p.1 (ev p.2.2.1) c)) 1 with hT
  have hexp : bdry (bdryCube c) = ∑ p, T p := by
    rw [bdryCube_eq_sum, map_sum]
    simp only [map_zsmul, bdry_single', bdryCube_eq_sum, Finset.smul_sum, smul_smul]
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
    rw [← face_face, neg_one_pow_swap, ← add_smul]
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

/-- **`∂ ∘ ∂ = 0`.** -/
theorem bdry_bdry {q N : ℕ} (e : Chain (q + 2) N) : bdry (bdry e) = 0 := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single c n => rw [bdry_single', map_zsmul, bdry_bdryCube, smul_zero]

/-! ## Faces in the support of a boundary -/

theorem mem_support_bdryCube {q N : ℕ} {c : Cub (q + 1) N} {c' : Cub q N}
    (h : c' ∈ (bdryCube c).support) : ∃ i, ∃ b : Bool, c' = face i (ev b) c := by
  classical
  rw [bdryCube_eq_sum] at h
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  have := Finsupp.support_single_subset (Finsupp.support_smul hp)
  rw [Finset.mem_singleton] at this
  exact ⟨p.1, p.2, this⟩

theorem mem_support_bdry {q N : ℕ} {Z : Chain (q + 1) N} {c' : Cub q N}
    (h : c' ∈ (bdry Z).support) : ∃ c ∈ Z.support, ∃ i, ∃ b : Bool, c' = face i (ev b) c := by
  classical
  have hb : bdry Z = ∑ c ∈ Z.support, Z c • bdryCube c := by
    simp [bdry, Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [hb] at h
  obtain ⟨c, hc, hc'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  exact ⟨c, hc, mem_support_bdryCube (Finsupp.support_smul hc')⟩

theorem ev_mem (b : Bool) : ev b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [ev]

theorem insertNth_mem_cube {q : ℕ} (i : Fin (q + 1)) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    {x : Fin q → ℝ} (hx : x ∈ cube q) :
    (Fin.insertNth i ε x : Fin (q + 1) → ℝ) ∈ cube (q + 1) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m₁, rfl⟩
    · simpa using hε.1
    · simpa using hx.1 m₁
  · rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m₁, rfl⟩
    · simpa using hε.2
    · simpa using hx.2 m₁

theorem contDiff_face {q N : ℕ} {c : Cub (q + 1) N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (i : Fin (q + 1)) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (face i ε c) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin q → ℝ => (Fin.insertNth i ε x : Fin (q + 1) → ℝ)) := by
    refine contDiff_pi.2 fun m => ?_
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m₁, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]; exact contDiff_apply ℝ ℝ m₁
  exact hc.comp hl

/-- A boundary has its cubes among the faces of the cubes, so it lies wherever the
`(ev b)`-faces of the cubes lie. -/
theorem suppIn_bdry {q N : ℕ} {Z : Chain (q + 1) N} {S : Set (Fin N → ℂ)}
    (hs : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    (hS : ∀ c ∈ Z.support, ∀ i, ∀ b : Bool, ∀ x ∈ cube q, face i (ev b) c x ∈ S) :
    SuppIn (bdry Z) S := by
  intro c' hc'
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  exact ⟨contDiff_face (hs c hc) i _, fun x hx => hS c hc i b x hx⟩

/-! ## Push-forward -/

/-- The push-forward of chains along `f`. -/
def push {q N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) : Chain q N →+ Chain q N :=
  Finsupp.mapDomain.addMonoidHom fun c => f ∘ c

theorem push_single {q N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) (n : ℤ) :
    push f (Finsupp.single c n) = Finsupp.single (f ∘ c) n := by
  simp [push]

theorem push_id {q N : ℕ} (Z : Chain q N) : push id Z = Z := by
  simp [push]

theorem mem_support_push {q N : ℕ} {f : (Fin N → ℂ) → (Fin N → ℂ)} {Z : Chain q N}
    {c' : Cub q N} (h : c' ∈ (push f Z).support) : ∃ c ∈ Z.support, c' = f ∘ c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_comp {q N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub (q + 1) N) (i : Fin (q + 1))
    (ε : ℝ) : face i ε (f ∘ c) = f ∘ face i ε c := rfl

theorem push_bdry {q N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain (q + 1) N) :
    push f (bdry Z) = bdry (push f Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c n =>
    rw [bdry_single', push_single, bdry_single', map_zsmul]
    congr 1
    simp [bdryCube, map_sum, map_zsmul, map_sub, push_single, face_comp]

/-! ## Prisms -/

/-- The prism cube `(t, x) ↦ H t (c x)`. -/
def prismCube {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) : Cub (q + 1) N :=
  fun v => H (v 0) (c (Fin.tail v))

/-- The prism over a homotopy `H`. -/
def prism {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) : Chain q N →+ Chain (q + 1) N :=
  Finsupp.mapDomain.addMonoidHom (prismCube H)

theorem prism_single {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N) (n : ℤ) :
    prism H (Finsupp.single c n) = Finsupp.single (prismCube H c) n := by
  simp [prism]

theorem mem_support_prism {q N : ℕ} {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)} {Z : Chain q N}
    {c' : Cub (q + 1) N} (h : c' ∈ (prism H Z).support) : ∃ c ∈ Z.support, c' = prismCube H c := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  exact ⟨c, hc, rfl⟩

theorem face_zero_prismCube {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub q N)
    (ε : ℝ) : face 0 ε (prismCube H c) = H ε ∘ c := by
  funext x
  simp [face, prismCube, Fin.insertNth_zero']

theorem face_succ_prismCube {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub (q + 1) N)
    (j : Fin (q + 1)) (ε : ℝ) :
    face j.succ ε (prismCube H c) = prismCube H (face j ε c) := by
  funext x
  simp only [face, prismCube]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
  simp

theorem bdryCube_prismCube {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (c : Cub (q + 1) N) :
    bdryCube (prismCube H c) = Finsupp.single (H 0 ∘ c) 1 - Finsupp.single (H 1 ∘ c) 1 -
      prism H (bdryCube c) := by
  rw [bdryCube, Fin.sum_univ_succ, face_zero_prismCube, face_zero_prismCube]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, face_succ_prismCube]
  rw [bdryCube, map_sum, sub_eq_add_neg _ (∑ _, _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_sub, prism_single, prism_single, pow_succ, ← neg_smul]
  congr 1
  ring

/-- **The prism formula**: `∂ (prism H Z) = H₀ Z - H₁ Z - prism H (∂ Z)`. -/
theorem bdry_prism {q N : ℕ} (H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain (q + 1) N) :
    bdry (prism H Z) = push (H 0) Z - push (H 1) Z - prism H (bdry Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single c n =>
    rw [prism_single, bdry_single', bdryCube_prismCube, push_single, push_single, bdry_single',
      map_zsmul]
    rw [smul_sub, smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one]

theorem contDiff_prismCube {q N : ℕ} {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin N → ℂ) => H p.1 p.2) {c : Cub q N}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) : ContDiff ℝ (⊤ : ℕ∞) (prismCube H c) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 1) → ℝ => v 0 := contDiff_apply ℝ ℝ 0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 1) → ℝ => Fin.tail v :=
    contDiff_pi.2 fun m => contDiff_apply ℝ ℝ m.succ
  exact hH.comp (h1.prodMk (hc.comp h2))

theorem tail_mem_cube {q : ℕ} {v : Fin (q + 1) → ℝ} (hv : v ∈ cube (q + 1)) :
    Fin.tail v ∈ cube q :=
  ⟨fun m => hv.1 m.succ, fun m => hv.2 m.succ⟩

theorem zero_mem_Icc_of_cube {q : ℕ} {v : Fin (q + 1) → ℝ} (hv : v ∈ cube (q + 1)) :
    v 0 ∈ Icc (0 : ℝ) 1 :=
  ⟨hv.1 0, hv.2 0⟩

end TrivChains

end SemialgMoments.ArithVar.VarN
