module

public import SemialgMoments.Families.OSReparam2

/-!
# Cubes and simplices: the collapse map

`κ(x)_k = x_k · Π_{i<k} (1 - x_i)` maps the open cube `(0,1)^q` homeomorphically onto the open
standard simplex `Δ° = {y > 0, Σ y < 1}`. Its inverse is `y_k / (1 - Σ_{i<k} y_i)`, and its
Jacobian is lower triangular with positive diagonal `Π_{i<k} (1 - x_i)`.

**`integral_resDens_collapse`**: `∫_{Δ°} resDens φ = ∫_{(0,1)^q} resDens (φ ∘ κ)` for
`φ` semialgebraic, and the two integrals converge together. So integrals over simplices are
integrals over cubes, the shape used by `FibFam`, `fibPer` and `fibPerC`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum

local notation "Uℝ" => (Set.univ : Set ℝ)

namespace Collapse

variable {q : ℕ}

/-- `Π_{i<n} (1 - x_i)`. -/
def P (x : Fin q → ℝ) (n : ℕ) : ℝ := ∏ i : Fin q, if (i : ℕ) < n then 1 - x i else 1

/-- `Σ_{i<n} y_i`. -/
def S (y : Fin q → ℝ) (n : ℕ) : ℝ := ∑ i : Fin q, if (i : ℕ) < n then y i else 0

/-- The collapse map. -/
def κ (x : Fin q → ℝ) : Fin q → ℝ := fun k => x k * P x k

/-- Its inverse on the open simplex. -/
def ψ (y : Fin q → ℝ) : Fin q → ℝ := fun k => y k / (1 - S y k)

/-- The open cube. -/
def Vc : Set (Fin q → ℝ) := {x | ∀ k, 0 < x k ∧ x k < 1}

/-- The open standard simplex. -/
def Wc : Set (Fin q → ℝ) := {y | (∀ k, 0 < y k) ∧ ∑ k, y k < 1}

theorem P_zero (x : Fin q → ℝ) : P x 0 = 1 := by simp [P]
theorem S_zero (y : Fin q → ℝ) : S y 0 = 0 := by simp [S]

theorem P_succ (x : Fin q → ℝ) {n : ℕ} (h : n < q) : P x (n + 1) = P x n * (1 - x ⟨n, h⟩) := by
  unfold P
  have e : (1 - x ⟨n, h⟩) = ∏ i : Fin q, if (⟨n, h⟩ : Fin q) = i then 1 - x i else 1 := by simp
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : (i : ℕ) < n
  · have : i ≠ ⟨n, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, this, Ne.symm this]
  · by_cases h2 : (i : ℕ) = n
    · have : i = ⟨n, h⟩ := Fin.ext h2
      subst this; simp
    · have h3 : ¬ (i : ℕ) < n + 1 := by omega
      have : i ≠ ⟨n, h⟩ := fun e => h2 (by rw [e])
      simp [h1, h3, this, Ne.symm this]

theorem S_succ (y : Fin q → ℝ) {n : ℕ} (h : n < q) : S y (n + 1) = S y n + y ⟨n, h⟩ := by
  unfold S
  have e : y ⟨n, h⟩ = ∑ i : Fin q, if (⟨n, h⟩ : Fin q) = i then y i else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (i : ℕ) < n
  · have : i ≠ ⟨n, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, this, Ne.symm this]
  · by_cases h2 : (i : ℕ) = n
    · have : i = ⟨n, h⟩ := Fin.ext h2
      subst this; simp
    · have h3 : ¬ (i : ℕ) < n + 1 := by omega
      have : i ≠ ⟨n, h⟩ := fun e => h2 (by rw [e])
      simp [h1, h3, this, Ne.symm this]

theorem S_q (y : Fin q → ℝ) : S y q = ∑ k, y k := by simp [S]

theorem S_κ (x : Fin q → ℝ) : ∀ n ≤ q, S (κ x) n = 1 - P x n
  | 0, _ => by simp [S_zero, P_zero]
  | n + 1, h => by
    rw [S_succ _ h, P_succ _ h, S_κ x n (by omega)]
    simp only [κ]; ring

theorem P_pos {x : Fin q → ℝ} (hx : x ∈ Vc) (n : ℕ) : 0 < P x n :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith [(hx i).2]

theorem S_mono {y : Fin q → ℝ} (hy : ∀ k, 0 < y k) {m n : ℕ} (h : m ≤ n) : S y m ≤ S y n :=
  Finset.sum_le_sum fun i _ => by
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | exact (hy i).le

theorem S_lt_one {y : Fin q → ℝ} (hy : y ∈ Wc) (n : ℕ) : S y n < 1 := by
  have : S y n ≤ S y q := by
    unfold S
    exact Finset.sum_le_sum fun i _ => by
      split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | exact (hy.1 i).le |
        exact (by have := i.2; omega : False).elim
  linarith [S_q y ▸ this, hy.2]

theorem P_ψ {y : Fin q → ℝ} (hy : y ∈ Wc) : ∀ n ≤ q, P (ψ y) n = 1 - S y n
  | 0, _ => by simp [S_zero, P_zero]
  | n + 1, h => by
    have hne : 1 - S y n ≠ 0 := by linarith [S_lt_one hy n]
    rw [S_succ _ h, P_succ _ h, P_ψ hy n (by omega)]
    simp only [ψ]
    field_simp
    ring

theorem κ_ψ {y : Fin q → ℝ} (hy : y ∈ Wc) : κ (ψ y) = y := by
  funext k
  have hne : 1 - S y k ≠ 0 := by linarith [S_lt_one hy k]
  simp only [κ, P_ψ hy k k.2.le, ψ]
  field_simp

theorem ψ_κ {x : Fin q → ℝ} (hx : x ∈ Vc) : ψ (κ x) = x := by
  funext k
  have hne : P x k ≠ 0 := (P_pos hx k).ne'
  simp only [ψ, S_κ x k k.2.le, κ]
  rw [sub_sub_cancel, mul_div_assoc, div_self hne, mul_one]

theorem κ_mem {x : Fin q → ℝ} (hx : x ∈ Vc) : κ x ∈ Wc := by
  refine ⟨fun k => mul_pos (hx k).1 (P_pos hx k), ?_⟩
  rw [← S_q, S_κ x q le_rfl]
  linarith [P_pos hx q]

theorem ψ_mem {y : Fin q → ℝ} (hy : y ∈ Wc) : ψ y ∈ Vc := by
  intro k
  have h1 := S_lt_one hy k
  have h2 : S y (k + 1) < 1 := S_lt_one hy (k + 1)
  rw [S_succ _ (by exact k.2)] at h2
  have hk : y ⟨k, k.2⟩ = y k := rfl
  rw [hk] at h2
  show 0 < y k / (1 - S y k) ∧ y k / (1 - S y k) < 1
  constructor
  · exact div_pos (hy.1 k) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem isOpen_Vc : IsOpen (Vc : Set (Fin q → ℝ)) := by
  have : (Vc : Set (Fin q → ℝ)) = ⋂ k, ({x | 0 < x k} ∩ {x | x k < 1}) := by
    ext x; simp [Vc]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (continuous_apply k)).inter (isOpen_lt (continuous_apply k) continuous_const)

theorem isOpen_Wc : IsOpen (Wc : Set (Fin q → ℝ)) := by
  have : (Wc : Set (Fin q → ℝ)) = (⋂ k, {y | 0 < y k}) ∩ {y | ∑ k, y k < 1} := by
    ext y; simp [Wc]
  rw [this]
  exact (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_lt (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)

theorem continuous_P (n : ℕ) : Continuous fun x : Fin q → ℝ => P x n :=
  continuous_finsetProd _ fun i _ => by
    split_ifs
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const

theorem continuous_κ : Continuous (κ : (Fin q → ℝ) → Fin q → ℝ) :=
  continuous_pi fun k => (continuous_apply k).mul (continuous_P k)

theorem continuousOn_ψ : ContinuousOn (ψ : (Fin q → ℝ) → Fin q → ℝ) Wc := by
  refine continuousOn_pi.2 fun k => ?_
  refine (continuous_apply k).continuousOn.div (continuous_const.sub
    (continuous_finsetSum _ fun i _ => ?_)).continuousOn fun y hy => by linarith [S_lt_one hy k]
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

theorem sa_κ : SA Uℝ (κ : (Fin q → ℝ) → Fin q → ℝ) := by
  unfold κ P
  sadef

theorem sa_Vc : SA Uℝ fun x : Fin q → ℝ => x ∈ Vc := by unfold Vc; simp only [Set.mem_ofPred_eq]; sadef

theorem sa_Wc : SA Uℝ fun y : Fin q → ℝ => y ∈ Wc := by unfold Wc; simp only [Set.mem_ofPred_eq]; sadef

/-! ## The Jacobian -/

theorem differentiable_P (n : ℕ) : Differentiable ℝ fun x : Fin q → ℝ => P x n := by
  unfold P
  have h : ∀ i : Fin q, Differentiable ℝ fun x : Fin q → ℝ => if (i : ℕ) < n then 1 - x i else 1 :=
    fun i => by
      split_ifs
      · exact (differentiable_const (1 : ℝ)).sub (differentiable_apply i)
      · exact differentiable_const (1 : ℝ)
  have hs : ∀ s : Finset (Fin q), Differentiable ℝ fun x : Fin q → ℝ =>
      ∏ i ∈ s, (if (i : ℕ) < n then 1 - x i else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using differentiable_const (1 : ℝ)
    | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
  exact hs _

theorem differentiable_κ : Differentiable ℝ (κ : (Fin q → ℝ) → Fin q → ℝ) :=
  differentiable_pi.2 fun k => (differentiable_apply k).mul (differentiable_P k)

/-- The line through `x` in direction `e_j`. -/
theorem fderiv_κ_apply (x : Fin q → ℝ) (j l : Fin q) :
    fderiv ℝ κ x (Pi.single j 1) l =
      deriv (fun t : ℝ => κ (x + t • Pi.single j 1) l) 0 := by
  have hd := (differentiable_κ x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : Fin q → ℝ))
      (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin q → ℝ)).const_add x
  have hc : HasDerivAt (fun t : ℝ => κ (x + t • Pi.single j 1)) (fderiv ℝ κ x (Pi.single j 1)) 0 := by
    have hd' : HasFDerivAt κ (fderiv ℝ κ x) (x + (0 : ℝ) • (Pi.single j 1 : Fin q → ℝ)) := by
      simpa using hd
    exact hd'.comp_hasDerivAt (0 : ℝ) hline
  rw [(hasDerivAt_pi.1 hc l).deriv]

theorem fderiv_κ_upper (x : Fin q → ℝ) {j l : Fin q} (h : l < j) :
    fderiv ℝ κ x (Pi.single j 1) l = 0 := by
  rw [fderiv_κ_apply]
  have : (fun t : ℝ => κ (x + t • Pi.single j 1) l) = fun _ => κ x l := by
    funext t
    simp only [κ, P, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hlj : l ≠ j := ne_of_lt h
    simp only [hlj, ite_false, mul_zero, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < l
    · have hij : i ≠ j := fun e => by
        subst e; have := Fin.lt_def.1 h; omega
      simp [hi, hij]
    · simp [hi]
  rw [this, deriv_const]

theorem fderiv_κ_diag (x : Fin q → ℝ) (l : Fin q) : fderiv ℝ κ x (Pi.single l 1) l = P x l := by
  rw [fderiv_κ_apply]
  have : (fun t : ℝ => κ (x + t • Pi.single l 1) l) = fun t => (x l + t) * P x l := by
    funext t
    simp only [κ, P, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ite_true, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < l
    · have hij : i ≠ l := fun e => by subst e; exact lt_irrefl _ hi
      simp [hi, hij]
    · simp [hi]
  rw [this]
  have := ((hasDerivAt_id (0 : ℝ)).const_add (x l)).mul_const (P x l)
  simpa using this.deriv

theorem det_fderiv_κ (x : Fin q → ℝ) : (fderiv ℝ κ x).det = ∏ l : Fin q, P x l := by
  rw [← det_toMatrix_fderiv]
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_congr rfl fun l _ => by simp [fderiv_κ_diag]
  · intro i j hij
    exact fderiv_κ_upper x (by simpa using hij)

end Collapse

open Collapse

variable (𝔇 : CubeDatum)

/-- **Simplices and cubes.** -/
theorem integral_resDens_collapse {φ : Cub 𝔇.q 𝔇.N} (hφ : SA Uℝ φ) :
    (IntegrableOn (resDens 𝔇 φ) Wc ↔ IntegrableOn (resDens 𝔇 (φ ∘ κ)) Vc) ∧
      ∫ x in Wc, resDens 𝔇 φ x = ∫ x in Vc, resDens 𝔇 (φ ∘ κ) x := by
  have := integral_resDens_os₂ 𝔇 isOpen_Vc sa_Vc hφ isOpen_Wc sa_κ continuous_κ.continuousOn continuousOn_ψ
    (fun x hx => κ_mem hx) (fun y hy => ψ_mem hy) (fun y hy => κ_ψ hy) (fun x hx => ψ_κ hx)
    (Or.inl rfl) (fun x hx _ => by
      rw [det_fderiv_κ, one_mul]
      exact congrArg _ (abs_of_nonneg (Finset.prod_nonneg fun l _ => (P_pos hx l).le)))
  simpa using this

end SemialgMoments.ArithVar.VarN
