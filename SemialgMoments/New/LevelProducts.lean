module

public import SemialgMoments.New.MZVLevel
public import SemialgMoments.New.MZVUpper
public import SemialgMoments.New.LogLevel

/-!
# Exact levels of products of `π`, logarithms and multiple zeta values

`Pure z w`: `z ≠ 0`, `z` is exhibited by the monomial `z · tʷ`, and `z ∈ 𝒮_w`.  Then
`z ∈ 𝒮_q ↔ w ≤ q` and `ℓ(z) = w`, and `Pure` is closed under products (weights add).
`π` is pure of weight 1, `log α` of weight 1 (real algebraic `α > 0`, `α ≠ 1`), and `ζ(s)` of
weight `wt s` (admissible, non-empty `s`).  Hence, for `j + #logs + #zetas ≥ 1`,

  `ℓ(π^j · ∏ log αᵢ · ∏ ζ(s_k)) = j + #logs + Σ wt(s_k)`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.LevelProducts

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MixedTate
open SemialgMoments.ArithVar (ell)

/-- `z` is pure of weight `w`: non-zero, exhibited by `z · tʷ`, and in `𝒮_w`. -/
def Pure (z : ℂ) (w : ℕ) : Prop :=
  z ≠ 0 ∧ Exhibits HGeometric z (Polynomial.C z * Polynomial.X ^ w) ∧ z ∈ saSpan w

variable {z z' : ℂ} {w w' : ℕ}

theorem Pure.mul (h : Pure z w) (h' : Pure z' w') : Pure (z * z') (w + w') :=
  ⟨mul_ne_zero h.1 h'.1, Exhibits.mul_monomial h.2.1 h'.2.1,
    saSpan_mul_le w w' (Submodule.mul_mem_mul h.2.2 h'.2.2)⟩

theorem Pure.mem_saSpan_iff (h : Pure z w) {q : ℕ} : z ∈ saSpan q ↔ w ≤ q := by
  refine ⟨fun hz => ?_, fun hle => saSpan_mono hle h.2.2⟩
  by_contra hlt
  exact not_mem_saSpan_of_exhibits_monomial h.1 h.2.1 (by omega) hz

theorem Pure.not_mem_kzSpan (h : Pure z w) {q : ℕ} (hq : q < w) : z ∉ kzSpan q :=
  not_mem_kzSpan_of_exhibits_monomial h.1 h.2.1 hq

theorem Pure.ell_eq (h : Pure z w) : ell z = w :=
  ell_eq_of_exhibits_monomial h.1 h.2.1 h.2.2

theorem Pure.pow_succ (h : Pure z w) : ∀ n : ℕ, Pure (z ^ (n + 1)) (w * (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
      have := (h.pow_succ n).mul h
      rwa [← _root_.pow_succ, show w * (n + 1) + w = w * (n + 1 + 1) by ring] at this

theorem Pure.list_prod : ∀ L : List (ℂ × ℕ), L ≠ [] → (∀ p ∈ L, Pure p.1 p.2) →
    Pure (L.map Prod.fst).prod (L.map Prod.snd).sum
  | [], h, _ => absurd rfl h
  | [p], _, h => by simpa using h p (by simp)
  | p :: q :: t, _, h => by
      have := (h p (by simp)).mul
        (Pure.list_prod (q :: t) (by simp) fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa only [List.map_cons, List.prod_cons, List.sum_cons] using this

/-! ## The generators -/

theorem pure_pi : Pure (Real.pi : ℂ) 1 :=
  ⟨by exact_mod_cast Real.pi_ne_zero, exhibitsPi_monomial, by simpa using pi_pow_mem_saSpan 0⟩

theorem pure_log {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) :
    Pure (Real.log α : ℂ) 1 :=
  ⟨LogLevel.log_ne_zero h0 h1, LogLevel.exhibits_real_log hα h0, LogLevel.log_mem_saSpan hα h0⟩

theorem pure_mzv {s : List ℕ} (hs : Hoffman.Admissible s) (hne : s ≠ []) :
    Pure (Hoffman.mzv s : ℂ) s.sum :=
  ⟨MZV.mzv_ne_zero hs, MZV.exhibits_mzv hs, MZVUpper.mzv_mem_saSpan hs hne⟩

theorem pure_zeta {k : ℕ} (hk : 2 ≤ k) : Pure (riemannZeta k) k := by
  have := pure_mzv (s := [k]) (by simpa using hk) (by simp)
  rwa [← MZV.zeta_eq_mzv hk, List.sum_singleton] at this

/-! ## Single values -/

/-- **`ℓ(ζ(s)) = wt s`** for every non-empty admissible `s`. -/
theorem ell_mzv {s : List ℕ} (hs : Hoffman.Admissible s) (hne : s ≠ []) :
    ell (Hoffman.mzv s : ℂ) = s.sum :=
  (pure_mzv hs hne).ell_eq

/-- **`ζ(s) ∈ 𝒮_q ↔ wt s ≤ q`.** -/
theorem mzv_mem_saSpan_iff {s : List ℕ} (hs : Hoffman.Admissible s) (hne : s ≠ []) {q : ℕ} :
    (Hoffman.mzv s : ℂ) ∈ saSpan q ↔ s.sum ≤ q :=
  (pure_mzv hs hne).mem_saSpan_iff

/-- **`ℓ(log α) = 1`.** -/
theorem ell_log {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) :
    ell (Real.log α : ℂ) = 1 := by
  exact_mod_cast (pure_log hα h0 h1).ell_eq

/-- Example: `ℓ(ζ(2,3)) = 5` in the library's ordering (`Σ_{m₁<m₂} (m₁+1)^{-2}(m₂+1)^{-3}`). -/
example : ell (Hoffman.mzv [2, 3] : ℂ) = 5 :=
  ell_mzv ⟨by simp, by simp⟩ (by simp)

/-! ## Products -/

/-- The factors of `π^j · ∏ log αᵢ · ∏ ζ(s_k)` with their weights. -/
def factors (j : ℕ) (A : List ℝ) (S : List (List ℕ)) : List (ℂ × ℕ) :=
  List.replicate j ((Real.pi : ℂ), 1) ++ A.map (fun α => ((Real.log α : ℂ), 1)) ++
    S.map (fun s => ((Hoffman.mzv s : ℂ), s.sum))

theorem factors_prod (j : ℕ) (A : List ℝ) (S : List (List ℕ)) :
    ((factors j A S).map Prod.fst).prod
      = (Real.pi : ℂ) ^ j * (A.map fun α => (Real.log α : ℂ)).prod *
          (S.map fun s => (Hoffman.mzv s : ℂ)).prod := by
  simp [factors, List.map_append, List.prod_append, List.map_replicate, Function.comp_def,
    mul_assoc]

theorem factors_sum (j : ℕ) (A : List ℝ) (S : List (List ℕ)) :
    ((factors j A S).map Prod.snd).sum = j + A.length + (S.map List.sum).sum := by
  simp only [factors, List.map_append, List.sum_append, List.map_replicate, List.map_map,
    Function.comp_def, List.sum_replicate, smul_eq_mul, mul_one]
  have : (A.map fun _ => (1 : ℕ)).sum = A.length := by simp
  rw [this]

theorem pure_factors {j : ℕ} {A : List ℝ} {S : List (List ℕ)}
    (hA : ∀ α ∈ A, IsAlgebraic ℚ α ∧ 0 < α ∧ α ≠ 1)
    (hS : ∀ s ∈ S, Hoffman.Admissible s ∧ s ≠ []) (hne : 1 ≤ j + A.length + S.length) :
    Pure ((Real.pi : ℂ) ^ j * (A.map fun α => (Real.log α : ℂ)).prod *
        (S.map fun s => (Hoffman.mzv s : ℂ)).prod) (j + A.length + (S.map List.sum).sum) := by
  rw [← factors_prod, ← factors_sum]
  refine Pure.list_prod _ ?_ ?_
  · intro h
    have := congrArg List.length h
    simp only [factors, List.length_append, List.length_replicate, List.length_map,
      List.length_nil] at this
    omega
  · intro p hp
    simp only [factors, List.mem_append, List.mem_replicate, List.mem_map] at hp
    rcases hp with (⟨_, rfl⟩ | ⟨α, hα, rfl⟩) | ⟨s, hs, rfl⟩
    · exact pure_pi
    · exact pure_log (hA α hα).1 (hA α hα).2.1 (hA α hα).2.2
    · exact pure_mzv (hS s hs).1 (hS s hs).2

/-- **Exact level of `π^j · ∏ log αᵢ · ∏ ζ(s_k)`**: for real algebraic `αᵢ > 0`, `αᵢ ≠ 1`,
non-empty admissible `s_k`, and at least one factor,
`ℓ = j + #{αᵢ} + Σ wt(s_k)`. -/
theorem ell_pi_pow_mul_logs_mul_mzvs {j : ℕ} {A : List ℝ} {S : List (List ℕ)}
    (hA : ∀ α ∈ A, IsAlgebraic ℚ α ∧ 0 < α ∧ α ≠ 1)
    (hS : ∀ s ∈ S, Hoffman.Admissible s ∧ s ≠ []) (hne : 1 ≤ j + A.length + S.length) :
    ell ((Real.pi : ℂ) ^ j * (A.map fun α => (Real.log α : ℂ)).prod *
        (S.map fun s => (Hoffman.mzv s : ℂ)).prod)
      = (j + A.length + (S.map List.sum).sum : ℕ) :=
  (pure_factors hA hS hne).ell_eq

/-- **Membership form**: the product lies in `𝒮_q` exactly when `j + #{αᵢ} + Σ wt(s_k) ≤ q`. -/
theorem pi_pow_mul_logs_mul_mzvs_mem_saSpan_iff {j : ℕ} {A : List ℝ} {S : List (List ℕ)}
    (hA : ∀ α ∈ A, IsAlgebraic ℚ α ∧ 0 < α ∧ α ≠ 1)
    (hS : ∀ s ∈ S, Hoffman.Admissible s ∧ s ≠ []) (hne : 1 ≤ j + A.length + S.length) {q : ℕ} :
    (Real.pi : ℂ) ^ j * (A.map fun α => (Real.log α : ℂ)).prod *
        (S.map fun s => (Hoffman.mzv s : ℂ)).prod ∈ saSpan q ↔
      j + A.length + (S.map List.sum).sum ≤ q :=
  (pure_factors hA hS hne).mem_saSpan_iff

/-- Example: `ℓ(π · log 2 · ζ(3)) = 5`. -/
example : ell ((Real.pi : ℂ) * (Real.log 2 : ℂ) * riemannZeta 3) = 5 := by
  have h := ((pure_pi.mul (pure_log (α := 2)
    (by simpa using (isAlgebraic_algebraMap (2 : ℚ) : IsAlgebraic ℚ (algebraMap ℚ ℝ 2)))
    (by norm_num) (by norm_num))).mul (pure_zeta (k := 3) (by norm_num)))
  exact_mod_cast h.ell_eq

end SemialgMoments.LevelProducts
