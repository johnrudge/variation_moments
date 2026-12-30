module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Wronskians of analytic functions

For analytic functions `f₀, …, f_{n-1}` on a disc, the Wronskian `det (f_j^{(i)})` vanishes
identically if and only if the functions are linearly dependent over `ℂ`.

* `wronskMat` : the Wronskian matrix.
* `wronsk_analyticOnNhd_det` : the Wronskian determinant is analytic.
* `wronsk_ode_unique` : uniqueness for a linear ODE with analytic coefficients and non-vanishing
  leading coefficient: a solution with vanishing initial data has all derivatives zero.
* `exists_linear_relation_of_wronskian_eq_zero` : vanishing Wronskian gives a linear relation.
* `wronskian_eq_zero_of_linear_relation` : a linear relation gives vanishing Wronskian.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SemialgMoments.OneVar

/-- The Wronskian matrix `(f_j^{(i)}(z))_{i,j<n}`. -/
def wronskMat {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => iteratedDeriv (i : ℕ) (f j) z

/-- Iterated derivatives of an analytic function are analytic. -/
theorem wronsk_analyticAt_iteratedDeriv {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k y) z := by
  rw [iteratedDeriv_eq_iterate]
  exact hy.iterated_deriv k

/-- Composition of iterated derivatives. -/
theorem wronsk_iteratedDeriv_iteratedDeriv (a b : ℕ) (y : ℂ → ℂ) :
    iteratedDeriv a (iteratedDeriv b y) = iteratedDeriv (a + b) y := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The determinant of a matrix of analytic functions is analytic. -/
theorem wronsk_analyticAt_det_of {n : ℕ} {A : Fin n → Fin n → ℂ → ℂ} {z : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (A i j) z) :
    AnalyticAt ℂ (fun w => (Matrix.of fun i j => A i j w).det) z := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA _ _)

/-- The Wronskian determinant of functions analytic at a point is analytic there. -/
theorem wronsk_analyticAt_det {n : ℕ} {f : Fin n → ℂ → ℂ} {z : ℂ}
    (hf : ∀ j, AnalyticAt ℂ (f j) z) :
    AnalyticAt ℂ (fun w => (wronskMat f w).det) z :=
  wronsk_analyticAt_det_of fun i j => wronsk_analyticAt_iteratedDeriv (hf j) i

/-- The Wronskian determinant of functions analytic on a set is analytic there. -/
theorem wronsk_analyticOnNhd_det {n : ℕ} {f : Fin n → ℂ → ℂ} {s : Set ℂ}
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) s) :
    AnalyticOnNhd ℂ (fun w => (wronskMat f w).det) s :=
  fun z hz => wronsk_analyticAt_det fun j => hf j z hz

/-- The coefficient of `u^{(i)}` in the Laplace expansion along the last column of the Wronskian
of `(f'₀, …, f'_{n-1}, u)`. -/
def wronskCoef {n : ℕ} (f' : Fin n → ℂ → ℂ) (i : Fin (n + 1)) (z : ℂ) : ℂ :=
  (-1) ^ ((i : ℕ) + n) *
    (Matrix.of fun a b : Fin n => iteratedDeriv ((i.succAbove a : Fin (n + 1)) : ℕ) (f' b) z).det

theorem wronsk_analyticAt_coef {n : ℕ} {f' : Fin n → ℂ → ℂ} {z : ℂ}
    (hf : ∀ j, AnalyticAt ℂ (f' j) z) (i : Fin (n + 1)) :
    AnalyticAt ℂ (wronskCoef f' i) z :=
  analyticAt_const.mul
    (wronsk_analyticAt_det_of fun _ b => wronsk_analyticAt_iteratedDeriv (hf b) _)

theorem wronskCoef_last {n : ℕ} (f' : Fin n → ℂ → ℂ) (z : ℂ) :
    wronskCoef f' (Fin.last n) z = (wronskMat f' z).det := by
  simp [wronskCoef, wronskMat, Fin.succAbove_last, Even.neg_one_pow ⟨n, rfl⟩]

/-- Laplace expansion of the Wronskian along the last column. -/
theorem wronsk_det_succ {n : ℕ} (f : Fin (n + 1) → ℂ → ℂ) (z : ℂ) :
    (wronskMat f z).det = ∑ i : Fin (n + 1),
      wronskCoef (fun j => f j.castSucc) i z * iteratedDeriv (i : ℕ) (f (Fin.last n)) z := by
  rw [Matrix.det_succ_column _ (Fin.last n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (wronskMat f z).submatrix i.succAbove (Fin.last n).succAbove =
      Matrix.of fun a b : Fin n =>
        iteratedDeriv ((i.succAbove a : Fin (n + 1)) : ℕ) (f b.castSucc) z := by
    ext a b
    simp [wronskMat, Fin.succAbove_last]
  rw [this]
  simp only [wronskCoef, wronskMat, Matrix.of_apply, Fin.val_last]
  ring

/-- **ODE uniqueness.** If `y` is analytic at `z₁` and satisfies near `z₁` a linear differential
equation `∑_{i ≤ n} e_i y^{(i)} = 0` with analytic coefficients and `e_n z₁ ≠ 0`, and the first
`n` derivatives of `y` vanish at `z₁`, then all derivatives of `y` vanish at `z₁`. -/
theorem wronsk_ode_unique {n : ℕ} {y : ℂ → ℂ} {e : Fin (n + 1) → ℂ → ℂ} {z₁ : ℂ}
    (hy : AnalyticAt ℂ y z₁) (he : ∀ i, AnalyticAt ℂ (e i) z₁)
    (hrel : ∀ᶠ z in 𝓝 z₁, ∑ i : Fin (n + 1), e i z * iteratedDeriv (i : ℕ) y z = 0)
    (hlead : e (Fin.last n) z₁ ≠ 0)
    (hinit : ∀ i < n, iteratedDeriv i y z₁ = 0) :
    ∀ k, iteratedDeriv k y z₁ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < n
    · exact hinit k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = d + n := ⟨k - n, by omega⟩
    have hyi : ∀ i : ℕ, AnalyticAt ℂ (iteratedDeriv i y) z₁ :=
      wronsk_analyticAt_iteratedDeriv hy
    have h0 : iteratedDeriv d
        (fun z => ∑ i : Fin (n + 1), e i z * iteratedDeriv (i : ℕ) y z) z₁ = 0 := by
      have h1 : (fun z => ∑ i : Fin (n + 1), e i z * iteratedDeriv (i : ℕ) y z)
          =ᶠ[𝓝 z₁] fun _ => (0 : ℂ) := hrel
      rw [h1.iteratedDeriv_eq d]
      simp
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        ContDiffAt ℂ d (fun z => e i z * iteratedDeriv (i : ℕ) y z) z₁ :=
      fun i _ => ((he i).fun_mul (hyi i)).contDiffAt
    rw [iteratedDeriv_fun_sum hcd] at h0
    have hterm : ∀ i : Fin (n + 1),
        iteratedDeriv d (fun z => e i z * iteratedDeriv (i : ℕ) y z) z₁ =
          if i = Fin.last n then e (Fin.last n) z₁ * iteratedDeriv (d + n) y z₁ else 0 := by
      intro i
      rw [iteratedDeriv_fun_mul (he i).contDiffAt (hyi i).contDiffAt]
      simp only [wronsk_iteratedDeriv_iteratedDeriv]
      split_ifs with hi
      · subst hi
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          have hj' := Finset.mem_range.mp hj
          rw [Fin.val_last, ih (d - j + n) (by omega)]
          simp
        · simp
      · apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hi' : (i : ℕ) < n := Fin.val_lt_last hi
        rw [ih (d - j + i) (by omega)]
        simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    exact (mul_eq_zero.mp h0).resolve_left hlead

/-- If the Wronskian of analytic functions on a disc vanishes identically near the centre, the
functions are linearly dependent on the disc. -/
theorem exists_linear_relation_of_wronskian_eq_zero {n : ℕ} {f : Fin n → ℂ → ℂ} {z₀ : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ j, AnalyticOnNhd ℂ (f j) (Metric.ball z₀ ε))
    (hW : ∀ᶠ z in 𝓝 z₀, (wronskMat f z).det = 0) :
    ∃ c : Fin n → ℂ, c ≠ 0 ∧ ∀ z ∈ Metric.ball z₀ ε, ∑ j, c j * f j z = 0 := by
  induction n with
  | zero =>
    exfalso
    have h : ∀ᶠ z in 𝓝 z₀, False := hW.mono fun z hz => by simp at hz
    obtain ⟨_, h'⟩ := h.exists
    exact h'
  | succ n ih =>
    have hball : IsOpen (Metric.ball z₀ ε) := Metric.isOpen_ball
    have hz₀ : z₀ ∈ Metric.ball z₀ ε := Metric.mem_ball_self hε
    have hpc : IsPreconnected (Metric.ball z₀ ε) := (convex_ball z₀ ε).isPreconnected
    obtain ⟨f', hf'⟩ : ∃ f' : Fin n → ℂ → ℂ, f' = fun j => f j.castSucc := ⟨_, rfl⟩
    have hfc : ∀ j : Fin n, f j.castSucc = f' j := fun j => by rw [hf']
    have hf'an : ∀ j, AnalyticOnNhd ℂ (f' j) (Metric.ball z₀ ε) := fun j => by
      rw [← hfc]; exact hf _
    have hD : ∀ z ∈ Metric.ball z₀ ε, (wronskMat f z).det = 0 := by
      have := (wronsk_analyticOnNhd_det hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hpc hz₀ hW
      exact fun z hz => this hz
    rcases (wronsk_analyticAt_det fun j => hf'an j z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · obtain ⟨c', hc', hrel⟩ := ih hf'an h
      refine ⟨Fin.snoc (α := fun _ => ℂ) c' 0, ?_, ?_⟩
      · intro h0
        apply hc'
        ext j
        have := congrFun h0 j.castSucc
        simpa using this
      · intro z hz
        rw [Fin.sum_univ_castSucc]
        simpa [hfc] using hrel z hz
    · obtain ⟨z₁, hz₁, hne⟩ : ∃ z₁ ∈ Metric.ball z₀ ε, (wronskMat f' z₁).det ≠ 0 := by
        have h2 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
          nhdsWithin_le_nhds (hball.mem_nhds hz₀)
        obtain ⟨z₁, h1, h2⟩ := (h.and h2).exists
        exact ⟨z₁, h2, h1⟩
      -- solve for the coefficients at `z₁`
      obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → ℂ, ∀ i : Fin n,
          ∑ j, lam j * iteratedDeriv (i : ℕ) (f' j) z₁ =
            iteratedDeriv (i : ℕ) (f (Fin.last n)) z₁ := by
        refine ⟨(wronskMat f' z₁)⁻¹.mulVec
          (fun i : Fin n => iteratedDeriv (i : ℕ) (f (Fin.last n)) z₁), fun i => ?_⟩
        have h1 : (wronskMat f' z₁).mulVec ((wronskMat f' z₁)⁻¹.mulVec
            (fun i : Fin n => iteratedDeriv (i : ℕ) (f (Fin.last n)) z₁)) =
            fun i : Fin n => iteratedDeriv (i : ℕ) (f (Fin.last n)) z₁ := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne),
            Matrix.one_mulVec]
        have h2 := congrFun h1 i
        rw [← h2]
        simp only [Matrix.mulVec, dotProduct, wronskMat, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      obtain ⟨y, hy⟩ : ∃ y : ℂ → ℂ, y = fun z => f (Fin.last n) z - ∑ j, lam j * f' j z :=
        ⟨_, rfl⟩
      have hsan : ∀ z ∈ Metric.ball z₀ ε, AnalyticAt ℂ (fun w => ∑ j, lam j * f' j w) z :=
        fun z hz => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hf'an j z hz)
      have hyan : AnalyticOnNhd ℂ y (Metric.ball z₀ ε) := fun z hz => by
        rw [hy]; exact (hf _ z hz).fun_sub (hsan z hz)
      have hyder : ∀ i : ℕ, ∀ z ∈ Metric.ball z₀ ε, iteratedDeriv i y z =
          iteratedDeriv i (f (Fin.last n)) z - ∑ j, lam j * iteratedDeriv i (f' j) z := by
        intro i z hz
        have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ContDiffAt ℂ i (fun w => lam j * f' j w) z :=
          fun j _ => (analyticAt_const.mul (hf'an j z hz)).contDiffAt
        rw [hy, iteratedDeriv_fun_sub (hf _ z hz).contDiffAt (hsan z hz).contDiffAt,
          iteratedDeriv_fun_sum h2]
        simp only [iteratedDeriv_const_mul_field]
      have hinit : ∀ i < n, iteratedDeriv i y z₁ = 0 := by
        intro i hi
        rw [hyder i z₁ hz₁, ← hlam ⟨i, hi⟩, sub_self]
      have hode : ∀ z ∈ Metric.ball z₀ ε,
          ∑ i : Fin (n + 1), wronskCoef f' i z * iteratedDeriv (i : ℕ) y z = 0 := by
        intro z hz
        have hcol : ∀ j : Fin n,
            ∑ i : Fin (n + 1), wronskCoef f' i z * iteratedDeriv (i : ℕ) (f' j) z = 0 := by
          intro j
          have h1 := wronsk_det_succ (Fin.snoc (α := fun _ => ℂ → ℂ) f' (f' j)) z
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
          rw [← h1]
          apply Matrix.det_zero_of_column_eq (Fin.castSucc_lt_last j).ne
          intro k
          simp [wronskMat]
        have hlast := wronsk_det_succ f z
        rw [hD z hz, ← hf'] at hlast
        simp only [hyder _ z hz, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [← hlast, Finset.sum_comm]
        simp only [mul_left_comm _ (lam _), ← Finset.mul_sum, hcol]
        simp
      have hlead : wronskCoef f' (Fin.last n) z₁ ≠ 0 := by rwa [wronskCoef_last]
      have hall := wronsk_ode_unique (hyan z₁ hz₁)
        (fun i => wronsk_analyticAt_coef (fun j => hf'an j z₁ hz₁) i)
        (Filter.eventually_of_mem (hball.mem_nhds hz₁) hode) hlead hinit
      have hytop : analyticOrderAt y z₁ = ⊤ := ENat.eq_top_iff_forall_ge.mpr fun m =>
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hyan z₁ hz₁)).mpr
          fun i _ => hall i
      have hy0 : ∀ᶠ z in 𝓝 z₁, y z = 0 := analyticOrderAt_eq_top.mp hytop
      have hyz := hyan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hz₁ hy0
      refine ⟨Fin.snoc (α := fun _ => ℂ) (fun j => -lam j) 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 (Fin.last n)
        simp at this
      · intro z hz
        rw [Fin.sum_univ_castSucc]
        have h1 : y z = 0 := hyz hz
        rw [hy] at h1
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, neg_mul, Finset.sum_neg_distrib,
          hfc]
        linear_combination h1

/-- Conversely a linear relation forces the Wronskian to vanish. -/
theorem wronskian_eq_zero_of_linear_relation {n : ℕ} {f : Fin n → ℂ → ℂ} {z₀ : ℂ} {ε : ℝ}
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) (Metric.ball z₀ ε)) {c : Fin n → ℂ} (hc : c ≠ 0)
    (hrel : ∀ z ∈ Metric.ball z₀ ε, ∑ j, c j * f j z = 0) :
    ∀ z ∈ Metric.ball z₀ ε, (wronskMat f z).det = 0 := by
  intro z hz
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c, hc, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, wronskMat, Matrix.of_apply, Pi.zero_apply]
  have h1 : (fun w => ∑ j, c j * f j w) =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hrel
  have h2 := h1.iteratedDeriv_eq (i : ℕ)
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℂ (i : ℕ) (fun w => c j * f j w) z :=
    fun j _ => (analyticAt_const.fun_mul (hf j z hz)).contDiffAt
  rw [iteratedDeriv_fun_sum hcd] at h2
  simp only [iteratedDeriv_const_mul_field] at h2
  have h3 : iteratedDeriv (i : ℕ) (fun _ : ℂ => (0 : ℂ)) z = 0 := by simp
  rw [← h3, ← h2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_linear_relation_of_wronskian_eq_zero
#print axioms SemialgMoments.OneVar.wronskian_eq_zero_of_linear_relation
