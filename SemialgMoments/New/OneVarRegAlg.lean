module

public import SemialgMoments.New.OneVarRegEnvelope
public import SemialgMoments.New.OneVarReg
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Regular singularities, V: algebraic branches have moderate growth

* `root_norm_le`: the Cauchy bound for the roots of a polynomial.
* `Moder`: functions `ℂ → ℝ≥0` which are `O(|z - s| ^ (-N))` at every point `s` and
  `O(|z| ^ N)` at infinity; closed under sums and products, containing `‖P(z)‖` for every
  polynomial `P` and `‖P(z)‖⁻¹` for every non-zero polynomial `P`.
* `modGrowth_acq`: **the acquired terms `t ↦ t⁻¹ ψ(t⁻¹)`, `ψ` a branch of the algebraic function
  `p(s, w) = 0`, have moderate growth** (`ModGrowth`) with respect to every finite set containing
  `0` and the inverses of the non-regular points of `p`.  (All continuations are roots of
  `p(1/t, t ·) = 0`, hence bounded by the Cauchy bound, which is a rational expression in `t`;
  then `modGrowth_of_envelope`.)
* `ArcDecomp.regHyp_of_modGrowth_series`: **`RegHyp` follows from the moderate growth of the
  moment series alone.**
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-! ### The Cauchy bound -/

/-- **Cauchy bound** for a root `w` of `Σ_{n ≤ d} c_n w^n`, `c_d ≠ 0`. -/
theorem root_norm_le {d : ℕ} {c : ℕ → ℂ} {w : ℂ} (hd : c d ≠ 0)
    (h : ∑ n ∈ Finset.range (d + 1), c n * w ^ n = 0) :
    ‖w‖ ≤ 1 + (∑ n ∈ Finset.range d, ‖c n‖) / ‖c d‖ := by
  have hcd : 0 < ‖c d‖ := norm_pos_iff.2 hd
  have hT : 0 ≤ (∑ n ∈ Finset.range d, ‖c n‖) / ‖c d‖ :=
    div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcd.le
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · linarith
  rw [Finset.sum_range_succ] at h
  have h1 : c d * w ^ d = -∑ n ∈ Finset.range d, c n * w ^ n := eq_neg_of_add_eq_zero_right h
  have h2 : ‖c d‖ * ‖w‖ ^ d ≤ ∑ n ∈ Finset.range d, ‖c n‖ * ‖w‖ ^ n := by
    rw [← norm_pow, ← norm_mul, h1, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_pow]
  cases d with
  | zero =>
    simp at h2
    exact absurd h2 hd
  | succ e =>
    have h3 : ∑ n ∈ Finset.range (e + 1), ‖c n‖ * ‖w‖ ^ n ≤
        (∑ n ∈ Finset.range (e + 1), ‖c n‖) * ‖w‖ ^ e := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))) (norm_nonneg _)
    have hwe : 0 < ‖w‖ ^ e := by positivity
    have h4 : ‖c (e + 1)‖ * ‖w‖ ≤ ∑ n ∈ Finset.range (e + 1), ‖c n‖ := by
      have := h2.trans h3
      rw [pow_succ, ← mul_assoc] at this
      exact le_of_mul_le_mul_right (by linarith) hwe
    have h5 : ‖w‖ ≤ (∑ n ∈ Finset.range (e + 1), ‖c n‖) / ‖c (e + 1)‖ := by
      rw [le_div_iff₀ hcd]; linarith
    linarith

/-! ### Functions of moderate growth on the plane -/

/-- Non-negative functions which are `O(|z - s| ^ (-N))` at every point and `O(|z| ^ N)` at
infinity. -/
def Moder (f : ℂ → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧
  (∀ s : ℂ, ∃ (N : ℕ) (C ε : ℝ), 0 < ε ∧
    ∀ z, z ≠ s → dist z s < ε → f z ≤ C * (dist z s ^ N)⁻¹) ∧
  ∃ (N : ℕ) (C R : ℝ), ∀ z : ℂ, R < ‖z‖ → f z ≤ C * ‖z‖ ^ N

theorem Moder.const {c : ℝ} (hc : 0 ≤ c) : Moder fun _ => c :=
  ⟨fun _ => hc, fun _ => ⟨0, c, 1, one_pos, fun z _ _ => by simp⟩, ⟨0, c, 0, fun z _ => by simp⟩⟩

theorem Moder.mul {f g : ℂ → ℝ} (hf : Moder f) (hg : Moder g) : Moder fun z => f z * g z := by
  refine ⟨fun z => mul_nonneg (hf.1 z) (hg.1 z), fun s => ?_, ?_⟩
  · obtain ⟨N₁, C₁, ε₁, hε₁, h₁⟩ := hf.2.1 s
    obtain ⟨N₂, C₂, ε₂, hε₂, h₂⟩ := hg.2.1 s
    refine ⟨N₁ + N₂, C₁ * C₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz hd => ?_⟩
    have i₁ := h₁ z hz (lt_of_lt_of_le hd (min_le_left _ _))
    have i₂ := h₂ z hz (lt_of_lt_of_le hd (min_le_right _ _))
    calc f z * g z ≤ (C₁ * (dist z s ^ N₁)⁻¹) * (C₂ * (dist z s ^ N₂)⁻¹) :=
          mul_le_mul i₁ i₂ (hg.1 z) ((hf.1 z).trans i₁)
      _ = C₁ * C₂ * (dist z s ^ (N₁ + N₂))⁻¹ := by rw [pow_add, mul_inv]; ring
  · obtain ⟨N₁, C₁, R₁, h₁⟩ := hf.2.2
    obtain ⟨N₂, C₂, R₂, h₂⟩ := hg.2.2
    refine ⟨N₁ + N₂, C₁ * C₂, max R₁ R₂, fun z hz => ?_⟩
    have i₁ := h₁ z (lt_of_le_of_lt (le_max_left _ _) hz)
    have i₂ := h₂ z (lt_of_le_of_lt (le_max_right _ _) hz)
    calc f z * g z ≤ (C₁ * ‖z‖ ^ N₁) * (C₂ * ‖z‖ ^ N₂) :=
          mul_le_mul i₁ i₂ (hg.1 z) ((hf.1 z).trans i₁)
      _ = C₁ * C₂ * ‖z‖ ^ (N₁ + N₂) := by rw [pow_add]; ring

theorem Moder.add {f g : ℂ → ℝ} (hf : Moder f) (hg : Moder g) : Moder fun z => f z + g z := by
  refine ⟨fun z => add_nonneg (hf.1 z) (hg.1 z), fun s => ?_, ?_⟩
  · obtain ⟨N₁, C₁, ε₁, hε₁, h₁⟩ := hf.2.1 s
    obtain ⟨N₂, C₂, ε₂, hε₂, h₂⟩ := hg.2.1 s
    refine ⟨N₁ + N₂, |C₁| + |C₂|, min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos,
      fun z hz hd => ?_⟩
    have i₁ := h₁ z hz (lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_left _ _)))
    have i₂ := h₂ z hz (lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_right _ _)))
    have hd1 : dist z s ≤ 1 := (hd.trans_le (min_le_right _ _)).le
    have hpos : 0 < dist z s := dist_pos.2 hz
    have w₁ : (dist z s ^ N₁)⁻¹ ≤ (dist z s ^ (N₁ + N₂))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_of_le_one hpos.le hd1 (Nat.le_add_right _ _))
    have w₂ : (dist z s ^ N₂)⁻¹ ≤ (dist z s ^ (N₁ + N₂))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_of_le_one hpos.le hd1 (Nat.le_add_left _ _))
    have n₁ : 0 ≤ (dist z s ^ N₁)⁻¹ := by positivity
    have n₂ : 0 ≤ (dist z s ^ N₂)⁻¹ := by positivity
    calc f z + g z ≤ C₁ * (dist z s ^ N₁)⁻¹ + C₂ * (dist z s ^ N₂)⁻¹ := add_le_add i₁ i₂
      _ ≤ |C₁| * (dist z s ^ N₁)⁻¹ + |C₂| * (dist z s ^ N₂)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) n₁)
            (mul_le_mul_of_nonneg_right (le_abs_self _) n₂)
      _ ≤ |C₁| * (dist z s ^ (N₁ + N₂))⁻¹ + |C₂| * (dist z s ^ (N₁ + N₂))⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left w₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left w₂ (abs_nonneg _))
      _ = (|C₁| + |C₂|) * (dist z s ^ (N₁ + N₂))⁻¹ := by ring
  · obtain ⟨N₁, C₁, R₁, h₁⟩ := hf.2.2
    obtain ⟨N₂, C₂, R₂, h₂⟩ := hg.2.2
    refine ⟨N₁ + N₂, |C₁| + |C₂|, max (max R₁ R₂) 1, fun z hz => ?_⟩
    have i₁ := h₁ z (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hz)
    have i₂ := h₂ z (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz)
    have hz1 : 1 ≤ ‖z‖ := (lt_of_le_of_lt (le_max_right _ _) hz).le
    have w₁ : ‖z‖ ^ N₁ ≤ ‖z‖ ^ (N₁ + N₂) := pow_le_pow_right₀ hz1 (Nat.le_add_right _ _)
    have w₂ : ‖z‖ ^ N₂ ≤ ‖z‖ ^ (N₁ + N₂) := pow_le_pow_right₀ hz1 (Nat.le_add_left _ _)
    have n₁ : 0 ≤ ‖z‖ ^ N₁ := by positivity
    have n₂ : 0 ≤ ‖z‖ ^ N₂ := by positivity
    calc f z + g z ≤ C₁ * ‖z‖ ^ N₁ + C₂ * ‖z‖ ^ N₂ := add_le_add i₁ i₂
      _ ≤ |C₁| * ‖z‖ ^ N₁ + |C₂| * ‖z‖ ^ N₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) n₁)
            (mul_le_mul_of_nonneg_right (le_abs_self _) n₂)
      _ ≤ |C₁| * ‖z‖ ^ (N₁ + N₂) + |C₂| * ‖z‖ ^ (N₁ + N₂) :=
          add_le_add (mul_le_mul_of_nonneg_left w₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left w₂ (abs_nonneg _))
      _ = (|C₁| + |C₂|) * ‖z‖ ^ (N₁ + N₂) := by ring

theorem Moder.sum {ι : Type*} (T : Finset ι) {f : ι → ℂ → ℝ} (h : ∀ i ∈ T, Moder (f i)) :
    Moder fun z => ∑ i ∈ T, f i z := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Moder.const le_rfl
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `‖P(z)‖` has moderate growth. -/
theorem moder_eval (P : ℂ[X]) : Moder fun z => ‖P.eval z‖ := by
  refine ⟨fun _ => norm_nonneg _, fun s => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_closedBall s 1).exists_bound_of_continuousOn
      P.continuous.continuousOn
    exact ⟨0, C, 1, one_pos, fun z _ hd => by
      simpa using hC z (mem_closedBall.2 hd.le)⟩
  · refine ⟨P.natDegree, ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, 1, fun z hz => ?_⟩
    show ‖P.eval z‖ ≤ _
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)

/-- `‖P(z)‖⁻¹` has moderate growth, for `P ≠ 0`. -/
theorem moder_inv_eval {P : ℂ[X]} (hP : P ≠ 0) : Moder fun z => ‖P.eval z‖⁻¹ := by
  refine ⟨fun _ => by positivity, fun s => ?_, ?_⟩
  · set m := rootMultiplicity s P with hm
    set P₁ := P /ₘ (X - C s) ^ m with hP₁
    have hfac : (X - C s) ^ m * P₁ = P := pow_mul_divByMonic_rootMultiplicity_eq P s
    have hne : P₁.eval s ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero s hP
    have hc : 0 < ‖P₁.eval s‖ / 2 := by have := norm_pos_iff.2 hne; positivity
    have hcont : ContinuousAt (fun z => ‖P₁.eval z‖) s := P₁.continuous.norm.continuousAt
    have hev : ∀ᶠ z in 𝓝 s, ‖P₁.eval s‖ / 2 < ‖P₁.eval z‖ :=
      hcont.eventually (lt_mem_nhds (by have := norm_pos_iff.2 hne; linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨m, (‖P₁.eval s‖ / 2)⁻¹, ε, hε, fun z hz hd => ?_⟩
    have h1 : ‖P₁.eval s‖ / 2 < ‖P₁.eval z‖ := hball (mem_ball.2 hd)
    have hdpos : 0 < dist z s ^ m := pow_pos (dist_pos.2 hz) m
    have h2 : ‖P₁.eval s‖ / 2 * dist z s ^ m ≤ ‖P.eval z‖ := by
      rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow,
        ← dist_eq_norm, mul_comm]
      exact mul_le_mul_of_nonneg_left h1.le hdpos.le
    calc ‖P.eval z‖⁻¹ ≤ (‖P₁.eval s‖ / 2 * dist z s ^ m)⁻¹ := inv_anti₀ (by positivity) h2
      _ = (‖P₁.eval s‖ / 2)⁻¹ * (dist z s ^ m)⁻¹ := mul_inv _ _
  · have hex : ∃ (c R : ℝ), 0 < c ∧ ∀ z : ℂ, R < ‖z‖ → c ≤ ‖P.eval z‖ := by
      by_cases hdeg : P.natDegree = 0
      · obtain ⟨a, ha⟩ : ∃ a, P = C a := ⟨_, eq_C_of_natDegree_eq_zero hdeg⟩
        have ha0 : a ≠ 0 := fun h => hP (by rw [ha, h, map_zero])
        exact ⟨‖a‖, 0, norm_pos_iff.2 ha0, fun z _ => by rw [ha, eval_C]⟩
      · have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hdeg)
        have ht := P.tendsto_norm_atTop hd (l := comap (fun z : ℂ => ‖z‖) atTop) (z := id)
          tendsto_comap
        have hev := ht.eventually (eventually_ge_atTop (1 : ℝ))
        rw [eventually_comap] at hev
        obtain ⟨R, hR⟩ := eventually_atTop.1 hev
        exact ⟨1, R, one_pos, fun z hz => hR ‖z‖ hz.le z rfl⟩
    obtain ⟨c, R, hc, hR⟩ := hex
    refine ⟨0, c⁻¹, R, fun z hz => ?_⟩
    rw [pow_zero, mul_one]
    exact inv_anti₀ hc (hR z hz)

/-! ### The envelope of an algebraic branch -/

/-- Evaluation at `1/z` through the reversed polynomial. -/
theorem eval_inv_eq (q : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    q.eval z⁻¹ = q.reverse.eval z * (z⁻¹) ^ q.natDegree := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ q
  rw [invOf_eq_inv, inv_inv] at this
  simpa [eval₂_id] using this.symm

/-- The Cauchy bound for the roots of `p(1/z, z ·)`, as a function of `z`. -/
def acqEnv (p : ℂ[X][X]) (z : ℂ) : ℝ :=
  ‖(X : ℂ[X]).eval z‖⁻¹ * (1 + (∑ n ∈ Finset.range p.natDegree,
    ‖(p.coeff n).reverse.eval z‖ * ‖((X : ℂ[X]) ^ (p.coeff n).natDegree).eval z‖⁻¹) *
      (‖p.leadingCoeff.reverse.eval z‖⁻¹ * ‖((X : ℂ[X]) ^ p.leadingCoeff.natDegree).eval z‖))

theorem moder_acqEnv {p : ℂ[X][X]} (hp : p ≠ 0) : Moder (acqEnv p) := by
  have hl : p.leadingCoeff.reverse ≠ 0 := by
    rw [Ne, reverse_eq_zero]
    exact leadingCoeff_ne_zero.2 hp
  exact (moder_inv_eval X_ne_zero).mul ((Moder.const zero_le_one).add
    ((Moder.sum _ fun n _ => (moder_eval _).mul (moder_inv_eval (pow_ne_zero _ X_ne_zero))).mul
      ((moder_inv_eval hl).mul (moder_eval _))))

/-- A root of `p(1/z, ·)` divided by... : the bound `‖v‖ ≤ acqEnv p z` when `z v` is a root of
`p(1/z, ·)` and the leading coefficient does not vanish at `1/z`. -/
theorem norm_le_acqEnv {p : ℂ[X][X]} {z v : ℂ} (hz : z ≠ 0)
    (hl : p.leadingCoeff.eval z⁻¹ ≠ 0) (hroot : (spec p z⁻¹).eval (z * v) = 0) :
    ‖v‖ ≤ acqEnv p z := by
  rw [spec_eval] at hroot
  have hb := root_norm_le (c := fun n => (p.coeff n).eval z⁻¹) (d := p.natDegree)
    (by simpa [coeff_natDegree] using hl) hroot
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e1 : ∀ q : ℂ[X], ‖q.eval z⁻¹‖ =
      ‖q.reverse.eval z‖ * ‖((X : ℂ[X]) ^ q.natDegree).eval z‖⁻¹ := fun q => by
    rw [eval_inv_eq q hz, norm_mul, eval_pow, eval_X, norm_pow, norm_pow, norm_inv, inv_pow]
  have e2 : ‖(p.coeff p.natDegree).eval z⁻¹‖⁻¹ =
      ‖p.leadingCoeff.reverse.eval z‖⁻¹ * ‖((X : ℂ[X]) ^ p.leadingCoeff.natDegree).eval z‖ := by
    rw [coeff_natDegree, e1, mul_inv, inv_inv]
  have hv : ‖v‖ = ‖z‖⁻¹ * ‖z * v‖ := by
    rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ hzn.ne', one_mul]
  rw [hv, acqEnv, eval_X]
  refine mul_le_mul_of_nonneg_left (hb.trans (le_of_eq ?_)) (by positivity)
  rw [div_eq_mul_inv, e2]
  congr 2
  exact Finset.sum_congr rfl fun n _ => e1 _

/-- **Continuations of a root are roots.** -/
theorem root_continuation {p : ℂ[X][X]} {t₀ : ℂ} (hreg : t₀⁻¹ ∈ Regular p) (ht0 : t₀ ≠ 0)
    (j : Fin p.natDegree) {b : ℂ} {γ : Path t₀ b} (hγ0 : ∀ u, γ u ≠ 0) {K : I → ℂ → ℂ}
    (hK : IsContinuation γ K)
    (hK0 : K 0 =ᶠ[𝓝 t₀] fun t => t⁻¹ * (localBranches hreg).φ j t⁻¹) (u : I) :
    ∀ᶠ z in 𝓝 (γ u), (spec p z⁻¹).eval (z * K u z) = 0 := by
  set E : I → ℂ → ℂ := fun u z => (spec p z⁻¹).eval (z * K u z) with hE
  have hEc : IsContinuation γ E :=
    { analyticAt := fun u => by
        simp only [hE, spec_eval]
        refine Finset.analyticAt_fun_sum _ fun n _ => ?_
        have h1 : AnalyticAt ℂ (fun z : ℂ => (p.coeff n).eval z⁻¹) (γ u) :=
          AnalyticAt.comp (g := fun y => (p.coeff n).eval y) (f := Inv.inv)
            (DiffOp.analyticAt_eval _ _) (analyticAt_inv (hγ0 u))
        exact h1.mul ((analyticAt_id.mul (hK.analyticAt u)).pow n)
      locally_eq := fun u => (hK.locally_eq u).mono fun v hv => hv.mono fun z hz => by
        simp only [hE, hz] }
  have h0 : E 0 =ᶠ[𝓝 (γ 0)] (fun _ => (0 : ℂ)) := by
    rw [γ.source]
    have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₀) (𝓝 t₀⁻¹) := (continuousAt_inv₀ ht0).tendsto
    filter_upwards [hK0, hinv.eventually (ball_mem_nhds _ (localBranches hreg).pos),
      continuousAt_id.eventually_ne ht0] with z e hz hz0
    simp only [hE, e]
    rw [← mul_assoc, mul_inv_cancel₀ (show z ≠ 0 from hz0), one_mul]
    exact (localBranches hreg).root _ hz j
  exact hEc.eventuallyEq γ.continuous
    (isContinuation_const (f := fun _ => (0 : ℂ)) fun _ => analyticAt_const) h0 u

/-- **Algebraic branches have moderate growth.**  `S` is a finite set containing `0` and the
inverses of the non-regular points of `p`. -/
theorem modGrowth_acq {p : ℂ[X][X]} {S : Set ℂ} (hS : S.Finite)
    (hS0 : ∀ z, z ∉ S → z ≠ 0 ∧ z⁻¹ ∈ Regular p) {t₀ : ℂ} (h0 : t₀ ∉ S)
    (hreg : t₀⁻¹ ∈ Regular p) (j : Fin p.natDegree)
    (hc : PathCont S t₀
      ((fun t => t⁻¹ * (localBranches hreg).φ j t⁻¹ : ℂ → ℂ) : GermAt t₀)) :
    ModGrowth S t₀ ((fun t => t⁻¹ * (localBranches hreg).φ j t⁻¹ : ℂ → ℂ) : GermAt t₀) := by
  have hp : p ≠ 0 := fun h => hreg.1 (by rw [h]; simp)
  have henv : Envelope S t₀
      ((fun t => t⁻¹ * (localBranches hreg).φ j t⁻¹ : ℂ → ℂ) : GermAt t₀) (acqEnv p) := by
    intro b γ hγ f hf
    obtain ⟨K, hK, hK0, hK1⟩ := hf
    have hb : b ∉ S := by have := hγ 1; rwa [γ.target] at this
    have hroot := root_continuation hreg (hS0 _ h0).1 j (fun u => (hS0 _ (hγ u)).1) hK
      (Germ.coe_eq.1 hK0) 1
    rw [γ.target] at hroot
    have hfb : K 1 b = f b := (Germ.coe_eq.1 hK1).self_of_nhds
    have := hroot.self_of_nhds
    rw [hfb] at this
    exact norm_le_acqEnv (hS0 b hb).1 (hS0 b hb).2.1 this
  obtain ⟨-, hfin, hinf⟩ := moder_acqEnv hp
  refine modGrowth_of_envelope hS hc henv (fun s hs => ?_) ?_
  · obtain ⟨N, C, ε, hε, h⟩ := hfin s
    exact ⟨N, C, ε, hε, fun z hz hd => h z (fun e => hz (e ▸ hs)) hd⟩
  · obtain ⟨N, C, R, h⟩ := hinf
    exact ⟨N, C, R, fun z _ hz => h z hz⟩

/-! ### `RegHyp` from the moderate growth of the series -/

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- The acquired terms of an arc decomposition have moderate growth. -/
theorem ArcDecomp.modGrowth_acqGerm (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℂ}
    (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ ArcDecomp.singSet φ a b p S₀)
    (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) (i : Sheet p) :
    ModGrowth (ArcDecomp.singSet φ a b p S₀) t₀ (acqGerm p hreg i) :=
  modGrowth_acq D.singSet_finite
    (fun _ hz => ⟨ne_zero_of_notMem_singSet hz, regular_of_notMem_singSet hz i.1⟩) h0
    (hreg i.1) i.2 ((D.pathCont ht₀ hreg).2 i)

/-- **`RegHyp` from the moderate growth of the moment series.** -/
theorem ArcDecomp.regHyp_of_modGrowth_series (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℝ}
    (ht₀ : ‖(t₀ : ℂ)‖ < r)
    (hray : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (h0 : (t₀ : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ)
    (hY : ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))) :
    RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q :=
  D.regHyp_of_modGrowth ht₀ hray h0 hreg q hY fun i => D.modGrowth_acqGerm ht₀ h0 hreg i

end SemialgMoments.OneVar

end
end
