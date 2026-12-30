module

public import SemialgMoments.New.BranchClaimOneVar
public import SemialgMoments.New.BranchNonsplit
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The branch space claim for the observable `x^k`: multivalued acquired terms

`New/BranchClaimOneVar.lean` proves the claim for the observable `x` against polynomial
densities on intervals, where every difference `γY - Y` is single-valued and the monodromy is
unipotent.  This file proves it, unconditionally and from actual analytic continuations, for

  observable `x^k` (`k ≥ 1`), polynomial densities on finitely many real intervals,

i.e. for the moments `M_m = Σ_j ∫_{a_j}^{b_j} x^{km} p_j(x) dx`
(`claimFor_interval_pow`, `claimFor_pair_of_interval_pow`).  For `k ≥ 2` the acquired terms are
the multivalued functions `p_j(ζ t^{-1/k}) ζ t^{-1/k}`, `ζ^k = 1`; the monodromy permutes them
through `μ_k` and is not unipotent (for `x²` on `(0,1)` see `New/BranchOneVarSquare.lean`:
`W = ℂ·t^{-1/2}` and the circle about `0` acts on `W` by `-1`).

**Candid remark: no arithmetic is used, and none is needed.**  The endpoints are arbitrary real
numbers and the coefficients of the densities arbitrary complex numbers.  One can also
prove the one-variable case through "finite quotient, averaging, Wronskian, Hankel congruence,
`π` transcendental".  For polynomial observables and polynomial densities that detour is
unnecessary: the moment series is holomorphic at `t = 0`, so the local monodromy `r` at `0`
fixes `Y`; the acquired terms are functions of `t^{1/k}` (total ramification at `0`), so `r` has
finite order on `W` and an element of `W` fixed by `r` is fixed by everything; then averaging
over `⟨r⟩` gives the claim (`trivialCosocle_of_average`, `trivialCosocle_of_return`).
Consequently there is **no guard over `ℝ` inside this class**: the statement is true there.
The transcendence of `π` matters in one variable only when a piece contributes an acquired term
that is not totally ramified at `0` (algebraic densities such as `1/√(x(1-x))`, rational
observables); see `New/BranchOneVarArith.lean` for the simplest class where it is used.

## Contents

* `trivialCosocle_of_return`, `trivialCosocle_of_average` — the two representation-theoretic
  criteria.
* `IsContinuation.continuous_diag`, `IsContinuation.postcomp`, `IsContinuation.pullback` —
  continuations can be pulled back along a continuation.
* `kroot`, `RootEnd`, `rootEnd_of_lift`, `exists_rootEnd`, `zeroCirc`, `exists_circ_rootEnd` —
  continuation of `t^{1/k}` along loops avoiding `0`; every loop ends with a root of unity `ζ`
  times the principal root, and the circles about `0` realise every `ζ`.
* `PowLog`, `cont_eFun`, `cont_powLog`, `branches_powLog`, `claimAt_powLog` — germs
  `Y(s^k) = R(s) + Σ_i q_i(s) L_i(s)` of logarithmic type in a `k`-th root, holomorphic in `t`
  at `0`: the acquired terms are permuted, every branch is `Y + 2πi Σ_i m_i q_i(ζ t^{1/k})`, and
  `ClaimAt` holds.
* `multisection`, `powLog_interval`, `claimFor_interval_pow`, `claimFor_pair_of_interval_pow` —
  the class.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace

/-! ### 0. The representation-theoretic criterion -/

/-- **Return criterion.**  Suppose that for every `g` there are `g'` with `ρ g' Y = ρ g Y` and
`r` fixing `Y` such that `ρ g' ∘ ρ r` is the identity on `W = span {γY - Y}`.  Then every
maximal proper invariant subspace contains `W`.  (No hypothesis on the dimension, on the orbit
of `Y`, or on the ground field.) -/
theorem trivialCosocle_of_return {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {G : Type*} [Monoid G] (ρ : G →* Module.End k V) (Y : V)
    (h : ∀ g : G, ∃ g' r : G, ρ g' Y = ρ g Y ∧ ρ r Y = Y ∧
      ∀ d ∈ branchDiff ρ Y, ρ g' (ρ r d) = d) : TrivialCosocle ρ Y := by
  intro M hM _ hmax
  rcases hmax (M ⊔ branchDiff ρ Y) (IsInvariant.sup ρ hM (branchDiff_invariant ρ Y))
    le_sup_left with h1 | h1
  · exact sup_eq_left.1 h1
  · have hY : Y ∈ M ⊔ branchDiff ρ Y := h1 ▸ mem_top
    obtain ⟨m, hm, w, hw, e⟩ := mem_sup.1 hY
    rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨g', r, e1, e2, e3⟩ := h g
    have hmY : m = Y - w := by rw [← e]; abel
    have key : ρ g Y - Y = ρ g' (ρ r m) - m := by
      rw [hmY, map_sub, map_sub, e2, e1, e3 w hw]
      abel
    rw [SetLike.mem_coe, key]
    exact sub_mem (hM g' _ (hM r m hm)) hm

/-- **Averaging criterion.**  Suppose some `r` fixes `Y`, has finite order `N` on
`W = span {γY - Y}`, and every vector of `W` fixed by `r` is fixed by the whole monoid.  Then
every maximal proper invariant subspace contains `W`.

This is the representation-theoretic reason behind the one-variable polynomial case: `r` is the
local monodromy at `t = 0`, where the moment series is holomorphic; the acquired terms are
conjugates of algebraic functions totally ramified at `0` (they are functions of `t^{1/k}`), so
an acquired term fixed by `r` is single-valued.  No arithmetic enters. -/
theorem trivialCosocle_of_average {k : Type*} [Field k] [CharZero k] {V : Type*}
    [AddCommGroup V] [Module k V] {G : Type*} [Monoid G] (ρ : G →* Module.End k V) (Y : V)
    (r : G) {N : ℕ} (hN : 0 < N) (hY : ρ r Y = Y)
    (hfin : ∀ d ∈ branchDiff ρ Y, ρ (r ^ N) d = d)
    (hfix : ∀ d ∈ branchDiff ρ Y, ρ r d = d → ∀ g, ρ g d = d) : TrivialCosocle ρ Y := by
  intro M hM _ hmax
  rcases hmax (M ⊔ branchDiff ρ Y) (IsInvariant.sup ρ hM (branchDiff_invariant ρ Y))
    le_sup_left with h1 | h1
  · exact sup_eq_left.1 h1
  · have hYm : Y ∈ M ⊔ branchDiff ρ Y := h1 ▸ mem_top
    obtain ⟨m, hm, w, hw, e⟩ := mem_sup.1 hYm
    have hN' : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    set A : Module.End k V := ∑ i ∈ Finset.range N, ρ (r ^ i) with hA
    have hAY : A Y = (N : k) • Y := by
      have : ∀ i : ℕ, ρ (r ^ i) Y = Y := fun i => by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, map_mul, Module.End.mul_apply, hY, ih]
      rw [hA, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => this i, Finset.sum_const,
        Finset.card_range, Nat.cast_smul_eq_nsmul]
    have hAm : A m ∈ M := by
      rw [hA, LinearMap.sum_apply]
      exact sum_mem fun i _ => hM _ m hm
    have hAw : A w ∈ branchDiff ρ Y := by
      rw [hA, LinearMap.sum_apply]
      exact sum_mem fun i _ => branchDiff_invariant ρ Y _ w hw
    have hrA : ρ r (A w) = A w := by
      have h2 : ρ r (A w) = ∑ i ∈ Finset.range N, ρ (r ^ (i + 1)) w := by
        rw [hA, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', map_mul, Module.End.mul_apply]
      have h3 : A w = ∑ i ∈ Finset.range N, ρ (r ^ i) w := by rw [hA, LinearMap.sum_apply]
      have h4 := Finset.sum_range_succ (fun i => ρ (r ^ i) w) N
      have h5 := Finset.sum_range_succ' (fun i => ρ (r ^ i) w) N
      rw [h2, h3]
      have h6 : ∑ i ∈ Finset.range N, ρ (r ^ (i + 1)) w + ρ (r ^ 0) w =
          ∑ i ∈ Finset.range N, ρ (r ^ i) w + ρ (r ^ N) w := by rw [← h5, ← h4]
      rw [hfin w hw, pow_zero, map_one, Module.End.one_apply] at h6
      exact add_right_cancel h6
    have hfixed := hfix _ hAw hrA
    rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    have e2 : A m + A w = (N : k) • Y := by rw [← map_add, e, hAY]
    have key : ρ g Y - Y = (N : k)⁻¹ • (ρ g (A m) - A m) := by
      have h7 : (N : k) • (ρ g Y - Y) = ρ g (A m) - A m := by
        rw [smul_sub, ← map_smul, ← e2, map_add, hfixed g]
        abel
      rw [← h7, smul_smul, inv_mul_cancel₀ hN', one_smul]
    rw [SetLike.mem_coe, key]
    exact M.smul_mem _ (sub_mem (hM g _ hAm) hAm)

/-! ### 1. Operations on continuations -/

/-- Along a continuation the values `F t (γ t)` depend continuously on `t`. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.continuous_diag {γ : I → ℂ}
    {F : I → ℂ → ℂ} (hγ : Continuous γ) (hF : IsContinuation γ F) :
    Continuous fun t => F t (γ t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : ContinuousAt (fun s => F t (γ s)) t :=
    ContinuousAt.comp (f := γ) (hF.analyticAt t).continuousAt hγ.continuousAt
  refine h1.congr ?_
  filter_upwards [hF.locally_eq t] with s hs
  exact hs.self_of_nhds.symm

/-- Composition with an entire function. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.postcomp {γ : I → ℂ}
    {F : I → ℂ → ℂ} (hF : IsContinuation γ F) {φ : ℂ → ℂ} (hφ : ∀ w, AnalyticAt ℂ φ w) :
    IsContinuation γ (fun t z => φ (F t z)) where
  analyticAt t := (hφ _).comp (hF.analyticAt t)
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s hs
    filter_upwards [hs] with z hz
    rw [hz]

/-- **Pull-back of a continuation.**  If `ρ` is a continuation along `γ` and `H` a continuation
along the image path `t ↦ ρ t (γ t)`, then `t ↦ H t ∘ ρ t` is a continuation along `γ`. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.pullback {γ : I → ℂ}
    {ρ H : I → ℂ → ℂ} (hρ : IsContinuation γ ρ)
    (hH : IsContinuation (fun t => ρ t (γ t)) H) :
    IsContinuation γ (fun t z => H t (ρ t z)) where
  analyticAt t := (hH.analyticAt t).comp (hρ.analyticAt t)
  locally_eq t := by
    filter_upwards [hρ.locally_eq t, hH.locally_eq t] with s h1 h2
    have hc : ContinuousAt (ρ t) (γ s) := (hρ.analyticAt s).continuousAt.congr h1
    have e : ρ t (γ s) = ρ s (γ s) := h1.self_of_nhds.symm
    have h3 : ∀ᶠ z in 𝓝 (γ s), H s (ρ t z) = H t (ρ t z) :=
      hc.eventually (by rw [e]; exact h2)
    filter_upwards [h1, h3] with z hz1 hz3
    rw [hz1, hz3]

/-! ### 2. Continuation of `k`-th roots -/

/-- The principal `k`-th root. -/
def kroot (k : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / k)

theorem kroot_pow {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0) : kroot k z ^ k = z := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [kroot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_log hz]

theorem kroot_ne_zero (k : ℕ) (z : ℂ) : kroot k z ≠ 0 := Complex.exp_ne_zero _

theorem analyticAt_kroot (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (kroot k) z :=
  ((analyticAt_clog hz).div_const).cexp

/-- `γ` carries a continuation of the `k`-th root which starts with the principal root at `t₀`
and ends with `ζ` times it. -/
def RootEnd (k : ℕ) (t₀ : ℂ) (γ : I → ℂ) (ζ : ℂ) : Prop :=
  ∃ ρ : I → ℂ → ℂ, IsContinuation γ ρ ∧ (∀ t, ∀ᶠ z in 𝓝 (γ t), ρ t z ^ k = z) ∧
    ρ 0 =ᶠ[𝓝 t₀] kroot k ∧ ρ 1 =ᶠ[𝓝 t₀] fun z => ζ * kroot k z

/-- A lift `c` of the loop `γ` through `exp` gives a continuation of the `k`-th root, with end
factor `exp ((c 1 - c 0) / k)`. -/
theorem rootEnd_of_lift {k : ℕ} (hk : 0 < k) {t₀ : ℂ} (ht₀ : t₀ ∈ Complex.slitPlane)
    (γ : Path t₀ t₀) (hne : ∀ s, γ s ≠ 0) {c : I → ℂ} (hc : Continuous c)
    (hexp : ∀ s, Complex.exp (c s) = γ s) (h0 : c 0 = Complex.log t₀) :
    RootEnd k t₀ γ (Complex.exp ((c 1 - c 0) / k)) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hu : ∀ s, AnalyticAt ℂ (fun z : ℂ => z) (γ s) := fun s => analyticAt_id
  obtain ⟨hF, hF0, hF1⟩ := cont_log_of_lift (u := fun z : ℂ => z) (γ := γ) (L := Complex.log)
    (c := c) γ.continuous hu hne (by rw [γ.source]; exact analyticAt_clog ht₀)
    (by
      rw [γ.source]
      filter_upwards [eventually_ne_nhds (Complex.slitPlane_ne_zero ht₀)] with z hz
      exact Complex.exp_log hz) hc hexp (by rw [γ.source]; exact h0)
  rw [γ.source] at hF0
  have hF1' := hF1 (by rw [γ.source, γ.target])
  rw [γ.source] at hF1'
  refine ⟨fun t z => Complex.exp (logLift (fun z : ℂ => z) γ c t z / k),
    hF.postcomp (φ := fun w => Complex.exp (w / k)) fun w =>
      ((analyticAt_id).div_const).cexp, fun t => ?_, ?_, ?_⟩
  · filter_upwards [exp_logLift (hu t) (hne t) (hexp t)] with z hz
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', hz]
  · filter_upwards [hF0] with z hz
    rw [hz, kroot]
  · filter_upwards [hF1'] with z hz
    rw [hz, kroot, ← Complex.exp_add]
    congr 1
    ring

/-- Every loop avoiding `0` carries a continuation of the `k`-th root, ending with a `k`-th root
of unity times the principal root. -/
theorem exists_rootEnd {k : ℕ} (hk : 0 < k) {t₀ : ℂ} (ht₀ : t₀ ∈ Complex.slitPlane)
    (γ : Path t₀ t₀) (hne : ∀ s, γ s ≠ 0) : ∃ ζ : ℂ, ζ ^ k = 1 ∧ RootEnd k t₀ γ ζ := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h00 := Complex.slitPlane_ne_zero ht₀
  obtain ⟨c, hc, hc0, hexp⟩ := exists_exp_lift (u := fun z : ℂ => z) (γ := γ) γ.continuous
    (fun s => analyticAt_id) hne (w := Complex.log t₀) (by rw [γ.source, Complex.exp_log h00])
  refine ⟨_, ?_, rootEnd_of_lift hk ht₀ γ hne hc hexp hc0⟩
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_sub, hexp, hexp, γ.source,
    γ.target, div_self h00]

/-- The circle through `t₀ > 0` about `0`, traversed `n` times. -/
def zeroCirc (t₀ : ℝ) (n : ℕ) : Path (t₀ : ℂ) (t₀ : ℂ) where
  toFun s := t₀ * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * ((s : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_nat_mul_two_pi_mul_I]

theorem zeroCirc_apply (t₀ : ℝ) (n : ℕ) (s : I) :
    zeroCirc t₀ n s = t₀ * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * ((s : ℝ) : ℂ)) :=
  rfl

theorem norm_zeroCirc {t₀ : ℝ} (ht₀ : 0 < t₀) (n : ℕ) (s : I) : ‖zeroCirc t₀ n s‖ = t₀ := by
  rw [zeroCirc_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀,
    Complex.norm_exp]
  simp

/-- Every `k`-th root of unity is the end factor of a circle. -/
theorem exists_circ_rootEnd {k : ℕ} (hk : 0 < k) {t₀ : ℝ} (ht₀ : 0 < t₀) {ζ : ℂ}
    (hζ : ζ ^ k = 1) : ∃ n : ℕ, RootEnd k (t₀ : ℂ) (zeroCirc t₀ n) ζ := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have : NeZero k := ⟨hk.ne'⟩
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hk.ne'] at hζ
  have hmem : Units.mk0 ζ hζ0 ∈ rootsOfUnity k ℂ := by
    rw [mem_rootsOfUnity']
    exact hζ
  obtain ⟨n, -, hn⟩ := (Complex.mem_rootsOfUnity k _).1 hmem
  have ht : (t₀ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht₀
  have h00 : (t₀ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero ht
  refine ⟨n, ?_⟩
  have key := rootEnd_of_lift hk ht (zeroCirc t₀ n)
    (fun s => by
      rw [zeroCirc_apply]
      exact mul_ne_zero h00 (Complex.exp_ne_zero _))
    (c := fun s : I => Complex.log t₀ + (n : ℂ) * (2 * Real.pi * Complex.I) * ((s : ℝ) : ℂ))
    (by fun_prop)
    (fun s => by rw [Complex.exp_add, Complex.exp_log h00, zeroCirc_apply])
    (by simp)
  have hn' : Complex.exp (2 * Real.pi * Complex.I * (n / k)) = ζ := hn
  convert key using 1
  rw [← hn']
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, add_zero, add_sub_cancel_left]
  congr 1
  field_simp

/-! ### 3. Germs of logarithmic type in a `k`-th root -/

/-- **Logarithmic type in a `k`-th root.**  `Yf` is holomorphic on the disc `|z| < ρ^k`, and in
the variable `s` with `s^k = z` it is `R(s) + Σ_i q_i(s) L_i(s)` on the punctured disc
`0 < |s| < ρ`, where `R`, `q_i`, `u_i` are holomorphic at every `s` with `s^k ∉ S`, `u_i` does
not vanish there, and `L_i` is a logarithm of `u_i` on the punctured disc.  The set `S`
contains `0` and no other point of the open disc of radius `ρ^k`. -/
structure PowLog (k : ℕ) (ρ : ℝ) (S : Set ℂ) {ι : Type} [Fintype ι] (R : ℂ → ℂ)
    (q u L : ι → ℂ → ℂ) (Yf : ℂ → ℂ) : Prop where
  pos : 0 < ρ
  R_an : ∀ s, s ^ k ∉ S → AnalyticAt ℂ R s
  q_an : ∀ i s, s ^ k ∉ S → AnalyticAt ℂ (q i) s
  u_an : ∀ i s, s ^ k ∉ S → AnalyticAt ℂ (u i) s
  u_ne : ∀ i s, s ^ k ∉ S → u i s ≠ 0
  L_an : ∀ i s, ‖s‖ < ρ → s ≠ 0 → AnalyticAt ℂ (L i) s
  exp_L : ∀ i s, ‖s‖ < ρ → s ≠ 0 → Complex.exp (L i s) = u i s
  eq : ∀ s, ‖s‖ < ρ → s ≠ 0 → Yf (s ^ k) = R s + ∑ i, q i s * L i s
  Y_an : ∀ z, ‖z‖ < ρ ^ k → AnalyticAt ℂ Yf z
  zero_mem : (0 : ℂ) ∈ S
  far : ∀ z ∈ S, z = 0 ∨ ρ ^ k ≤ ‖z‖

theorem norm_lt_of_pow {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {s z : ℂ} (hs : s ^ k = z)
    (hz : ‖z‖ < ρ ^ k) : ‖s‖ < ρ :=
  lt_of_pow_lt_pow_left₀ k hρ.le (by rw [← norm_pow, hs]; exact hz)

theorem eventually_disc {ρ : ℝ} {s₁ : ℂ} (h1 : ‖s₁‖ < ρ) (h2 : s₁ ≠ 0) :
    ∀ᶠ s in 𝓝 s₁, ‖s‖ < ρ ∧ s ≠ 0 :=
  (continuous_norm.continuousAt.eventually_lt continuousAt_const h1).and (eventually_ne_nhds h2)

/-- The acquired terms: `z ↦ q_i(ζ z^{1/k})`, `ζ` a `k`-th root of unity. -/
def eFun {ι : Type} (q : ι → ℂ → ℂ) (k : ℕ) (ζ : ℂ) (i : ι) : ℂ → ℂ :=
  fun z => q i (ζ * kroot k z)

theorem germ_add_sum' {ι : Type} [Fintype ι] {t₀ : ℂ} (Yf : ℂ → ℂ) (e : ι → ℂ → ℂ)
    (a : ι → ℂ) :
    ((fun z => Yf z + ∑ i, a i * e i z : ℂ → ℂ) : GermAt t₀) =
      (Yf : GermAt t₀) + ∑ i, a i • ((e i : ℂ → ℂ) : GermAt t₀) := by
  have h1 : (fun z => Yf z + ∑ i, a i * e i z : ℂ → ℂ) = Yf + ∑ i, a i • e i := by
    funext z
    simp [Finset.sum_apply]
  rw [h1, Germ.coe_add]
  congr 1
  have h2 : ∀ f : ℂ → ℂ, ((f : ℂ → ℂ) : GermAt t₀) = Germ.coeRingHom (𝓝 t₀) f := fun _ => rfl
  rw [h2, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← h2, Germ.coe_smul]

section PowLog

variable {k : ℕ} {ρ : ℝ} {S : Set ℂ} {ι : Type} [Fintype ι] {R : ℂ → ℂ} {q u L : ι → ℂ → ℂ}
  {Yf : ℂ → ℂ}

/-- **The acquired terms are permuted.**  Along a loop whose root continuation ends with the
factor `ζ`, the germ `q_i(ζ' z^{1/k})` continues to `q_i(ζ' ζ z^{1/k})`. -/
theorem cont_eFun (H : PowLog k ρ S R q u L Yf) {t₀ : ℂ} (γ : Loop S t₀) {ζ : ℂ}
    (hγ : RootEnd k t₀ γ.1 ζ) {ζ' : ℂ} (hζ' : ζ' ^ k = 1) (i : ι) :
    Cont γ.1 ((eFun q k ζ' i : ℂ → ℂ) : GermAt t₀) ((eFun q k (ζ' * ζ) i : ℂ → ℂ) : GermAt t₀) := by
  obtain ⟨r, hr, hroot, hr0, hr1⟩ := hγ
  have hr' : IsContinuation γ.1 (fun t z => ζ' * r t z) :=
    hr.postcomp (φ := fun w => ζ' * w) fun w => analyticAt_const.mul analyticAt_id
  have hq : IsContinuation (fun t => (fun t z => ζ' * r t z) t (γ.1 t)) (fun _ => q i) :=
    isContinuation_const fun t => H.q_an i _ (by
      rw [mul_pow, hζ', one_mul, (hroot t).self_of_nhds]
      exact γ.2 t)
  refine ⟨_, hr'.pullback hq, Germ.coe_eq.2 ?_, Germ.coe_eq.2 ?_⟩
  · filter_upwards [hr0] with z hz
    simp only [eFun]
    rw [hz]
  · filter_upwards [hr1] with z hz
    simp only [eFun]
    rw [hz, mul_assoc]

/-- **Continuation of a germ of logarithmic type in a `k`-th root**: along a loop avoiding `S`
whose root continuation ends with the factor `ζ`, the germ continues to
`Yf + Σ_i c_i q_i(ζ z^{1/k})` (with `c_i ∈ 2πi ℤ`). -/
theorem cont_powLog (H : PowLog k ρ S R q u L Yf) (hk : 0 < k) {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ρ ^ k) (γ : Loop S (t₀ : ℂ)) {ζ : ℂ} (hγ : RootEnd k (t₀ : ℂ) γ.1 ζ) :
    ∃ m : ι → ℤ, Cont γ.1 ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ))
      ((fun z => Yf z + ∑ i, (2 * Real.pi * Complex.I * m i) * eFun q k ζ i z : ℂ → ℂ) :
        GermAt (t₀ : ℂ)) := by
  obtain ⟨r, hr, hroot, hr0, hr1⟩ := hγ
  have ht : (t₀ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht0
  have h00 : (t₀ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero ht
  obtain ⟨g, hg⟩ : ∃ g : I → ℂ, g = fun t => r t (γ.1 t) := ⟨_, rfl⟩
  have hr2 : IsContinuation γ.1 r := hr
  have hgc : Continuous g := by rw [hg]; exact hr.continuous_diag γ.1.continuous
  have hpow : ∀ t, g t ^ k = γ.1 t := fun t => by rw [hg]; exact (hroot t).self_of_nhds
  have hS : ∀ t, g t ^ k ∉ S := fun t => by rw [hpow]; exact γ.2 t
  have hnt : ‖(t₀ : ℂ)‖ < ρ ^ k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hd : ∀ t, γ.1 t = (t₀ : ℂ) → ‖g t‖ < ρ ∧ g t ≠ 0 := fun t e =>
    ⟨norm_lt_of_pow H.pos (hpow t) (by rw [e]; exact hnt), fun h => h00 (by
      rw [← e, ← hpow, h, zero_pow hk.ne'])⟩
  have hd0 := hd 0 γ.1.source
  have hd1 := hd 1 γ.1.target
  have hl : ∀ i, ∃ c : I → ℂ, Continuous c ∧ c 0 = L i (g 0) ∧
      ∀ s, Complex.exp (c s) = u i (g s) := fun i =>
    exists_exp_lift (γ := g) (u := u i) hgc (fun s => H.u_an i _ (hS s))
      (fun s => H.u_ne i _ (hS s)) (H.exp_L i _ hd0.1 hd0.2)
  choose c hc hc0 hexp using hl
  have key : ∀ i, IsContinuation g (logLift (u i) g (c i)) ∧
      logLift (u i) g (c i) 0 =ᶠ[𝓝 (g 0)] L i := fun i => by
    obtain ⟨h1, h2, -⟩ := cont_log_of_lift (γ := g) (u := u i) (L := L i) (c := c i) hgc
      (fun s => H.u_an i _ (hS s)) (fun s => H.u_ne i _ (hS s)) (H.L_an i _ hd0.1 hd0.2)
      (by
        filter_upwards [eventually_disc hd0.1 hd0.2] with s hs
        exact H.exp_L i s hs.1 hs.2) (hc i) (hexp i) (hc0 i)
    exact ⟨h1, h2⟩
  have hend : ∀ i, ∃ m : ℤ, logLift (u i) g (c i) 1 =ᶠ[𝓝 (g 1)]
      fun s => L i s + 2 * Real.pi * Complex.I * m := fun i =>
    eventuallyEq_add_int_of_exp_eq
      (analyticAt_logLift (H.u_an i _ (hS 1)) (H.u_ne i _ (hS 1))).continuousAt
      (H.L_an i _ hd1.1 hd1.2).continuousAt (by
        filter_upwards [exp_logLift (c := c i) (H.u_an i _ (hS 1)) (H.u_ne i _ (hS 1))
          (hexp i 1), eventually_disc hd1.1 hd1.2] with s h1 h2
        rw [h1, H.exp_L i s h2.1 h2.2])
  choose m hm using hend
  have hH : IsContinuation g (fun t s => R s + ∑ i, q i s * logLift (u i) g (c i) t s) :=
    ⟨fun t => (H.R_an _ (hS t)).add (Finset.analyticAt_fun_sum _ fun i _ =>
      (H.q_an i _ (hS t)).mul ((key i).1.analyticAt t)), fun t => by
      filter_upwards [eventually_all.2 fun i => (key i).1.locally_eq t] with s hs
      filter_upwards [eventually_all.2 hs] with z hz
      simp only [hz]⟩
  have hpb : IsContinuation γ.1
      (fun t z => (fun t s => R s + ∑ i, q i s * logLift (u i) g (c i) t s) t (r t z)) :=
    hr2.pullback (by rw [← hg]; exact hH)
  refine ⟨m, _, hpb, Germ.coe_eq.2 ?_, Germ.coe_eq.2 ?_⟩
  · have A : ∀ᶠ s in 𝓝 (g 0), R s + ∑ i, q i s * logLift (u i) g (c i) 0 s = Yf (s ^ k) := by
      filter_upwards [eventually_all.2 fun i => (key i).2, eventually_disc hd0.1 hd0.2]
        with s hs hds
      rw [H.eq s hds.1 hds.2]
      simp only [hs]
    have hc0' : ContinuousAt (r 0) (γ.1 0) := (hr.analyticAt 0).continuousAt
    have hg0 : g 0 = r 0 (γ.1 0) := by rw [hg]
    rw [hg0] at A
    have A' := hc0'.eventually A
    have B := hroot 0
    rw [γ.1.source] at A' B
    filter_upwards [A', B] with z hz1 hz2
    rw [hz1, hz2]
  · have A : ∀ᶠ s in 𝓝 (g 1), R s + ∑ i, q i s * logLift (u i) g (c i) 1 s =
        Yf (s ^ k) + ∑ i, (2 * Real.pi * Complex.I * m i) * q i s := by
      filter_upwards [eventually_all.2 hm, eventually_disc hd1.1 hd1.2] with s hs hds
      rw [H.eq s hds.1 hds.2]
      simp only [hs]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hc1' : ContinuousAt (r 1) (γ.1 1) := (hr.analyticAt 1).continuousAt
    have hg1 : g 1 = r 1 (γ.1 1) := by rw [hg]
    rw [hg1] at A
    have A' := hc1'.eventually A
    have B := hroot 1
    rw [γ.1.target] at A' B
    filter_upwards [A', B, hr1] with z hz1 hz2 hz3
    simp only [eFun]
    rw [hz1, hz2]
    simp only [hz3]

/-- **The branches**: every branch is `Yf + 2πi Σ_i m_i q_i(ζ z^{1/k})` with `ζ^k = 1` and
integers `m_i`. -/
theorem branches_powLog (H : PowLog k ρ S R q u L Yf) (hk : 0 < k) {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ρ ^ k) {b : GermAt (t₀ : ℂ)}
    (hb : b ∈ branches S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ))) :
    ∃ ζ : ℂ, ζ ^ k = 1 ∧ ∃ m : ι → ℤ, b =
      ((fun z => Yf z + ∑ i, (2 * Real.pi * Complex.I * m i) * eFun q k ζ i z : ℂ → ℂ) :
        GermAt (t₀ : ℂ)) := by
  obtain ⟨γ, hγ⟩ := hb
  obtain ⟨ζ, hζ, hre⟩ := exists_rootEnd hk (Complex.ofReal_mem_slitPlane.2 ht0) γ.1
    fun s h => γ.2 s (h ▸ H.zero_mem)
  obtain ⟨m, hm⟩ := cont_powLog H hk ht0 ht1 γ hre
  exact ⟨ζ, hζ, m, hγ.unique hm⟩

/-! ### 4. The branch space claim for germs of logarithmic type in a `k`-th root -/

/-- **The branch space claim for germs of logarithmic type in a `k`-th root.**  At every
`t₀ ∈ (0, ρ^k)` outside `S`, the germ of `Yf` (if nonzero) satisfies the conclusion of the branch
space claim.

The differences `γY - Y` are combinations of the multivalued functions `q_i(ζ z^{1/k})`, which
the monodromy permutes through the cyclic group `μ_k`; the monodromy is not unipotent.  The
proof is nevertheless representation-theoretic: `Y` is holomorphic at `0`, so the circles
about `0` fix `Y`, and they realise every element of `μ_k` (`trivialCosocle_of_return`). -/
theorem claimAt_powLog (H : PowLog k ρ S R q u L Yf) (hk : 0 < k) {t₀ : ℝ} (ht0 : 0 < t₀)
    (ht1 : t₀ < ρ ^ k) (h0 : (t₀ : ℂ) ∉ S) (hY : ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) ≠ 0) :
    ClaimAt S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  have ht : (t₀ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht0
  have hbr : ∀ γ : Loop S (t₀ : ℂ), ∃ ζ : ℂ, ζ ^ k = 1 ∧ RootEnd k (t₀ : ℂ) γ.1 ζ ∧
      ∃ a : ι → ℂ, Cont γ.1 ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ))
        ((Yf : GermAt (t₀ : ℂ)) + ∑ i, a i • ((eFun q k ζ i : ℂ → ℂ) : GermAt (t₀ : ℂ))) := by
    intro γ
    obtain ⟨ζ, hζ, hre⟩ := exists_rootEnd hk ht γ.1 fun s h => γ.2 s (h ▸ H.zero_mem)
    obtain ⟨m, hm⟩ := cont_powLog H hk ht0 ht1 γ hre
    rw [germ_add_sum'] at hm
    exact ⟨ζ, hζ, hre, _, hm⟩
  have hc : Continuable S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) := fun γ => by
    obtain ⟨ζ, -, -, a, ha⟩ := hbr γ
    exact ⟨_, ha⟩
  set E : Set (GermAt (t₀ : ℂ)) := Set.range
    fun x : {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset k (1 : ℂ)} × ι =>
      ((eFun q k x.1 x.2 : ℂ → ℂ) : GermAt (t₀ : ℂ)) with hE
  have hmemE : ∀ ζ : ℂ, ζ ^ k = 1 → ∀ i, ((eFun q k ζ i : ℂ → ℂ) : GermAt (t₀ : ℂ)) ∈ E :=
    fun ζ hζ i => ⟨(⟨ζ, (Polynomial.mem_nthRootsFinset hk 1).2 hζ⟩, i), rfl⟩
  have hdiff : diffSpace S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) ≤ span ℂ E := by
    rw [diffSpace, span_le]
    rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
    obtain ⟨ζ, hζ, -, a, ha⟩ := hbr γ
    rw [hγ.unique ha, add_sub_cancel_left]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (hmemE ζ hζ i))
  have hle : branchSpace S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) ≤
      span ℂ (insert ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) E) := by
    rw [branchSpace, span_le]
    rintro b ⟨γ, hγ⟩
    obtain ⟨ζ, hζ, -, a, ha⟩ := hbr γ
    rw [hγ.unique ha]
    refine add_mem (subset_span (Set.mem_insert _ _)) (sum_mem fun i _ => smul_mem _ _ ?_)
    exact subset_span (Set.mem_insert_of_mem _ (hmemE ζ hζ i))
  have : FiniteDimensional ℂ (span ℂ (insert ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ)) E)) :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert _)
  have : Module.Finite ℂ (branchSpace S (t₀ : ℂ) ((Yf : ℂ → ℂ) : GermAt (t₀ : ℂ))) :=
    Submodule.finiteDimensional_of_le hle
  refine claimAt_of_trivialCosocle h0 hc hY (trivialCosocle_of_return _ _ fun g => ?_)
  obtain ⟨γ, hγ⟩ := orbit_mem_branches h0 hc g
  obtain ⟨ζ, hζ, hre, a, -⟩ := hbr γ
  have hζ0 : ζ ≠ 0 := fun h => by simp [h, hk.ne'] at hζ
  have hζi : ζ⁻¹ ^ k = 1 := by rw [inv_pow, hζ, inv_one]
  obtain ⟨n, hn⟩ := exists_circ_rootEnd hk ht0 hζi
  have hnorm : ‖(t₀ : ℂ)‖ = t₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  let cl : Loop S (t₀ : ℂ) := ⟨zeroCirc t₀ n, fun s hs => by
    rcases H.far _ hs with h | h
    · have := norm_zeroCirc ht0 n s
      rw [h, norm_zero] at this
      exact ht0.ne this
    · rw [norm_zeroCirc ht0] at h
      exact absurd ht1 (not_lt.2 h)⟩
  refine ⟨FreeMonoid.of γ, FreeMonoid.of cl, ?_, ?_, fun d hd => ?_⟩
  · rw [loopRep_of]
    exact Subtype.ext (loopAct_eq hc γ _ hγ)
  · rw [loopRep_of]
    exact Subtype.ext (loopAct_eq hc cl _ (Cont.of_analytic _ fun s => H.Y_an _ (by
      rw [show cl.1 s = zeroCirc t₀ n s from rfl, norm_zeroCirc ht0]; exact ht1)))
  · rw [loopRep_of, loopRep_of]
    have hdE : (d : GermAt (t₀ : ℂ)) ∈ span ℂ E := hdiff (by
      rw [← map_branchDiff_loopRep h0 hc]
      exact Submodule.mem_map_of_mem hd)
    have P : ∀ x ∈ span ℂ E, ∃ x', Cont cl.1 x x' ∧ Cont γ.1 x' x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨⟨ζ', hζ'⟩, i⟩, rfl⟩ := hx
        have hζ'' := (Polynomial.mem_nthRootsFinset hk 1).1 hζ'
        refine ⟨_, cont_eFun H cl hn hζ'' i, ?_⟩
        have := cont_eFun H γ hre (ζ' := ζ' * ζ⁻¹) (by rw [mul_pow, hζ'', hζi, one_mul]) i
        rwa [inv_mul_cancel_right₀ hζ0] at this
      | zero => exact ⟨0, Cont.zero _, Cont.zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', h1, h2⟩ := hx
        obtain ⟨y', h3, h4⟩ := hy
        exact ⟨x' + y', h1.add h3, h2.add h4⟩
      | smul a x _ hx =>
        obtain ⟨x', h1, h2⟩ := hx
        exact ⟨a • x', h1.smul a, h2.smul a⟩
    obtain ⟨x', h1, h2⟩ := P _ hdE
    have e1 := loopAct_eq hc cl d h1
    exact Subtype.ext (loopAct_eq hc γ _ (e1 ▸ h2))

end PowLog

/-! ### 5. The class: observable `x^k`, polynomial densities on finitely many real intervals -/

/-- The primitive `k`-th root of unity `exp (2πi/k)`. -/
def omega (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

theorem omega_pow_pow {k : ℕ} (hk : 0 < k) (l : ℕ) : (omega k ^ l) ^ k = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, omega, (Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one,
    one_pow]

theorem norm_omega_pow_mul {k : ℕ} (hk : 0 < k) (l : ℕ) (s : ℂ) : ‖omega k ^ l * s‖ = ‖s‖ := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (omega_pow_pow hk l) hk.ne', one_mul]

theorem sum_pow_root {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∑ l : Fin k, (omega k ^ (l : ℕ)) ^ m = if k ∣ m then (k : ℂ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp k hk.ne'
  rw [Fin.sum_univ_eq_sum_range (fun l => (omega k ^ l) ^ m) k]
  have e : ∀ l : ℕ, (omega k ^ l) ^ m = (omega k ^ m) ^ l := fun l => by
    rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [e]
  split_ifs with h
  · rw [omega, (hω.pow_eq_one_iff_dvd m).2 h]
    simp
  · have hx : omega k ^ m ≠ 1 := fun e => h ((hω.pow_eq_one_iff_dvd m).1 e)
    have h1 := mul_geom_sum (omega k ^ m) k
    have h0 : (omega k ^ m) ^ k = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omega, hω.pow_eq_one, one_pow]
    rw [h0, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hx)

/-- **Multisection.**  `Σ_m M_{km} (s^k)^m = (1/k) Σ_{l<k} Σ_m M_m (ω^l s)^m`. -/
theorem multisection {k : ℕ} (hk : 0 < k) (M : ℕ → ℂ) (s : ℂ)
    (hs : ∀ l : Fin k, Summable fun m => M m * (omega k ^ (l : ℕ) * s) ^ m) :
    HasSum (fun m => M (k * m) * (s ^ k) ^ m)
      ((k : ℂ)⁻¹ * ∑ l : Fin k, ∑' m, M m * (omega k ^ (l : ℕ) * s) ^ m) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h1 : HasSum (fun m => ∑ l : Fin k, M m * (omega k ^ (l : ℕ) * s) ^ m)
      (∑ l : Fin k, ∑' m, M m * (omega k ^ (l : ℕ) * s) ^ m) :=
    hasSum_sum fun l _ => (hs l).hasSum
  have h2 : (fun m => ∑ l : Fin k, M m * (omega k ^ (l : ℕ) * s) ^ m) =
      fun m => if k ∣ m then (k : ℂ) * (M m * s ^ m) else 0 := by
    funext m
    have : ∀ l : Fin k, M m * (omega k ^ (l : ℕ) * s) ^ m =
        (M m * s ^ m) * (omega k ^ (l : ℕ)) ^ m := fun l => by rw [mul_pow]; ring
    simp_rw [this, ← Finset.mul_sum, sum_pow_root hk m]
    split_ifs <;> ring
  rw [h2] at h1
  have h3 := (Function.Injective.hasSum_iff
    (f := fun m => if k ∣ m then (k : ℂ) * (M m * s ^ m) else 0) (g := fun m => k * m)
    (mul_right_injective₀ hk.ne') (fun x hx => by
      have : ¬ k ∣ x := fun ⟨c, hc⟩ => hx ⟨c, hc.symm⟩
      simp [this])).2 h1
  have h4 := h3.mul_left (k : ℂ)⁻¹
  convert h4 using 1
  funext m
  simp only [Function.comp, dvd_mul_right, ↓reduceIte, pow_mul]
  field_simp

theorem analyticAt_intervalR' (n : ℕ) (a b : Fin n → ℝ) (p : Fin n → Polynomial ℂ) {z : ℂ}
    (hz : z ≠ 0) : AnalyticAt ℂ (intervalR n a b p) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hz] with w hw
  unfold intervalR logTail
  fun_prop (disch := assumption)

theorem analyticAt_intervalQ' (p : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (intervalQ p) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hz] with w hw
  unfold intervalQ
  exact (p.differentiable.differentiableAt.comp w (differentiableAt_inv hw)).mul
    (differentiableAt_inv hw)

theorem analyticAt_intervalU' (a b : ℝ) {z : ℂ} (hz : 1 - z * (b : ℂ) ≠ 0) :
    AnalyticAt ℂ (intervalU a b) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hc : ContinuousAt (fun w : ℂ => 1 - w * (b : ℂ)) z := by fun_prop
  filter_upwards [hc.eventually_ne hz] with w hw
  unfold intervalU
  fun_prop (disch := assumption)

theorem analyticAt_comp_mul {g : ℂ → ℂ} {c s : ℂ} (h : AnalyticAt ℂ g (c * s)) :
    AnalyticAt ℂ (fun s => g (c * s)) s :=
  h.comp (f := fun s => c * s) (analyticAt_const.mul analyticAt_id)

section IntervalPow

variable {n : ℕ} (a b : Fin n → ℝ) (p : Fin n → Polynomial ℂ) {k : ℕ}

/-- The singular set in the `t`-plane: the `k`-th powers of `0` and of the inverse endpoints. -/
def powSing (k : ℕ) : Set ℂ := (fun s : ℂ => s ^ k) '' intervalSing a b

theorem finite_powSing (k : ℕ) : (powSing a b k).Finite := (finite_intervalSing a b).image _

variable {a b}

theorem rot_notMem (hk : 0 < k) {s : ℂ} (hs : s ^ k ∉ powSing a b k) (l : ℕ) :
    omega k ^ l * s ∉ intervalSing a b := fun h =>
  hs ⟨_, h, by simp only; rw [mul_pow, omega_pow_pow hk, one_mul]⟩

variable (a b)

theorem summable_powMoment (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ)
    (hab : ∀ j, ρ * |a j| ≤ 1 ∧ ρ * |b j| ≤ 1) {t : ℂ} (ht : ‖t‖ < ρ ^ k) :
    Summable fun m => intervalMoment n a b p (k * m) * t ^ m := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t hk
  have hsn : ‖s‖ < ρ := norm_lt_of_pow hρ hs ht
  have := (multisection hk (intervalMoment n a b p) s fun l =>
    summable_intervalMoment a b p fun j =>
      ⟨norm_mul_lt_one (hab j).1 (by rwa [norm_omega_pow_mul hk]),
        norm_mul_lt_one (hab j).2 (by rwa [norm_omega_pow_mul hk])⟩).summable
  rwa [hs] at this

/-- **The moment series of the observable `x^k` is of logarithmic type in a `k`-th root.** -/
theorem powLog_interval (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ)
    (hab : ∀ j, ρ * |a j| ≤ 1 ∧ ρ * |b j| ≤ 1) :
    PowLog k ρ (powSing a b k)
      (fun s => (k : ℂ)⁻¹ * ∑ l : Fin k, intervalR n a b p (omega k ^ (l : ℕ) * s))
      (fun (x : Fin k × Fin n) s => (k : ℂ)⁻¹ * intervalQ (p x.2) (omega k ^ (x.1 : ℕ) * s))
      (fun (x : Fin k × Fin n) s => intervalU (a x.2) (b x.2) (omega k ^ (x.1 : ℕ) * s))
      (fun (x : Fin k × Fin n) s => intervalL (a x.2) (b x.2) (omega k ^ (x.1 : ℕ) * s))
      (seriesSum fun m => intervalMoment n a b p (k * m)) := by
  have hc : ∀ s : ℂ, ‖s‖ < ρ → ∀ (l : ℕ) (j : Fin n),
      ‖omega k ^ l * s * (a j : ℂ)‖ < 1 ∧ ‖omega k ^ l * s * (b j : ℂ)‖ < 1 := fun s hs l j =>
    ⟨norm_mul_lt_one (hab j).1 (by rwa [norm_omega_pow_mul hk]),
      norm_mul_lt_one (hab j).2 (by rwa [norm_omega_pow_mul hk])⟩
  have hsl : ∀ c : ℂ, ‖c‖ < 1 → 1 - c ∈ Complex.slitPlane := fun c hc => by
    have := Complex.mem_slitPlane_of_norm_lt_one (z := -c) (by rwa [norm_neg])
    rwa [← sub_eq_add_neg] at this
  refine ⟨hρ, fun s hs => ?_, fun x s hs => ?_, fun x s hs => ?_, fun x s hs => ?_,
    fun x s hs hs0 => ?_, fun x s hs hs0 => ?_, fun s hs hs0 => ?_, fun z hz => ?_, ?_, ?_⟩
  · refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => ?_)
    exact analyticAt_comp_mul (analyticAt_intervalR' n a b p
      (ne_zero_of_notMem_intervalSing (rot_notMem hk hs l)))
  · exact analyticAt_const.mul (analyticAt_comp_mul (analyticAt_intervalQ' _
      (ne_zero_of_notMem_intervalSing (rot_notMem hk hs x.1))))
  · exact analyticAt_comp_mul (analyticAt_intervalU' _ _
      (one_sub_mul_right_ne_zero (rot_notMem hk hs x.1) x.2))
  · exact div_ne_zero (one_sub_mul_left_ne_zero (rot_notMem hk hs x.1) x.2)
      (one_sub_mul_right_ne_zero (rot_notMem hk hs x.1) x.2)
  · have ha : ∀ c : ℂ, AnalyticAt ℂ (fun w : ℂ => 1 - omega k ^ (x.1 : ℕ) * w * c) s := fun c =>
      analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
    exact ((ha _).clog (hsl _ (hc s hs x.1 x.2).1)).sub ((ha _).clog (hsl _ (hc s hs x.1 x.2).2))
  · have h1 := Complex.slitPlane_ne_zero (hsl _ (hc s hs x.1 x.2).1)
    have h2 := Complex.slitPlane_ne_zero (hsl _ (hc s hs x.1 x.2).2)
    simp only [intervalL, intervalU]
    rw [Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2]
  · have hsum : ∀ l : Fin k, HasSum
        (fun m => intervalMoment n a b p m * (omega k ^ (l : ℕ) * s) ^ m)
        (intervalR n a b p (omega k ^ (l : ℕ) * s) + ∑ j, intervalQ (p j) (omega k ^ (l : ℕ) * s) *
          intervalL (a j) (b j) (omega k ^ (l : ℕ) * s)) := fun l =>
      hasSum_intervalMoment a b p
        (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hs0) fun j => hc s hs l j
    have h := (multisection hk (intervalMoment n a b p) s fun l => (hsum l).summable).tsum_eq
    simp_rw [(hsum _).tsum_eq] at h
    rw [seriesSum, h, Fintype.sum_prod_type, Finset.sum_add_distrib, mul_add, Finset.mul_sum
      (a := (k : ℂ)⁻¹) (f := fun l : Fin k => ∑ j, intervalQ (p j) (omega k ^ (l : ℕ) * s) *
          intervalL (a j) (b j) (omega k ^ (l : ℕ) * s))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact analyticOnNhd_seriesSum_disc (pow_pos hρ k)
      (fun t ht => summable_powMoment a b p hk hρ hab ht) z (mem_ball_zero_iff.2 hz)
  · exact ⟨0, Set.mem_insert _ _, zero_pow hk.ne'⟩
  · rintro _ ⟨w, hw, rfl⟩
    have key : ∀ c : ℝ, ρ * |c| ≤ 1 → ((c : ℂ)⁻¹) ^ k = 0 ∨ ρ ^ k ≤ ‖((c : ℂ)⁻¹) ^ k‖ := by
      intro c hc
      rcases eq_or_ne c 0 with rfl | h
      · left; simp [hk.ne']
      · right
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        refine pow_le_pow_left₀ hρ.le ?_ k
        rw [le_inv_comm₀ hρ (abs_pos.2 h), ← one_div, le_div_iff₀ hρ, mul_comm]
        exact hc
    rcases hw with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left; exact zero_pow hk.ne'
    · exact key _ (hab j).1
    · exact key _ (hab j).2

/-- **The branch space claim for the observable `x^k` against polynomial densities on finitely many
real intervals** (`k ≥ 1`): the moments are `M_m = Σ_j ∫_{a_j}^{b_j} x^{km} p_j(x) dx`.

No hypothesis on the endpoints or on the coefficients of the densities: **no arithmetic is
used**, although for `k ≥ 2` the acquired terms `p_j(ζ t^{-1/k}) ζ t^{-1/k}` are multivalued and
the monodromy is not unipotent. -/
theorem claimFor_interval_pow (hk : 0 < k) (hne : ∃ m, intervalMoment n a b p (k * m) ≠ 0) :
    ClaimFor fun m => intervalMoment n a b p (k * m) := by
  set A : ℝ := ∑ j, (|a j| + |b j|) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => by positivity
  have hab : ∀ j, 1 / (1 + A) * |a j| ≤ 1 ∧ 1 / (1 + A) * |b j| ≤ 1 := by
    intro j
    have hj : |a j| + |b j| ≤ A :=
      Finset.single_le_sum (f := fun j => |a j| + |b j|) (fun i _ => by positivity)
        (Finset.mem_univ j)
    constructor
    · rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (a j), abs_nonneg (b j)]
    · rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (a j), abs_nonneg (b j)]
  have hρ : (0 : ℝ) < 1 / (1 + A) := by positivity
  have hs : ∀ t : ℂ, ‖t‖ < (1 / (1 + A)) ^ k →
      Summable fun m => intervalMoment n a b p (k * m) * t ^ m :=
    fun t ht => summable_powMoment a b p hk hρ hab ht
  refine ⟨(1 / (1 + A)) ^ k, pow_pos hρ k, hs, powSing a b k, finite_powSing a b k,
    fun t₀ h0 h1 hS => ?_⟩
  refine claimAt_powLog (powLog_interval a b p hk hρ hab) hk h0 h1 hS
    (germ_seriesSum_ne_zero (pow_pos hρ k) hs hne ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact h1

/-- The branch space claim for every semialgebraic pair whose moments are those of the observable
`x^k` against polynomial densities on finitely many intervals. -/
theorem claimFor_pair_of_interval_pow (hk : 0 < k) (P : SemialgPair)
    (hP : ∀ m, P.moment m = intervalMoment n a b p (k * m)) (hne : ∃ m, P.moment m ≠ 0) :
    ClaimFor P.moment := by
  have h : P.moment = fun m => intervalMoment n a b p (k * m) := funext hP
  rw [h] at hne ⊢
  exact claimFor_interval_pow a b p hk hne

end IntervalPow

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.trivialCosocle_of_return
#print axioms SemialgMoments.BranchClaim.trivialCosocle_of_average
#print axioms SemialgMoments.BranchClaim.cont_powLog
#print axioms SemialgMoments.BranchClaim.claimAt_powLog
#print axioms SemialgMoments.BranchClaim.powLog_interval
#print axioms SemialgMoments.BranchClaim.claimFor_interval_pow
#print axioms SemialgMoments.BranchClaim.claimFor_pair_of_interval_pow
