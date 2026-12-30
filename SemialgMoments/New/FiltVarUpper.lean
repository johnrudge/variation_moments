module

public import SemialgMoments.New.BranchSplit
public import SemialgMoments.New.SASpan
public import SemialgMoments.New.SurveyStatements
public import SemialgMoments.New.GaussManin
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Filtered variation, the sharp test: the upper bound `π^k/(m+1)^d` in `k + d` variables

Advice note of 20 December, §3 ("Upper bound").  Everything here is unconditional.

* `OneTerm N f g M`: the one-term data `(f, g)` on `ℝ^N` is semialgebraic over `ℝ_alg`, with
  moments `M`.
* `OneTerm.append`: appending a unit interval, with observable multiplied by the new variable,
  divides the `m`-th moment by `m + 1`.
* `exists_pair_div_pow_of_mem_saSpan`: **general form.**  If `A ∈ 𝒮_q` then `A/(m+1)^d` is the
  moment sequence of a semialgebraic pair in at most `q + d` variables.
* `exists_polyPair_pi_pow_div`: **the test family.**  For all `k, d ≥ 0` there is a one-term pair
  in exactly `k + d + 1` variables, a bounded semialgebraic domain with unit density and a
  polynomial observable with rational coefficients (`IsPolyData`), whose moments are
  `π^k/(m+1)^{d+1}`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open MeasureTheory Set Problem26
open OAI.NumberTheory.Transcendence

/-- The uniform density on `(0,1)`. -/
def unitInd (a : ℝ) : ℂ := if 0 < a ∧ a < 1 then 1 else 0

theorem unitInd_eq (a : ℝ) : unitInd a = (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) a := by
  simp [unitInd, Set.indicator, Set.mem_Ioo]

theorem integrable_pow_mul_unitInd (m : ℕ) : Integrable (fun a : ℝ => (a : ℂ) ^ m * unitInd a) := by
  have h : (fun a : ℝ => (a : ℂ) ^ m * unitInd a)
      = (Ioo (0 : ℝ) 1).indicator (fun a : ℝ => (a : ℂ) ^ m) := by
    funext a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1 <;> simp [unitInd_eq, ha]
  rw [h, integrable_indicator_iff measurableSet_Ioo]
  have hc : Continuous (fun a : ℝ => (a : ℂ) ^ m) := by fun_prop
  exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem integral_pow_mul_unitInd (m : ℕ) :
    ∫ a : ℝ, (a : ℂ) ^ m * unitInd a = 1 / ((m : ℂ) + 1) := by
  have h : (fun a : ℝ => (a : ℂ) ^ m * unitInd a)
      = (Ioo (0 : ℝ) 1).indicator (fun a : ℝ => (a : ℂ) ^ m) := by
    funext a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1 <;> simp [unitInd_eq, ha]
  rw [h, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h2 : (fun a : ℝ => (a : ℂ) ^ m) = fun a : ℝ => ((a ^ m : ℝ) : ℂ) := by
    funext a; push_cast; rfl
  rw [h2, intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  simp

/-! ## Appending a unit interval -/

section Append
variable {N : ℕ}

/-- The observable times the new variable (coordinate `0`). -/
def appF (f : (Fin N → ℝ) → ℂ) : (Fin (N + 1) → ℝ) → ℂ :=
  fun y => (y 0 : ℂ) * f (fun i => y i.succ)

/-- The density times the uniform density of the new variable. -/
def appG (g : (Fin N → ℝ) → ℂ) : (Fin (N + 1) → ℝ) → ℂ :=
  fun y => unitInd (y 0) * g (fun i => y i.succ)

theorem app_eq (f g : (Fin N → ℝ) → ℂ) (m : ℕ) :
    (fun y => appF f y ^ m * appG g y) = (fun z : ℝ × (Fin N → ℝ) =>
      ((z.1 : ℂ) ^ m * unitInd z.1) * (f z.2 ^ m * g z.2)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0) := by
  funext y
  simp only [appF, appG, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, mul_pow]
  have ht : Fin.tail y = fun i => y i.succ := rfl
  rw [ht]
  ring

theorem integrable_app {f g : (Fin N → ℝ) → ℂ} {m : ℕ} (h : Integrable (fun x => f x ^ m * g x)) :
    Integrable (fun y => appF f y ^ m * appG g y) := by
  rw [app_eq]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 ?_
  exact (integrable_pow_mul_unitInd m).mul_prod h

theorem integral_app (f g : (Fin N → ℝ) → ℂ) (m : ℕ) :
    ∫ y, appF f y ^ m * appG g y = (∫ x, f x ^ m * g x) / ((m : ℂ) + 1) := by
  rw [app_eq]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  simp only [Function.comp_def]
  rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)
    (fun z : ℝ × (Fin N → ℝ) => ((z.1 : ℂ) ^ m * unitInd z.1) * (f z.2 ^ m * g z.2))]
  rw [show (volume : Measure (ℝ × (Fin N → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul (fun a : ℝ => (a : ℂ) ^ m * unitInd a) (fun x => f x ^ m * g x),
    integral_pow_mul_unitInd]
  ring

end Append

/-! ## One-term data -/

/-- One-term semialgebraic data over `ℝ_alg` on `ℝ^N` with moment sequence `M`. -/
structure OneTerm (N : ℕ) (f g : (Fin N → ℝ) → ℂ) (M : ℕ → ℂ) : Prop where
  sa_f : Geo.SA ∅ f
  sa_g : Geo.SA ∅ g
  integrable : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)
  moment : ∀ m : ℕ, ∫ x, f x ^ m * g x = M m

namespace OneTerm
variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ}

/-- One-term data as a semialgebraic pair. -/
def pair (h : OneTerm N f g M) : SemialgPair where
  r := 1
  N := fun _ => N
  f := fun _ => f
  g := fun _ => g
  semialg_f := fun _ => semialgFun_iff.2 h.sa_f
  semialg_g := fun _ => semialgFun_iff.2 h.sa_g
  integrable := fun _ m => h.integrable m

theorem pair_moment (h : OneTerm N f g M) (m : ℕ) : h.pair.moment m = M m := by
  show ∑ _i : Fin 1, ∫ x, f x ^ m * g x = M m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, h.moment]

theorem congr (h : OneTerm N f g M) {M' : ℕ → ℂ} (hM : ∀ m, M m = M' m) : OneTerm N f g M' :=
  ⟨h.sa_f, h.sa_g, h.integrable, fun m => (h.moment m).trans (hM m)⟩

/-- **Appending a unit interval** divides the `m`-th moment by `m + 1`. -/
theorem append (h : OneTerm N f g M) :
    OneTerm (N + 1) (appF f) (appG g) (fun m => M m / ((m : ℂ) + 1)) where
  sa_f := by
    have := h.sa_f
    unfold appF
    sadef
  sa_g := by
    have := h.sa_g
    unfold appG unitInd
    sadef
  integrable := fun m => integrable_app (h.integrable m)
  moment := fun m => by rw [integral_app, h.moment]

/-- Appending `d` unit intervals. -/
theorem exists_append (h : OneTerm N f g M) (d : ℕ) :
    ∃ f' g' : (Fin (N + d) → ℝ) → ℂ, OneTerm (N + d) f' g' (fun m => M m / ((m : ℂ) + 1) ^ d) := by
  induction d with
  | zero => exact ⟨f, g, h.congr fun m => by simp⟩
  | succ d ih =>
    obtain ⟨f', g', h'⟩ := ih
    exact ⟨appF f', appG g', h'.append.congr fun m => by rw [pow_succ, div_div]⟩

end OneTerm

/-! ## The general form: `A ∈ 𝒮_q` gives `A/(m+1)^d` in `q + d` variables -/

/-- Scaling the densities of a pair by an algebraic number. -/
def smulPair (P : SemialgPair) (c : ℂ) (hc : c ∈ KZ.Qbar) : SemialgPair where
  r := P.r
  N := P.N
  f := P.f
  g i x := c * P.g i x
  semialg_f := P.semialg_f
  semialg_g i := by
    have h := semialgFun_iff.1 (P.semialg_g i)
    have hc' : Geo.SA ∅ (fun _ : Fin (P.N i) → ℝ => c) := sa_qbar hc
    exact semialgFun_iff.2 (by sadef)
  integrable i m := by
    refine ((P.integrable i m).const_mul c).congr (Filter.Eventually.of_forall fun x => ?_)
    ring

theorem smulPair_moment (P : SemialgPair) (c : ℂ) (hc : c ∈ KZ.Qbar) (m : ℕ) :
    (smulPair P c hc).moment m = c * P.moment m := by
  simp only [SemialgPair.moment, smulPair]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- A real semialgebraic integral in `n` variables as one-term data with constant observable. -/
theorem oneTerm_of_isSARealIn {n : ℕ} {r : ℝ} (h : IsSARealIn n r) :
    ∃ g : (Fin n → ℝ) → ℂ, OneTerm n (fun _ => 1) g (fun _ => (r : ℂ)) := by
  obtain ⟨φ, hφ, hi, rfl⟩ := h
  refine ⟨fun x => ((φ x : ℝ) : ℂ), ?_, ?_, fun m => ?_, fun m => ?_⟩
  · sadef
  · sadef
  · simp only [one_pow, one_mul]
    exact hi.ofReal
  · simp only [one_pow, one_mul]
    exact integral_ofReal

/-- **General upper bound.**  If `A ∈ 𝒮_q` then for every `d` the sequence `A/(m+1)^d` is the
moment sequence of a semialgebraic pair over `ℝ_alg` all of whose terms have at most `q + d`
variables. -/
theorem exists_pair_div_pow_of_mem_saSpan {q : ℕ} {A : ℂ} (hA : A ∈ saSpan q) (d : ℕ) :
    ∃ P : SemialgPair, (∀ i, P.N i ≤ q + d) ∧ ∀ m : ℕ, P.moment m = A / ((m : ℂ) + 1) ^ d := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := hx
    obtain ⟨g, hg⟩ := oneTerm_of_isSARealIn hr
    obtain ⟨f', g', h'⟩ := hg.exists_append d
    exact ⟨h'.pair, fun _ => Nat.add_le_add_right hn d, fun m => h'.pair_moment m⟩
  | zero => exact ⟨emptyPair, fun i => i.elim0, fun m => by rw [emptyPair_moment]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hPm⟩ := hx
    obtain ⟨Q, hQ, hQm⟩ := hy
    refine ⟨P.add Q, fun i => ?_, fun m => by rw [SemialgPair.add_moment, hPm, hQm, add_div]⟩
    show SemialgPair.addN P Q (finSumFinEquiv.symm i) ≤ q + d
    rcases finSumFinEquiv.symm i with a | b
    · exact hP a
    · exact hQ b
  | smul c x _ hx =>
    obtain ⟨P, hP, hPm⟩ := hx
    refine ⟨smulPair P c c.2, hP, fun m => ?_⟩
    rw [smulPair_moment, hPm]
    show _ = (c : ℂ) * x / _
    ring

/-! ## The base pair: `π^k/(m+1)` in `k + 1` variables, unit density, polynomial observable -/

section Base

/-- The real uniform density on `(0,1)`. -/
def uI (a : ℝ) : ℝ := if 0 < a ∧ a < 1 then 1 else 0

/-- `Q(u) = ∏ (1 + u_i²)`. -/
def Qr {k : ℕ} (u : Fin k → ℝ) : ℝ := ∏ i, (1 + u i ^ 2)

theorem one_le_Qr {k : ℕ} (u : Fin k → ℝ) : 1 ≤ Qr u :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun i _ => by nlinarith [sq_nonneg (u i)]

/-- The gate `0 < x₁ < 4^k / Q(u)`, in polynomial form. -/
def gate (k : ℕ) (Q a : ℝ) : ℝ := if 0 < a ∧ a * Q < 4 ^ k then 1 else 0

/-- The real observable `4^{-k} Q(u) x₁`; `x₁` is coordinate `0`. -/
def baseFr (k : ℕ) (y : Fin (k + 1) → ℝ) : ℝ := (4 ^ k)⁻¹ * Qr (fun i => y i.succ) * y 0

/-- The real indicator of the domain `u ∈ (0,1)^k`, `0 < x₁ < 4^k/Q(u)`. -/
def baseGr (k : ℕ) (y : Fin (k + 1) → ℝ) : ℝ :=
  (∏ i : Fin k, uI (y i.succ)) * gate k (Qr (fun i => y i.succ)) (y 0)

/-- The inner integral in `x₁`. -/
theorem integral_gate (k m : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∫ a : ℝ, ((4 ^ k)⁻¹ * Q * a) ^ m * gate k Q a = (4 ^ k / Q) / ((m : ℝ) + 1) := by
  have hQ0 : 0 < Q := by linarith
  have hb : (0 : ℝ) ≤ 4 ^ k / Q := by positivity
  have h : (fun a : ℝ => ((4 ^ k)⁻¹ * Q * a) ^ m * gate k Q a)
      = (Ioo (0 : ℝ) (4 ^ k / Q)).indicator (fun a : ℝ => ((4 ^ k)⁻¹ * Q) ^ m * a ^ m) := by
    funext a
    have hiff : (0 < a ∧ a * Q < 4 ^ k) ↔ a ∈ Ioo (0 : ℝ) (4 ^ k / Q) := by
      rw [Set.mem_Ioo, lt_div_iff₀ hQ0]
    by_cases ha : a ∈ Ioo (0 : ℝ) (4 ^ k / Q)
    · rw [Set.indicator_of_mem ha, gate, ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 ha)), mul_one, mul_pow]
    · rw [Set.indicator_of_notMem ha, gate, ite_eq_right_of_eq_false _ _ (eq_false fun h => ha (hiff.1 h)), mul_zero]
  rw [h, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul, integral_pow]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [zero_pow (Nat.succ_ne_zero m), sub_zero, pow_succ, mul_pow, div_pow]
  have h4m : ((4 : ℝ) ^ k) ^ m ≠ 0 := by positivity
  have hQm : Q ^ m ≠ 0 := by positivity
  field_simp
  rw [one_div, ← mul_pow, inv_mul_cancel₀ h4, one_pow]

theorem uI_eq (a : ℝ) : uI a = (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) a := by
  simp [uI, Set.indicator, Set.mem_Ioo]

/-- `∫₀¹ 4/(1+t²) dt = π`. -/
theorem integral_uI_lor : ∫ t : ℝ, uI t * (4 / (1 + t ^ 2)) = Real.pi := by
  have h : (fun t : ℝ => uI t * (4 / (1 + t ^ 2)))
      = (Ioo (0 : ℝ) 1).indicator (fun t : ℝ => 4 * (1 + t ^ 2)⁻¹) := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [uI_eq, ht, div_eq_mul_inv]
  rw [h, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero]
  ring

theorem baseGr_nonneg (k : ℕ) (y : Fin (k + 1) → ℝ) : 0 ≤ baseGr k y := by
  unfold baseGr gate uI
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_ <;> split_ifs <;> norm_num

/-- On the support, all coordinates lie in `[0, 4^k]` and the observable lies in `[0,1]`. -/
theorem baseGr_support (k : ℕ) (y : Fin (k + 1) → ℝ) (hy : baseGr k y ≠ 0) :
    baseGr k y = 1 ∧ y ∈ Icc (0 : Fin (k + 1) → ℝ) (fun _ => 4 ^ k) ∧
      0 ≤ baseFr k y ∧ baseFr k y ≤ 1 := by
  have hQ := one_le_Qr (fun i => y i.succ)
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  unfold baseGr at hy ⊢
  have h1 : ∀ i : Fin k, 0 < y i.succ ∧ y i.succ < 1 := by
    intro i
    by_contra hc
    exact hy (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [uI, hc]), zero_mul])
  have h2 : 0 < y 0 ∧ y 0 * Qr (fun i => y i.succ) < 4 ^ k := by
    by_contra hc
    exact hy (by simp [gate, hc])
  refine ⟨?_, ⟨fun j => ?_, fun j => ?_⟩, ?_, ?_⟩
  · rw [Finset.prod_eq_one fun i _ => by simp [uI, h1 i], gate, ite_eq_left_of_eq_true _ _ (eq_true h2), mul_one]
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact h2.1.le
    · exact (h1 i).1.le
  · refine Fin.cases ?_ (fun i => ?_) j
    · show y 0 ≤ 4 ^ k
      nlinarith [h2.1, h2.2]
    · show y i.succ ≤ 4 ^ k
      linarith [(h1 i).2]
  · unfold baseFr
    have := h2.1
    positivity
  · unfold baseFr
    have h4' : (0 : ℝ) < 4 ^ k := by positivity
    rw [mul_assoc, inv_mul_le_iff₀ h4', mul_one, mul_comm]
    exact h2.2.le

theorem sa_baseFr (k : ℕ) : Geo.SA ∅ (baseFr k) := by
  unfold baseFr Qr
  sadef

theorem sa_baseGr (k : ℕ) : Geo.SA ∅ (baseGr k) := by
  unfold baseGr gate uI Qr
  sadef

end Base

section BaseMoments

theorem base_eq (k m : ℕ) :
    (fun y => baseFr k y ^ m * baseGr k y) = (fun z : ℝ × (Fin k → ℝ) =>
      ((4 ^ k)⁻¹ * Qr z.2 * z.1) ^ m * ((∏ i, uI (z.2 i)) * gate k (Qr z.2) z.1)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) := by
  funext y
  simp only [baseFr, baseGr, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply]
  rfl

theorem integrable_base (k m : ℕ) : Integrable (fun y => baseFr k y ^ m * baseGr k y) := by
  have hbox : Integrable ((Icc (0 : Fin (k + 1) → ℝ) (fun _ => 4 ^ k)).indicator
      (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  refine hbox.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (((ThmZ.sa_measurable (sa_baseFr k)).pow_const m).mul
      (ThmZ.sa_measurable (sa_baseGr k))).aestronglyMeasurable
  · by_cases hy : baseGr k y = 0
    · rw [hy, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · obtain ⟨h1, hb, h0, hle⟩ := baseGr_support k y hy
      rw [h1, mul_one, Set.indicator_of_mem hb, norm_pow, Real.norm_of_nonneg h0]
      exact pow_le_one₀ h0 hle

/-- **The base moments**: `∫_Ω (4^{-k} Q(u) x₁)^m dx₁ du = π^k/(m+1)`. -/
theorem integral_base (k m : ℕ) :
    ∫ y, baseFr k y ^ m * baseGr k y = Real.pi ^ k / ((m : ℝ) + 1) := by
  have hint := integrable_base k m
  rw [base_eq] at hint ⊢
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hint' := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hint
  simp only [Function.comp_def]
  rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
    (fun z : ℝ × (Fin k → ℝ) =>
      ((4 ^ k)⁻¹ * Qr z.2 * z.1) ^ m * ((∏ i, uI (z.2 i)) * gate k (Qr z.2) z.1))]
  rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_symm _ hint']
  have inner : ∀ u : Fin k → ℝ,
      ∫ a : ℝ, ((4 ^ k)⁻¹ * Qr u * a) ^ m * ((∏ i, uI (u i)) * gate k (Qr u) a)
        = (∏ i, (uI (u i) * (4 / (1 + u i ^ 2)))) / ((m : ℝ) + 1) := by
    intro u
    have h1 : (fun a : ℝ => ((4 ^ k)⁻¹ * Qr u * a) ^ m * ((∏ i, uI (u i)) * gate k (Qr u) a))
        = fun a : ℝ => (∏ i, uI (u i)) * (((4 ^ k)⁻¹ * Qr u * a) ^ m * gate k (Qr u) a) := by
      funext a; ring
    have h2 : (4 : ℝ) ^ k / Qr u = ∏ i : Fin k, 4 / (1 + u i ^ 2) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [h1, integral_const_mul, integral_gate k m (one_le_Qr u), Finset.prod_mul_distrib, h2]
    ring
  simp only [inner]
  rw [integral_div, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : Fin k => ℝ)
    (fun (_ : Fin k) (t : ℝ) => uI t * (4 / (1 + t ^ 2)))]
  simp [integral_uI_lor]

/-- The complex observable. -/
def baseF (k : ℕ) (y : Fin (k + 1) → ℝ) : ℂ := ((baseFr k y : ℝ) : ℂ)

/-- The complex density (an indicator). -/
def baseG (k : ℕ) (y : Fin (k + 1) → ℝ) : ℂ := ((baseGr k y : ℝ) : ℂ)

theorem oneTerm_base (k : ℕ) :
    OneTerm (k + 1) (baseF k) (baseG k) (fun m => (Real.pi : ℂ) ^ k / ((m : ℂ) + 1)) where
  sa_f := by
    have := sa_baseFr k
    unfold baseF
    sadef
  sa_g := by
    have := sa_baseGr k
    unfold baseG
    sadef
  integrable := fun m => by
    have h := (integrable_base k m).ofReal (𝕜 := ℂ)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [baseF, baseG]
  moment := fun m => by
    have h : (fun y => baseF k y ^ m * baseG k y)
        = fun y => ((baseFr k y ^ m * baseGr k y : ℝ) : ℂ) := by
      funext y; simp [baseF, baseG]
    rw [h]
    refine (integral_ofReal (𝕜 := ℂ) (f := fun y => baseFr k y ^ m * baseGr k y)).trans ?_
    rw [integral_base]
    push_cast
    rfl

end BaseMoments

/-! ## Polynomial observable and unit density -/

/-- The observable is a polynomial with rational coefficients and the density is the indicator of
a bounded set. -/
def IsPolyUnit {N : ℕ} (f g : (Fin N → ℝ) → ℂ) : Prop :=
  ∃ (p : MvPolynomial (Fin N) ℚ) (A : Set (Fin N → ℝ)), Geo.SA ∅ (fun x => x ∈ A) ∧
    Bornology.IsBounded A ∧ f = evR (MvPolynomial.map (algebraMap ℚ ℂ) p) ∧ g = A.indicator (fun _ => (1 : ℂ))

theorem isPolyUnit_base (k : ℕ) : IsPolyUnit (baseF k) (baseG k) := by
  refine ⟨MvPolynomial.C (1 / 4 ^ k) * (∏ i : Fin k, (1 + MvPolynomial.X i.succ ^ 2))
    * MvPolynomial.X 0, {y | 0 < baseGr k y}, ?_, ?_, ?_, ?_⟩
  · have := sa_baseGr k
    simp only [Set.mem_ofPred_eq]
    sadef
  · exact (Metric.isBounded_Icc (0 : Fin (k + 1) → ℝ) (fun _ => 4 ^ k)).subset
      fun y hy => (baseGr_support k y (ne_of_gt hy)).2.1
  · funext y
    simp [baseF, baseFr, Qr, evR]
  · funext y
    by_cases hy : baseGr k y = 0
    · simp [baseG, hy]
    · simp [baseG, (baseGr_support k y hy).1]

theorem IsPolyUnit.append {N : ℕ} {f g : (Fin N → ℝ) → ℂ} (h : IsPolyUnit f g) :
    IsPolyUnit (appF f) (appG g) := by
  obtain ⟨p, A, hsa, hA, rfl, rfl⟩ := h
  refine ⟨MvPolynomial.X 0 * MvPolynomial.rename Fin.succ p,
    {y | (0 < y 0 ∧ y 0 < 1) ∧ (fun i => y i.succ) ∈ A}, ?_, ?_, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    sadef
  · obtain ⟨R, hR⟩ := hA.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin (N + 1) → ℝ)) (r := max R 1)).subset ?_
    rintro y ⟨⟨h0, h1⟩, hy⟩
    have hRn : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right _ _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRn]
    refine Fin.cases ?_ fun i => ?_
    · rw [Real.norm_of_nonneg h0.le]
      exact h1.le.trans (le_max_right _ _)
    · exact ((norm_le_pi_norm (fun i => y i.succ) i).trans (hR _ hy)).trans (le_max_left _ _)
  · funext y
    simp [appF, evR, MvPolynomial.eval_map, MvPolynomial.eval₂_rename, Function.comp_def]
  · funext y
    by_cases h01 : 0 < y 0 ∧ y 0 < 1 <;> by_cases hy : (fun i => y i.succ) ∈ A <;>
      simp [appG, unitInd, h01, hy]

theorem exists_append_polyUnit {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ} (h : OneTerm N f g M)
    (hp : IsPolyUnit f g) (d : ℕ) :
    ∃ f' g' : (Fin (N + d) → ℝ) → ℂ,
      OneTerm (N + d) f' g' (fun m => M m / ((m : ℂ) + 1) ^ d) ∧ IsPolyUnit f' g' := by
  induction d with
  | zero => exact ⟨f, g, h.congr fun m => by simp, hp⟩
  | succ d ih =>
    obtain ⟨f', g', h', hp'⟩ := ih
    exact ⟨appF f', appG g', h'.append.congr fun m => by rw [pow_succ, div_div], hp'.append⟩

/-- One-term polynomial data with unit density is `IsPolyData`. -/
theorem OneTerm.isPolyData {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ} (h : OneTerm N f g M)
    (hp : IsPolyUnit f g) : h.pair.IsPolyData := by
  obtain ⟨p, A, hsa, hA, hf, hg⟩ := hp
  have key : ∃ (A : Set (Fin N → ℝ)) (f' h' : MvPolynomial (Fin N) ℂ),
      SemialgSet A ∧ Bornology.IsBounded A ∧
      (∀ d, f'.coeff d ∈ Problem26.KZ.Qbar) ∧ (∀ d, h'.coeff d ∈ Problem26.KZ.Qbar) ∧
      f = evR f' ∧ g = A.indicator (evR h') := by
    refine ⟨A, MvPolynomial.map (algebraMap ℚ ℂ) p, 1, semialgSet_iff.2 hsa, hA, fun d => ?_,
      fun d => ?_, hf, ?_⟩
    · show AddMonoidAlgebra.coeff (MvPolynomial.map (algebraMap ℚ ℂ) p) d ∈ KZ.Qbar
      rw [MvPolynomial.coeff_map]
      exact algebraMap_mem KZ.Qbar _
    · show AddMonoidAlgebra.coeff (MvPolynomial.C 1 : MvPolynomial (Fin N) ℂ) d ∈ KZ.Qbar
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [hg]
      congr 1
      funext x
      simp [evR]
  exact fun _ => key

/-- **The sharp test family: upper bound.**  For all `k, d ≥ 0` there is a one-term semialgebraic
pair over `ℝ_alg` in exactly `k + 1 + d` variables — a bounded semialgebraic domain with unit
density and a polynomial observable with rational coefficients — whose moments are
`π^k/(m+1)^{d+1}`. -/
theorem exists_polyPair_pi_pow_div (k d : ℕ) :
    ∃ P : SemialgPair, (∀ i, P.N i = k + 1 + d) ∧ P.IsPolyData ∧
      (∀ i, ∃ A : Set (Fin (P.N i) → ℝ), P.g i = A.indicator (fun _ => (1 : ℂ))) ∧
      ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ (d + 1) := by
  obtain ⟨f', g', h', hp'⟩ := exists_append_polyUnit (oneTerm_base k) (isPolyUnit_base k) d
  refine ⟨h'.pair, fun _ => rfl, h'.isPolyData hp', fun _ => ?_, fun m => ?_⟩
  · obtain ⟨p, A, -, -, -, hg⟩ := hp'
    exact ⟨A, hg⟩
  · rw [h'.pair_moment, pow_succ, div_div, mul_comm]

/-- The same, indexed as in the note: `π^k/(m+1)^d` in exactly `k + d` variables, `d ≥ 1`. -/
theorem exists_polyPair_pi_pow_div' (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : SemialgPair, (∀ i, P.N i = k + d) ∧ P.IsPolyData ∧
      ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨P, hN, hP, -, hm⟩ := exists_polyPair_pi_pow_div k e
  exact ⟨P, fun i => by rw [hN i]; omega, hP, hm⟩

end SemialgMoments.FiltVar
