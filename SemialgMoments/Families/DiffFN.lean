module

public import SemialgMoments.Families.DiffWr
public import SemialgMoments.ThmE.Analytic.ModelD
public import SemialgMoments.ThmE.Analytic.Operator
public import SemialgMoments.ThmE.Analytic.Invariants

/-!
# The Nilsson field as a differential field

* `derivO_mul`: the Leibniz rule for `d/dt` on continuable germs.
* `dF`: the derivation of the fraction field `FN` of the Nilsson ring, `dF_div`.
* `dfN`: `FN` is a differential field whose constants are `ℂ` (`dF_eq_zero_iff`).
* `smul_dF`: the monodromy commutes with `dF`.
* `operators_one`: **Lemma operators (1)**. A finite dimensional invariant subspace `U` with basis
  `u` is annihilated by a unique monic operator of order `dim U`; its coefficients lie in
  `K = ℂ(t)`, and its solutions in `FN` are exactly `U`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

section General

variable {S : Set ℂ} {t₀ : ℂ}

theorem derivO_mul (φ ψ : O S t₀) : derivO (φ * ψ) = derivO φ * ψ + φ * derivO ψ := by
  apply O_ext
  have ha := ((rep_cont φ).1.eventually_analyticAt).and (rep_cont ψ).1.eventually_analyticAt
  have h1 := (rep_derivO (φ * ψ)).trans (rep_mul φ ψ).deriv
  filter_upwards [h1, rep_add (derivO φ * ψ) (φ * derivO ψ), rep_mul (derivO φ) ψ,
    rep_mul φ (derivO ψ), rep_derivO φ, rep_derivO ψ, ha.eventually_nhds] with
    z hz h2 h3 h4 h5 h6 h7
  rw [hz, h2, Pi.add_apply, h3, h4, Pi.mul_apply, Pi.mul_apply, h5, h6]
  obtain ⟨hφ, hψ⟩ := h7.self_of_nhds
  exact deriv_mul hφ.differentiableAt hψ.differentiableAt

variable (hS : S.Finite)

theorem derivN_add (x y : NR t₀ hS) : derivN hS (x + y) = derivN hS x + derivN hS y :=
  Subtype.ext (derivO_add _ _)

theorem derivN_mul (x y : NR t₀ hS) :
    derivN hS (x * y) = derivN hS x * y + x * derivN hS y :=
  Subtype.ext (derivO_mul _ _)

theorem derivN_zero : derivN hS (0 : NR t₀ hS) = 0 := by
  have h := derivN_add hS (0 : NR t₀ hS) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem derivN_neg (x : NR t₀ hS) : derivN hS (-x) = -derivN hS x := by
  have h := derivN_add hS x (-x)
  rw [add_neg_cancel, derivN_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem derivN_sub (x y : NR t₀ hS) : derivN hS (x - y) = derivN hS x - derivN hS y := by
  rw [sub_eq_add_neg, derivN_add, derivN_neg, ← sub_eq_add_neg]

end General

section Field

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

/-- The derivation of the Nilsson field: `(a/b)' = (a'b - ab')/b²`. -/
def dF (x : FNτ) : FNτ :=
  (ιN (derivN hS (IsLocalization.sec (nonZeroDivisors NRτ) x).1) *
      ιN ((IsLocalization.sec (nonZeroDivisors NRτ) x).2 : NRτ) -
    ιN (IsLocalization.sec (nonZeroDivisors NRτ) x).1 *
      ιN (derivN hS ((IsLocalization.sec (nonZeroDivisors NRτ) x).2 : NRτ))) /
    ιN ((IsLocalization.sec (nonZeroDivisors NRτ) x).2 : NRτ) ^ 2

theorem ιN_ne_zero {b : NRτ} (hb : b ≠ 0) : ιN b ≠ 0 := by
  rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb

/-- **The quotient rule**, for any representation. -/
theorem dF_div (a b : NRτ) (hb : b ≠ 0) :
    dF hS (ιN a / ιN b) =
      (ιN (derivN hS a) * ιN b - ιN a * ιN (derivN hS b)) / ιN b ^ 2 := by
  set x := ιN a / ιN b with hx
  set a₀ := (IsLocalization.sec (nonZeroDivisors NRτ) x).1
  set b₀ : NRτ := ((IsLocalization.sec (nonZeroDivisors NRτ) x).2 : NRτ)
  have hspec : x * ιN b₀ = ιN a₀ := IsLocalization.sec_spec (nonZeroDivisors NRτ) x
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors NRτ) x).2.2
  have hbF := ιN_ne_zero hS hb
  have hb₀F := ιN_ne_zero hS hb₀
  -- `a₀ b = a b₀`
  have E1 : a₀ * b = a * b₀ := by
    apply IsFractionRing.injective NRτ FNτ
    rw [map_mul, map_mul, ← hspec, hx]; field_simp
  have E2 : derivN hS a₀ * b + a₀ * derivN hS b = derivN hS a * b₀ + a * derivN hS b₀ := by
    rw [← derivN_mul, ← derivN_mul, E1]
  have E1' := congrArg ιN E1
  have E2' := congrArg ιN E2
  simp only [map_mul, map_add] at E1' E2'
  show (ιN (derivN hS a₀) * ιN b₀ - ιN a₀ * ιN (derivN hS b₀)) / ιN b₀ ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hb₀F) (pow_ne_zero 2 hbF)]
  linear_combination (ιN b * ιN b₀) * E2' - (ιN (derivN hS b₀) * ιN b + ιN (derivN hS b) * ιN b₀) * E1'

theorem exists_div (x : FNτ) : ∃ a b : NRτ, b ≠ 0 ∧ x = ιN a / ιN b := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors NRτ) x
  exact ⟨a, b, nonZeroDivisors.ne_zero b.2, IsFractionRing.mk'_eq_div _⟩

theorem dF_ι (a : NRτ) : dF hS (ιN a) = ιN (derivN hS a) := by
  have h := dF_div hS a 1 one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  have : derivN hS (1 : NRτ) = 0 := by
    have h1 := derivN_mul hS (1 : NRτ) 1
    rw [one_mul, mul_one, one_mul] at h1
    exact left_eq_add.1 h1
  rw [this, map_zero]; ring

theorem dF_add (x y : FNτ) : dF hS (x + y) = dF hS x + dF hS y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div hS x
  obtain ⟨c, d, hd, rfl⟩ := exists_div hS y
  have hbF := ιN_ne_zero hS hb
  have hdF := ιN_ne_zero hS hd
  have e : ιN a / ιN b + ιN c / ιN d = ιN (a * d + c * b) / ιN (b * d) := by
    rw [map_add, map_mul, map_mul, map_mul]; field_simp
  rw [e, dF_div hS _ _ (mul_ne_zero hb hd), dF_div hS _ _ hb, dF_div hS _ _ hd]
  simp only [derivN_add, derivN_mul, map_add, map_mul]
  field_simp
  ring

theorem dF_mul (x y : FNτ) : dF hS (x * y) = dF hS x * y + x * dF hS y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div hS x
  obtain ⟨c, d, hd, rfl⟩ := exists_div hS y
  have hbF := ιN_ne_zero hS hb
  have hdF := ιN_ne_zero hS hd
  have e : ιN a / ιN b * (ιN c / ιN d) = ιN (a * c) / ιN (b * d) := by
    rw [map_mul, map_mul]; field_simp
  rw [e, dF_div hS _ _ (mul_ne_zero hb hd), dF_div hS _ _ hb, dF_div hS _ _ hd]
  simp only [derivN_mul, map_add, map_mul]
  field_simp
  ring

end Field

section Const

variable {S : Set ℂ} {t₀ : ℂ}

theorem rep_polyO_C (c : ℂ) : rep (polyO (S := S) (t₀ := t₀) (Polynomial.C c)) =ᶠ[𝓝 t₀] fun _ => c := by
  filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) (Polynomial.C c).differentiable)] with z hz
  rw [show polyO (S := S) (t₀ := t₀) (Polynomial.C c) = mk _ from rfl, hz]; simp

/-- **Constants**: if `φ'ψ = φψ'` with `ψ ≠ 0`, then `φ` is a constant multiple of `ψ`. -/
theorem const_of_wronsk {φ ψ : O S t₀} (hψ : ψ ≠ 0) (h : derivO φ * ψ = φ * derivO ψ) :
    ∃ c : ℂ, φ = polyO (Polynomial.C c) * ψ := by
  set f := rep φ with hf
  set g := rep ψ with hg
  have hfa : AnalyticAt ℂ f t₀ := (rep_cont φ).1
  have hga : AnalyticAt ℂ g t₀ := (rep_cont ψ).1
  have hrel : ∀ᶠ z in 𝓝 t₀, deriv f z * g z = f z * deriv g z := by
    filter_upwards [rep_mul (derivO φ) ψ, rep_mul φ (derivO ψ), rep_derivO φ, rep_derivO ψ] with
      z h1 h2 h3 h4
    have e : rep (derivO φ * ψ) z = rep (φ * derivO ψ) z := by rw [h]
    rw [h1, h2] at e
    simp only [Pi.mul_apply, h3, h4] at e
    exact e
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hfa.eventually_analyticAt.and (hga.eventually_analyticAt.and hrel))
  have hpunct : ∀ᶠ z in 𝓝[≠] t₀, g z ≠ 0 := by
    rcases hga.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exact absurd h0 (rep_ne_zero hψ)
    · exact h0
  obtain ⟨z₁, hz₁g, hz₁b⟩ := (hpunct.and (mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds t₀ hr))).exists
  obtain ⟨r₁, hr₁, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (((hball z₁ hz₁b).2.1.continuousAt.eventually_ne hz₁g).and
      (Metric.isOpen_ball.mem_nhds hz₁b))
  -- the quotient is constant on `ball z₁ r₁`
  have hdiff : DifferentiableOn ℂ (fun z => f z / g z) (Metric.ball z₁ r₁) := fun z hz =>
    (((hball z (hB z hz).2).1.differentiableAt).div
      ((hball z (hB z hz).2).2.1.differentiableAt) (hB z hz).1).differentiableWithinAt
  have hder : Set.EqOn (deriv fun z => f z / g z) 0 (Metric.ball z₁ r₁) := by
    intro z hz
    obtain ⟨hgz, hzb⟩ := hB z hz
    obtain ⟨h1, h2, h3⟩ := hball z hzb
    rw [deriv_fun_div h1.differentiableAt h2.differentiableAt hgz, h3]
    simp
  have hconst : ∀ z ∈ Metric.ball z₁ r₁, f z / g z = f z₁ / g z₁ := fun z hz =>
    IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball z₁ r₁).isPreconnected hdiff
      hder hz (Metric.mem_ball_self hr₁)
  set c := f z₁ / g z₁ with hc
  have hloc : ∀ z ∈ Metric.ball z₁ r₁, f z - c * g z = 0 := by
    intro z hz
    have e := hconst z hz
    have hgz := (hB z hz).1
    field_simp at e
    rw [e]; ring
  -- the identity theorem on `ball t₀ r`
  have han : AnalyticOnNhd ℂ (fun z => f z - c * g z) (Metric.ball t₀ r) := fun z hz =>
    (hball z hz).1.sub (analyticAt_const.mul (hball z hz).2.1)
  have hev : (fun z => f z - c * g z) =ᶠ[𝓝 z₁] 0 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds z₁ hr₁) fun z hz => hloc z hz
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball t₀ r).isPreconnected hz₁b hev
  refine ⟨c, O_ext ?_⟩
  filter_upwards [rep_mul (polyO (Polynomial.C c)) ψ, rep_polyO_C (S := S) (t₀ := t₀) c,
    Metric.ball_mem_nhds t₀ hr] with z h1 h2 hz
  rw [h1, Pi.mul_apply, h2]
  have := hzero hz
  simp only [Pi.zero_apply] at this
  linear_combination this

end Const

section Diff

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

/-- `ℂ ⊆ FN`. -/
instance algFN : Algebra ℂ FNτ := ((polyFHom hS).comp Polynomial.C).toAlgebra

theorem algebraMap_FN (c : ℂ) : algebraMap ℂ FNτ c = ιN (polyN hS (Polynomial.C c)) := rfl

theorem derivN_one : derivN hS (1 : NRτ) = 0 := by
  have h1 := derivN_mul hS (1 : NRτ) 1
  rw [one_mul, mul_one, one_mul] at h1
  exact left_eq_add.1 h1

theorem derivN_C (c : ℂ) : derivN hS (polyN hS (Polynomial.C c) : NRτ) = 0 := by
  have h := derivO_const_mul (S := S) (t₀ := (τ : ℂ)) c ((1 : NRτ) : O S (τ : ℂ))
  have h1 : derivO ((1 : NRτ) : O S (τ : ℂ)) = 0 := congrArg Subtype.val (derivN_one hS)
  rw [h1, mul_zero] at h
  simp only [OneMemClass.coe_one, mul_one] at h
  exact Subtype.ext h

theorem dF_eq_zero_iff (x : FNτ) : dF hS x = 0 ↔ x ∈ Set.range (algebraMap ℂ FNτ) := by
  constructor
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := exists_div hS x
    rw [dF_div hS a b hb, div_eq_zero_iff] at hx
    have hbF := ιN_ne_zero hS hb
    rcases hx with hx | hx
    · rw [sub_eq_zero, ← map_mul, ← map_mul] at hx
      have h1 := IsFractionRing.injective NRτ FNτ hx
      have h2 : derivO (a : O S (τ : ℂ)) * (b : O S (τ : ℂ)) =
          (a : O S (τ : ℂ)) * derivO (b : O S (τ : ℂ)) := congrArg Subtype.val h1
      have hbO : (b : O S (τ : ℂ)) ≠ 0 := fun h => hb (Subtype.ext h)
      obtain ⟨c, hc⟩ := const_of_wronsk hbO h2
      refine ⟨c, ?_⟩
      have hac : a = polyN hS (Polynomial.C c) * b := Subtype.ext hc
      rw [algebraMap_FN, hac, map_mul]; field_simp
    · exact absurd hx (pow_ne_zero 2 hbF)
  · rintro ⟨c, rfl⟩
    rw [algebraMap_FN, dF_ι, derivN_C, map_zero]

/-- **`FN` is a differential field with constants `ℂ`.** -/
def dfN : DiffWr.DF ℂ FNτ where
  δ := ⟨⟨dF hS, by
      have h := dF_add hS (0 : FNτ) 0
      rw [add_zero] at h
      exact left_eq_add.1 h⟩, dF_add hS⟩
  leib := dF_mul hS
  const := dF_eq_zero_iff hS

theorem dfN_apply (x : FNτ) : (dfN hS).δ x = dF hS x := rfl

/-! ### The monodromy commutes with `dF` -/

theorem contFieldN_dF (γ : Loop S (τ : ℂ)) (x : FNτ) :
    contFieldN hS γ (dF hS x) = dF hS (contFieldN hS γ x) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div hS x
  have hb' : contEquivN hS γ b ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (contEquivN hS γ).injective]; exact hb
  rw [dF_div hS a b hb, map_div₀, map_div₀, contFieldN_algebraMap, contFieldN_algebraMap,
    dF_div hS _ _ hb', map_sub, map_mul, map_mul, map_pow, contFieldN_algebraMap,
    contFieldN_algebraMap, contFieldN_algebraMap, contFieldN_algebraMap, contEquivN_derivN,
    contEquivN_derivN]

theorem smul_dF (g : Γ S (τ : ℂ)) (x : FNτ) : g • dF hS x = dF hS (g • x) := by
  induction g using FreeGroup.induction_on generalizing x with
  | one => simp only [one_smul]
  | of γ => rw [smul_of, smul_of, contFieldN_dF]
  | inv_of γ ih =>
    have h := ih ((FreeGroup.of γ)⁻¹ • x)
    rw [smul_inv_smul] at h
    rw [← h, inv_smul_smul]
  | mul g h ihg ihh => rw [mul_smul, mul_smul, ihh, ihg]

theorem smul_algebraMap_FN (g : Γ S (τ : ℂ)) (c : ℂ) : g • algebraMap ℂ FNτ c = algebraMap ℂ FNτ c :=
  fixKN hS g _ (Subfield.subset_closure ⟨Polynomial.C c, rfl⟩)

/-! ### Lemma operators (1) -/

/-- **Lemma operators (1).** Let `U ⊆ FN` be a monodromy invariant subspace with basis
`u_1, …, u_d`. There is a unique monic operator `L_U = ∂^d + ∑ c_i ∂^i` annihilating `U`. Its
coefficients lie in `K = ℂ(t)`, and its solutions in `FN` are exactly `U`. -/
theorem operators_one (ht₀ : (τ : ℂ) ∉ S) {d : ℕ} (u : Fin d → FNτ) (hu : LinearIndependent ℂ u)
    (hinv : ∀ (g : Γ S (τ : ℂ)) (j : Fin d), g • u j ∈ Submodule.span ℂ (Set.range u)) :
    ∃ c : Fin d → FNτ, (∀ j, DiffWr.app (dfN hS) c (u j) = 0) ∧
      (∀ i, c i ∈ KN (t₀ := (τ : ℂ)) hS) ∧
      DiffWr.ker (dfN hS) c = Submodule.span ℂ (Set.range u) ∧
      ∀ c' : Fin d → FNτ, (∀ j, DiffWr.app (dfN hS) c' (u j) = 0) → c' = c := by
  obtain ⟨c, hc, huniq⟩ := DiffWr.exists_unique_monic (dfN hS) u hu
  refine ⟨c, hc, fun i => ?_, DiffWr.ker_monic (dfN hS) u hu c hc, huniq⟩
  apply fixedN hS ht₀
  intro g
  have h := DiffWr.monic_fixed (dfN hS) u hu c hc (MulSemiringAction.toRingEquiv _ FNτ g)
    (fun x => smul_dF hS g x) (fun a => smul_algebraMap_FN hS g a) (fun j => hinv g j)
  exact congrFun h i

end Diff

end SemialgMoments.ThmE.Analytic
