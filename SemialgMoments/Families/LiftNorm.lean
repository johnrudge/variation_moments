module

public import SemialgMoments.Families.LiftFun
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lemma lift: the normalisation `A₁` of `A₀` inside the analytic functions

For a `k`-subalgebra `A₀ ⊆ anC Ω` (`Ω` open, connected, nonempty), `normClo A₀` is the algebra of
analytic functions on `Ω` integral over `A₀` and lying in the fraction field of `A₀`.
**`normClo_isIntegrallyClosed`**: it is integrally closed (via `glue_quot`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Polynomial

namespace SemialgMoments.Families.LiftFun

variable {k : Type*} [Field k] [Algebra k ℂ] {p : ℕ} {Ω : Set (Fin p → ℝ)}

/-- Standing hypotheses on `Ω`. -/
structure GoodDom (Ω : Set (Fin p → ℝ)) : Prop where
  isOpen : IsOpen Ω
  conn : IsPreconnected Ω
  ne : Ω.Nonempty

theorem GoodDom.mul_ne_zero (hΩ : GoodDom Ω) {u v : Ω → ℂ} (hu : u ∈ anC Ω) (hv : v ∈ anC Ω)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) : u * v ≠ 0 := by
  haveI := anC_isDomain hΩ.isOpen hΩ.conn hΩ.ne
  have := _root_.mul_ne_zero (M₀ := anC Ω) (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)
    (fun h => hu0 (congrArg Subtype.val h)) (fun h => hv0 (congrArg Subtype.val h))
  exact fun h => this (Subtype.ext h)

theorem GoodDom.one_ne_zero (hΩ : GoodDom Ω) : (1 : Ω → ℂ) ≠ 0 := by
  obtain ⟨x, hx⟩ := hΩ.ne
  intro h
  have := congrFun h ⟨x, hx⟩
  simp at this

theorem GoodDom.eq_zero_of_mul (hΩ : GoodDom Ω) {u v : Ω → ℂ} (hu : u ∈ anC Ω) (hv : v ∈ anC Ω)
    (hu0 : u ≠ 0) (h : u * v = 0) : v = 0 := by
  by_contra hv0; exact hΩ.mul_ne_zero hu hv hu0 hv0 h

variable (A₀ : Subalgebra k (Ω → ℂ))

/-- The normalisation of `A₀` inside the analytic functions. -/
def normClo (hΩ : GoodDom Ω) (hA : ∀ h ∈ A₀, h ∈ anC Ω) : Subalgebra k (Ω → ℂ) where
  carrier := {h | h ∈ anC Ω ∧ h ∈ integralClosure A₀ (Ω → ℂ) ∧ ∃ g ∈ A₀, g ≠ 0 ∧ g * h ∈ A₀}
  mul_mem' := by
    rintro a b ⟨ha, hia, g₁, hg₁, hg₁0, hg₁a⟩ ⟨hb, hib, g₂, hg₂, hg₂0, hg₂b⟩
    refine ⟨mul_mem ha hb, mul_mem hia hib, g₁ * g₂, mul_mem hg₁ hg₂,
      hΩ.mul_ne_zero (hA _ hg₁) (hA _ hg₂) hg₁0 hg₂0, ?_⟩
    rw [show g₁ * g₂ * (a * b) = (g₁ * a) * (g₂ * b) by ring]
    exact mul_mem hg₁a hg₂b
  add_mem' := by
    rintro a b ⟨ha, hia, g₁, hg₁, hg₁0, hg₁a⟩ ⟨hb, hib, g₂, hg₂, hg₂0, hg₂b⟩
    refine ⟨add_mem ha hb, add_mem hia hib, g₁ * g₂, mul_mem hg₁ hg₂,
      hΩ.mul_ne_zero (hA _ hg₁) (hA _ hg₂) hg₁0 hg₂0, ?_⟩
    rw [show g₁ * g₂ * (a + b) = g₂ * (g₁ * a) + g₁ * (g₂ * b) by ring]
    exact add_mem (mul_mem hg₂ hg₁a) (mul_mem hg₁ hg₂b)
  algebraMap_mem' r := by
    have hr : algebraMap k (Ω → ℂ) r ∈ A₀ := A₀.algebraMap_mem r
    refine ⟨hA _ hr, ?_, 1, one_mem _, hΩ.one_ne_zero, by rw [one_mul]; exact hr⟩
    exact (integralClosure A₀ (Ω → ℂ)).algebraMap_mem ⟨_, hr⟩

variable {A₀}

theorem normClo_anC {hΩ : GoodDom Ω} {hA : ∀ h ∈ A₀, h ∈ anC Ω} {h : Ω → ℂ}
    (hh : h ∈ normClo A₀ hΩ hA) : h ∈ anC Ω := hh.1

theorem le_normClo (hΩ : GoodDom Ω) (hA : ∀ h ∈ A₀, h ∈ anC Ω) : A₀ ≤ normClo A₀ hΩ hA :=
  fun h hh => ⟨hA h hh, (integralClosure A₀ (Ω → ℂ)).algebraMap_mem ⟨h, hh⟩, 1, one_mem _,
    hΩ.one_ne_zero, by rw [one_mul]; exact hh⟩

instance normClo_isDomain (hΩ : GoodDom Ω) (hA : ∀ h ∈ A₀, h ∈ anC Ω) :
    IsDomain (normClo A₀ hΩ hA) := by
  have : Nontrivial (normClo A₀ hΩ hA) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := hΩ.ne
    have := congrArg (fun a : normClo A₀ hΩ hA => (a : Ω → ℂ) ⟨x, hx⟩) h
    simp at this
  have : NoZeroDivisors (normClo A₀ hΩ hA) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_cases ha : (a : Ω → ℂ) = 0
    · left; exact Subtype.ext ha
    · right; apply Subtype.ext
      exact hΩ.eq_zero_of_mul a.2.1 b.2.1 ha (congrArg Subtype.val hab)
  exact NoZeroDivisors.to_isDomain _

/-- A function on `Ω` lies in `anC` with a chosen analytic extension. -/
theorem anC_ext {h : Ω → ℂ} (hh : h ∈ anC Ω) :
    ∃ F : (Fin p → ℝ) → ℂ, AnalyticOnNhd ℝ F Ω ∧ ∀ x : Ω, h x = F x := hh

/-- **`A₁` is integrally closed.** -/
theorem normClo_isIntegrallyClosed (hΩ : GoodDom Ω) (hA : ∀ h ∈ A₀, h ∈ anC Ω) :
    IsIntegrallyClosed (normClo A₀ hΩ hA) := by
  set B := normClo A₀ hΩ hA
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) x
  obtain ⟨P, hPm, hP⟩ := hx
  set d := P.natDegree
  -- clear denominators
  have hscale : aeval (a : B) (scaleRoots P (b : B)) = 0 := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    have : algebraMap B (FractionRing B) a =
        algebraMap B (FractionRing B) (b : B) * IsLocalization.mk' (FractionRing B) a b := by
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
    rw [this]
    exact scaleRoots_aeval_eq_zero (by rwa [aeval_def])
  have hsum : (a : B) ^ d + ∑ i : Fin d, P.coeff i * (a : B) ^ (i : ℕ) * (b : B) ^ (d - i) = 0 := by
    rw [aeval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ] at hscale
    simp only [coeff_scaleRoots, hPm.coeff_natDegree, one_mul, Nat.sub_self, pow_zero,
      smul_eq_mul] at hscale
    rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (a : B) ^ i * (b : B) ^ (d - i)) d,
      ← hscale, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  -- analytic extensions
  obtain ⟨Fa, hFa, ea⟩ := anC_ext (a : B).2.1
  obtain ⟨Fb, hFb, eb⟩ := anC_ext (b : B).2.1
  choose Fc hFc ec using fun i : Fin d => anC_ext (P.coeff i : B).2.1
  have hb0 : ((b : B) : Ω → ℂ) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.coe_ne_zero b (Subtype.ext h0)
  have hg0 : ∃ x ∈ Ω, Fb x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb0 (funext fun x => by rw [eb x, hcon x x.2]; rfl)
  have hrel : ∀ x ∈ Ω, Fa x ^ d + ∑ i, Fc i x * Fa x ^ (i : ℕ) * Fb x ^ (d - i) = 0 := by
    intro x hx
    have := congrArg (fun c : B => (c : Ω → ℂ) ⟨x, hx⟩) hsum
    simpa [ea, eb, ec, Finset.sum_apply] using this
  obtain ⟨H, hH, hHe⟩ := glue_quot hΩ.isOpen hΩ.conn hFa hFb hg0 hFc hrel
  set h : Ω → ℂ := fun x => H x
  have hhan : h ∈ anC Ω := ⟨H, hH, fun _ => rfl⟩
  have hab : ((a : B) : Ω → ℂ) = h * ((b : B) : Ω → ℂ) := by
    funext x; simp [h, ea, eb, hHe x x.2]
  -- `P(h) = 0`
  have hPh : eval₂ (algebraMap B (Ω → ℂ)) h P = 0 := by
    have hmem : eval₂ (algebraMap B (Ω → ℂ)) h P ∈ anC Ω := by
      rw [eval₂_eq_sum_range]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.mul_mem _ (P.coeff i : B).2.1 (Subalgebra.pow_mem _ hhan _)
    refine hΩ.eq_zero_of_mul (Subalgebra.pow_mem _ (b : B).2.1 d) hmem (pow_ne_zero _ hb0) ?_
    have hfa : algebraMap B (Ω → ℂ) (b : B) * h = algebraMap B (Ω → ℂ) a := by
      show ((b : B) : Ω → ℂ) * h = (a : Ω → ℂ); rw [hab, mul_comm]
    have key := scaleRoots_eval₂_mul (p := P) (algebraMap B (Ω → ℂ)) h (b : B)
    rw [hfa, ← aeval_def, aeval_algebraMap_apply, hscale, map_zero] at key
    exact key.symm
  -- `h` is integral over `A₀`
  have hint : h ∈ integralClosure A₀ (Ω → ℂ) := by
    letI := (integralClosure A₀ (Ω → ℂ)).algebra
    let φ : B →+* integralClosure A₀ (Ω → ℂ) :=
      { toFun := fun c => ⟨c, c.2.2.1⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hI : IsIntegral (integralClosure A₀ (Ω → ℂ)) h := by
      refine ⟨P.map φ, hPm.map φ, ?_⟩
      rw [eval₂_map]
      exact hPh
    have := integralClosure_idem (R := A₀) (A := Ω → ℂ)
    have hbot : h ∈ integralClosure (integralClosure A₀ (Ω → ℂ)) (Ω → ℂ) := hI
    rw [this, Algebra.mem_bot] at hbot
    obtain ⟨c, hc⟩ := hbot
    rw [← hc]; exact c.2
  -- fraction condition
  obtain ⟨ga, hga, hga0, hgaa⟩ := (a : B).2.2.2
  obtain ⟨gb, hgb, hgb0, hgbb⟩ := (b : B).2.2.2
  have hmem : h ∈ B := by
    refine ⟨hhan, hint, ga * (gb * (b : B)), mul_mem hga hgbb,
      hΩ.mul_ne_zero (hA _ hga) (hA _ hgbb) hga0
        (hΩ.mul_ne_zero (hA _ hgb) (b : B).2.1 hgb0 hb0), ?_⟩
    rw [show ga * (gb * ((b : B) : Ω → ℂ)) * h = gb * (ga * (h * (b : B))) by ring, ← hab]
    exact mul_mem hgb hgaa
  refine ⟨⟨h, hmem⟩, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul]
  rw [hab]

end SemialgMoments.Families.LiftFun
