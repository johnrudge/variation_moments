module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Lemma lift: the ring of analytic functions on a connected open set

* `eq_zero_or_eq_zero_of_mul_eq_zero'`: several-variable version of Mathlib's product lemma: if
  `f g = 0` on a preconnected open `Ω` with `f, g` analytic, then `f = 0` or `g = 0` on `Ω`.
* `anRing Ω`: the `ℝ`-subalgebra of `Ω → ℂ` of restrictions of functions analytic near `Ω`;
  **`anRing.isDomain`**: it is a domain for `Ω` open, preconnected and nonempty.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.Families.LiftRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_zero_or_eq_zero_of_mul_eq_zero' {f g : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω)
    (hfg : ∀ x ∈ Ω, f x * g x = 0) : (∀ x ∈ Ω, f x = 0) ∨ (∀ x ∈ Ω, g x = 0) := by
  by_cases h : ∀ x ∈ Ω, f x = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨z, hz, hfz⟩ := h
  refine Or.inr fun x hx => ?_
  have hne : ∀ᶠ y in 𝓝 z, f y ≠ 0 := (hf z hz).continuousAt.eventually_ne hfz
  have hev : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [hne, hΩ.mem_nhds hz] with y hy hyΩ
    exact (mul_eq_zero.1 (hfg y hyΩ)).resolve_left hy
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hz hev hx

/-- The analytic functions on `Ω` (restrictions of functions analytic on a neighbourhood). -/
def anRing (Ω : Set E) : Subalgebra ℝ (Ω → ℂ) where
  carrier := {h | ∃ F : E → ℂ, AnalyticOnNhd ℝ F Ω ∧ ∀ x : Ω, h x = F x}
  mul_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F * G, fun x hx => (hF x hx).mul (hG x hx), fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F + G, fun x hx => (hF x hx).add (hG x hx), fun x => by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨fun _ => (r : ℂ), fun _ _ => analyticAt_const, fun x => rfl⟩

theorem anRing.isDomain {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) : IsDomain (anRing Ω) := by
  have : Nontrivial (anRing Ω) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    obtain ⟨x, hx⟩ := hne
    have := congrArg (fun a : anRing Ω => (a : Ω → ℂ) ⟨x, hx⟩) h
    simp at this
  have : NoZeroDivisors (anRing Ω) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨F, hF, ha⟩ := a.2
    obtain ⟨G, hG, hb⟩ := b.2
    have hFG : ∀ x ∈ Ω, F x * G x = 0 := fun x hx => by
      have := congrArg (fun c : anRing Ω => (c : Ω → ℂ) ⟨x, hx⟩) hab
      simpa [ha, hb] using this
    rcases eq_zero_or_eq_zero_of_mul_eq_zero' hΩ hΩc hF hG hFG with h | h
    · left; ext x; simp [ha, h x x.2]
    · right; ext x; simp [hb, h x x.2]
  exact NoZeroDivisors.to_isDomain _

/-- The real-valued analytic functions on `Ω`. -/
def anRingR (Ω : Set E) : Subalgebra ℝ (Ω → ℝ) where
  carrier := {h | ∃ F : E → ℝ, AnalyticOnNhd ℝ F Ω ∧ ∀ x : Ω, h x = F x}
  mul_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F * G, fun x hx => (hF x hx).mul (hG x hx), fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    exact ⟨F + G, fun x hx => (hF x hx).add (hG x hx), fun x => by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨fun _ => r, fun _ _ => analyticAt_const, fun x => rfl⟩

/-- Complexification `anRingR Ω → anRing Ω`. -/
def toC (Ω : Set E) : anRingR Ω →ₐ[ℝ] anRing Ω where
  toFun h := ⟨fun x => ((h : Ω → ℝ) x : ℂ), by
    obtain ⟨F, hF, hh⟩ := h.2
    exact ⟨fun x => (F x : ℂ), fun x hx => (Complex.ofRealCLM.analyticAt _).comp (hF x hx),
      fun x => by simp [hh]⟩⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  commutes' r := by ext; simp

theorem toC_injective (Ω : Set E) : Function.Injective (toC Ω) := by
  intro a b h
  ext x
  have := congrArg (fun c : anRing Ω => (c : Ω → ℂ) x) h
  simpa [toC] using this

theorem anRingR.isDomain {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hne : Ω.Nonempty) : IsDomain (anRingR Ω) := by
  have := anRing.isDomain hΩ hΩc hne
  exact Function.Injective.isDomain (toC Ω) (toC_injective Ω)

/-- **One-variable removable singularity for quotients** (step 3 of Lemma lift for `p = 1`):
if `f, g` are analytic at `c`, `g` is not locally zero and `‖f‖ ≤ M ‖g‖` on a punctured
neighbourhood, then `f = h g` near `c` with `h` analytic at `c`. -/
theorem exists_analytic_quot {f g : ℝ → ℂ} {c : ℝ} (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c)
    (hg0 : ¬ ∀ᶠ z in 𝓝 c, g z = 0) {M : ℝ}
    (hb : ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ M * ‖g z‖) :
    ∃ h : ℝ → ℂ, AnalyticAt ℝ h c ∧ ∀ᶠ z in 𝓝 c, f z = h z * g z := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (fun ht => hg0 (analyticOrderAt_eq_top.1 ht))
  obtain ⟨g₀, hg₀, hg₀c, hgeq⟩ := hg.analyticOrderAt_eq_natCast.1 hn.symm
  by_cases hf0 : ∀ᶠ z in 𝓝 c, f z = 0
  · exact ⟨0, analyticAt_const, by filter_upwards [hf0] with z hz; simp [hz]⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (fun ht => hf0 (analyticOrderAt_eq_top.1 ht))
  obtain ⟨f₀, hf₀, hf₀c, hfeq⟩ := hf.analyticOrderAt_eq_natCast.1 hm.symm
  have hmn : n ≤ m := by
    by_contra hlt
    push Not at hlt
    apply hf₀c
    set k := n - m
    have hev : ∀ᶠ z in 𝓝[≠] c, ‖f₀ z‖ ≤ M * (|z - c| ^ k * ‖g₀ z‖) := by
      filter_upwards [hb, nhdsWithin_le_nhds hfeq, nhdsWithin_le_nhds hgeq,
        self_mem_nhdsWithin] with z hz h1 h2 h3
      rw [h1, h2, norm_smul, norm_smul, norm_pow, norm_pow, Real.norm_eq_abs] at hz
      have hpos : 0 < |z - c| ^ m := pow_pos (abs_pos.2 (sub_ne_zero.2 h3)) _
      have : |z - c| ^ n = |z - c| ^ m * |z - c| ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hz
      refine le_of_mul_le_mul_left ?_ hpos
      have e : M * (|z - c| ^ m * |z - c| ^ k * ‖g₀ z‖) =
          |z - c| ^ m * (M * (|z - c| ^ k * ‖g₀ z‖)) := by ring
      linarith
    have hlim : Tendsto (fun z => M * (|z - c| ^ k * ‖g₀ z‖)) (𝓝[≠] c) (𝓝 0) := by
      have hk : 0 < k := by omega
      have : Tendsto (fun z => M * (|z - c| ^ k * ‖g₀ z‖)) (𝓝 c)
          (𝓝 (M * (|c - c| ^ k * ‖g₀ c‖))) :=
        tendsto_const_nhds.mul (((continuous_abs.comp (continuous_sub_right c)).pow k).tendsto c
          |>.mul hg₀.continuousAt.norm)
      simpa [zero_pow hk.ne'] using this.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto f₀ (𝓝[≠] c) (𝓝 0) :=
      squeeze_zero_norm' hev hlim
    exact tendsto_nhds_unique (hf₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h0
  refine ⟨fun z => ((z - c) ^ (m - n) : ℝ) * f₀ z / g₀ z, ?_, ?_⟩
  · have ha : AnalyticAt ℝ (fun z : ℝ => (((z - c) ^ (m - n) : ℝ) : ℂ)) c :=
      (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).pow _)
    exact (ha.mul hf₀).div hg₀ hg₀c
  · filter_upwards [hfeq, hgeq, hg₀.continuousAt.eventually_ne hg₀c] with z h1 h2 h3
    rw [h1, h2, Complex.real_smul, Complex.real_smul]
    field_simp
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
    ring

/-- **Cauchy's root bound.** -/
theorem norm_le_of_monic_root {d : ℕ} (a : Fin d → ℂ) {w : ℂ}
    (hw : w ^ d + ∑ i, a i * w ^ (i : ℕ) = 0) : ‖w‖ ≤ max 1 (∑ i, ‖a i‖) := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖w‖ := (le_max_left _ _).trans_lt hlt
  have hS : ∑ i, ‖a i‖ < ‖w‖ := (le_max_right _ _).trans_lt hlt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hw
  have key : ‖w‖ ^ d ≤ (∑ i, ‖a i‖) * ‖w‖ ^ (d - 1) := by
    have : w ^ d = -∑ i, a i * w ^ (i : ℕ) := eq_neg_of_add_eq_zero_left hw
    calc ‖w‖ ^ d = ‖∑ i, a i * w ^ (i : ℕ)‖ := by rw [← norm_pow, this, norm_neg]
      _ ≤ ∑ i, ‖a i‖ * ‖w‖ ^ (i : ℕ) := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_mul, norm_pow]
      _ ≤ ∑ i, ‖a i‖ * ‖w‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
      _ = (∑ i, ‖a i‖) * ‖w‖ ^ (d - 1) := by rw [Finset.sum_mul]
  have hpos : 0 < ‖w‖ ^ (d - 1) := pow_pos (by linarith) _
  have : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this] at key
  have := le_of_mul_le_mul_right key hpos
  linarith

/-- **Homogeneous form:** if `f^d + Σ aᵢ fⁱ g^{d-i} = 0` then `‖f‖ ≤ max 1 (Σ‖aᵢ‖) ‖g‖`. -/
theorem norm_le_of_hom_root {d : ℕ} (a : Fin d → ℂ) {f g : ℂ}
    (h : f ^ d + ∑ i, a i * f ^ (i : ℕ) * g ^ (d - i) = 0) :
    ‖f‖ ≤ max 1 (∑ i, ‖a i‖) * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at h
    have : f ^ d = 0 := by
      have e : ∑ i : Fin d, a i * f ^ (i : ℕ) * (0 : ℂ) ^ (d - i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega), mul_zero]
      rwa [e, add_zero] at h
    simp [pow_eq_zero_iff hd.ne' |>.1 this]
  have hw : (f / g) ^ d + ∑ i, a i * (f / g) ^ (i : ℕ) = 0 := by
    have hgd : g ^ d ≠ 0 := pow_ne_zero _ hg
    have : ((f / g) ^ d + ∑ i, a i * (f / g) ^ (i : ℕ)) * g ^ d =
        f ^ d + ∑ i, a i * f ^ (i : ℕ) * g ^ (d - i) := by
      rw [add_mul, Finset.sum_mul, div_pow, div_mul_cancel₀ _ hgd]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : g ^ d = g ^ (i : ℕ) * g ^ (d - i) := by rw [← pow_add]; congr 1; omega
      rw [this, div_pow]
      field_simp
    rw [h] at this
    exact (mul_eq_zero.1 this).resolve_right hgd
  have := norm_le_of_monic_root a hw
  rw [norm_div] at this
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  rwa [div_le_iff₀ hgpos] at this

/-- **Step 3 of Lemma lift for `p = 1`, local form:** a quotient `f/g` of analytic functions
which is integral over analytic functions (`f^d + Σ aᵢ fⁱ g^{d-i} = 0`) is analytic. -/
theorem analytic_of_integral_quot {d : ℕ} {f g : ℝ → ℂ} {a : Fin d → ℝ → ℂ} {c : ℝ}
    (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) (hg0 : ¬ ∀ᶠ z in 𝓝 c, g z = 0)
    (ha : ∀ i, ContinuousAt (a i) c)
    (hrel : ∀ᶠ z in 𝓝 c, f z ^ d + ∑ i, a i z * f z ^ (i : ℕ) * g z ^ (d - i) = 0) :
    ∃ h : ℝ → ℂ, AnalyticAt ℝ h c ∧ ∀ᶠ z in 𝓝 c, f z = h z * g z := by
  have hbd : ∀ᶠ z in 𝓝 c, ∀ i, ‖a i z‖ ≤ ‖a i c‖ + 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (ha i).norm.eventually (gt_mem_nhds (lt_add_one ‖a i c‖))
    filter_upwards [this] with z hz using hz.le
  refine exists_analytic_quot hf hg hg0 (M := max 1 (∑ i, (‖a i c‖ + 1))) ?_
  filter_upwards [nhdsWithin_le_nhds hrel, nhdsWithin_le_nhds hbd] with z h1 h2
  refine (norm_le_of_hom_root (fun i => a i z) h1).trans ?_
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (Finset.sum_le_sum fun i _ => h2 i))
    (norm_nonneg _)

end SemialgMoments.Families.LiftRing
