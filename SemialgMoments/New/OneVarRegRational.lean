module

public import SemialgMoments.New.BranchBasePoint
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville

/-!
# Regular singularities, I: single-valued functions of moderate growth are rational

Complex-analytic part of the proof of `RegHyp` (`New/OneVarClaim.lean`).

* `exists_poly_of_growth` — an entire function with `‖F z‖ ≤ C ‖z‖ ^ N` for large `z` is a
  polynomial (Liouville, by induction on `N` with `dslope`).
* `analyticAt_pow_mul_of_bound` — if `F` is holomorphic on a punctured neighbourhood of `s` and
  `‖F z‖ · |z - s| ^ N` is bounded there, then `(z - s) ^ (N + 1) F(z)` is holomorphic at `s`
  (Riemann).
* `exists_rational_of_growth` — a function holomorphic off a finite set `S`, with polynomial
  growth at every point of `S` and at infinity, satisfies `B F = A` off `S` with polynomials
  `A`, `B`, the zeros of `B` being in `S`.
* `exists_extension_of_pathIndep` — a germ which can be continued along every path of an open
  set `Ω` from a base point, with a result depending only on the end point, is the germ of a
  function holomorphic on `Ω` (whose germ at any point is the continuation along any path).
* `exists_extension_of_loopInvariant` — in particular a germ fixed by all loops avoiding a finite
  set `S` extends to a holomorphic function on the complement of `S`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-! ### Liouville with polynomial growth -/

/-- **Liouville for polynomial growth.** -/
theorem exists_poly_of_growth (N : ℕ) : ∀ {F : ℂ → ℂ} (_ : Differentiable ℂ F) {C R : ℝ}
    (_ : ∀ z, R < ‖z‖ → ‖F z‖ ≤ C * ‖z‖ ^ N), ∃ A : ℂ[X], ∀ z, F z = A.eval z := by
  induction N with
  | zero =>
    intro F hF C R hb
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    have hbd : Bornology.IsBounded (range F) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max C C₁, ?_⟩
      rintro _ ⟨z, rfl⟩
      rcases lt_or_ge R ‖z‖ with h | h
      · have := hb z h
        rw [pow_zero, mul_one] at this
        exact this.trans (le_max_left _ _)
      · exact (hC₁ z (mem_closedBall_zero_iff.2 h)).trans (le_max_right _ _)
    exact ⟨Polynomial.C (F 0), fun z => by rw [eval_C]; exact hF.apply_eq_apply_of_bounded hbd z 0⟩
  | succ N ih =>
    intro F hF C R hb
    have hG : Differentiable ℂ (dslope F 0) := fun z =>
      ((Complex.differentiableOn_dslope (s := univ) univ_mem).2 hF.differentiableOn z
        (mem_univ z)).differentiableAt univ_mem
    have hGb : ∀ z, max R 1 < ‖z‖ → ‖dslope F 0 z‖ ≤ (|C| + ‖F 0‖) * ‖z‖ ^ N := by
      intro z hz
      have hR : R < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hz
      have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
      have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div]
      rw [div_le_iff₀ (by linarith)]
      have h2 : ‖F z‖ ≤ |C| * ‖z‖ ^ (N + 1) :=
        (hb z hR).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have h3 : ‖F 0‖ ≤ ‖F 0‖ * ‖z‖ ^ (N + 1) :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h1.le)
      calc ‖F z - F 0‖ ≤ ‖F z‖ + ‖F 0‖ := norm_sub_le _ _
        _ ≤ |C| * ‖z‖ ^ (N + 1) + ‖F 0‖ * ‖z‖ ^ (N + 1) := add_le_add h2 h3
        _ = (|C| + ‖F 0‖) * ‖z‖ ^ N * ‖z‖ := by ring
    obtain ⟨A, hA⟩ := ih hG hGb
    refine ⟨Polynomial.C (F 0) + X * A, fun z => ?_⟩
    rw [eval_add, eval_C, eval_mul, eval_X, ← hA]
    by_cases hz0 : z = 0
    · rw [hz0]; simp
    · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
      field_simp
      ring

/-! ### Riemann -/

/-- **Removable singularity after multiplication by a power.** -/
theorem analyticAt_pow_mul_of_bound {F : ℂ → ℂ} {s : ℂ} {N : ℕ} {C ε : ℝ} (hε : 0 < ε)
    (hF : ∀ z, z ≠ s → dist z s < ε → AnalyticAt ℂ F z)
    (hb : ∀ z, z ≠ s → dist z s < ε → ‖F z‖ * dist z s ^ N ≤ C) :
    AnalyticAt ℂ (fun z => (z - s) ^ (N + 1) * F z) s := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝[≠] s, dist z s < ε :=
      nhdsWithin_le_nhds (ball_mem_nhds s hε)
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzs
    exact (((analyticAt_id.sub analyticAt_const).pow (N + 1)).mul (hF z hzs hz)).differentiableAt
  · rw [ContinuousAt, sub_self, zero_pow (Nat.succ_ne_zero N), zero_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun z : ℂ => |C| * dist z s) (𝓝 s) (𝓝 0) := by
      have : Continuous fun z : ℂ => |C| * dist z s := by fun_prop
      simpa using this.tendsto s
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [ball_mem_nhds s hε] with z hz
    by_cases hzs : z = s
    · rw [hzs]; simp
    · rw [norm_mul, norm_pow, ← dist_eq_norm, pow_succ]
      calc dist z s ^ N * dist z s * ‖F z‖ = (‖F z‖ * dist z s ^ N) * dist z s := by ring
        _ ≤ |C| * dist z s :=
          mul_le_mul_of_nonneg_right ((hb z hzs hz).trans (le_abs_self C)) dist_nonneg

/-! ### Moderate growth implies rational -/

/-- **A single-valued function of moderate growth is rational.**  `F` is holomorphic off the
finite set `S`, `‖F z‖ · |z - s| ^ N` is bounded near every `s ∈ S`, and `‖F z‖ ≤ C ‖z‖ ^ N` for
large `z`.  Then `B F = A` off `S`, with polynomials `A`, `B`, the zeros of `B` lying in `S`. -/
theorem exists_rational_of_growth (S : Finset ℂ) : ∀ (F : ℂ → ℂ),
    (∀ z, z ∉ S → AnalyticAt ℂ F z) →
    (∀ s ∈ S, ∃ (N : ℕ) (C ε : ℝ), 0 < ε ∧
      ∀ z, z ∉ S → dist z s < ε → ‖F z‖ * dist z s ^ N ≤ C) →
    (∃ (N : ℕ) (C R : ℝ), ∀ z, z ∉ S → R < ‖z‖ → ‖F z‖ ≤ C * ‖z‖ ^ N) →
    ∃ A B : ℂ[X], (∀ z, B.eval z = 0 → z ∈ S) ∧ ∀ z, z ∉ S → B.eval z * F z = A.eval z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hF _ hinf
    obtain ⟨N, C, R, hb⟩ := hinf
    obtain ⟨A, hA⟩ := exists_poly_of_growth N
      (fun z => (hF z (Finset.notMem_empty z)).differentiableAt)
      (fun z hz => hb z (Finset.notMem_empty z) hz)
    exact ⟨A, 1, fun z hz => by simp at hz, fun z _ => by rw [eval_one, one_mul, hA]⟩
  | insert s S' hs ih =>
    intro F hF hfin hinf
    obtain ⟨N, C, ε, hε, hb⟩ := hfin s (Finset.mem_insert_self s S')
    -- a punctured ball around `s` avoiding `S'`
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1
      (S'.finite_toSet.isClosed.isOpen_compl.mem_nhds (show s ∈ ((S' : Set ℂ))ᶜ from hs))
    have hni : ∀ z, z ≠ s → dist z s < min ε ε₁ → z ∉ insert s S' := by
      intro z hzs hz hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · exact hzs h
      · exact hball (mem_ball.2 (lt_of_lt_of_le hz (min_le_right _ _))) h
    set F₁ : ℂ → ℂ := fun z => (z - s) ^ (N + 1) * F z with hF₁
    have hF₁s : AnalyticAt ℂ F₁ s :=
      analyticAt_pow_mul_of_bound (lt_min hε hε₁) (fun z hzs hz => hF z (hni z hzs hz))
        (fun z hzs hz => hb z (hni z hzs hz) (lt_of_lt_of_le hz (min_le_left _ _)))
    have hF₁a : ∀ z, z ∉ S' → AnalyticAt ℂ F₁ z := by
      intro z hz
      by_cases hzs : z = s
      · rw [hzs]; exact hF₁s
      · exact ((analyticAt_id.sub analyticAt_const).pow (N + 1)).mul
          (hF z fun h => (Finset.mem_insert.1 h).elim hzs hz)
    have hfin₁ : ∀ s' ∈ S', ∃ (N' : ℕ) (C' ε' : ℝ), 0 < ε' ∧
        ∀ z, z ∉ S' → dist z s' < ε' → ‖F₁ z‖ * dist z s' ^ N' ≤ C' := by
      intro s' hs'
      obtain ⟨N', C', ε', hε', hb'⟩ := hfin s' (Finset.mem_insert_of_mem hs')
      refine ⟨N', (ε' + dist s' s) ^ (N + 1) * |C'|, ε', hε', fun z hz hd => ?_⟩
      by_cases hzs : z = s
      · have : F₁ z = 0 := by rw [hF₁, hzs]; simp
        rw [this, norm_zero, zero_mul]
        positivity
      · have hzi : z ∉ insert s S' := fun h => (Finset.mem_insert.1 h).elim hzs hz
        have h1 := (hb' z hzi hd).trans (le_abs_self C')
        have h2 : ‖z - s‖ ≤ ε' + dist s' s := by
          rw [← dist_eq_norm]
          exact (dist_triangle z s' s).trans (by linarith)
        have h3 : ‖z - s‖ ^ (N + 1) ≤ (ε' + dist s' s) ^ (N + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) h2 _
        have h0 : 0 ≤ ‖F z‖ * dist z s' ^ N' := by positivity
        calc ‖F₁ z‖ * dist z s' ^ N' = ‖z - s‖ ^ (N + 1) * (‖F z‖ * dist z s' ^ N') := by
              rw [hF₁]; simp only [norm_mul, norm_pow]; ring
          _ ≤ (ε' + dist s' s) ^ (N + 1) * |C'| :=
              mul_le_mul h3 h1 h0 (by positivity)
    have hinf₁ : ∃ (N' : ℕ) (C' R' : ℝ), ∀ z, z ∉ S' → R' < ‖z‖ → ‖F₁ z‖ ≤ C' * ‖z‖ ^ N' := by
      obtain ⟨N', C', R', hb'⟩ := hinf
      refine ⟨N + 1 + N', 2 ^ (N + 1) * |C'|, max R' ‖s‖, fun z hz hR => ?_⟩
      have hR' : R' < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hR
      have hs' : ‖s‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hR
      have hzs : z ≠ s := fun h => by rw [h] at hs'; exact lt_irrefl _ hs'
      have hzi : z ∉ insert s S' := fun h => (Finset.mem_insert.1 h).elim hzs hz
      have h1 : ‖F z‖ ≤ |C'| * ‖z‖ ^ N' :=
        (hb' z hzi hR').trans (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
      have h2 : ‖z - s‖ ≤ 2 * ‖z‖ := (norm_sub_le _ _).trans (by linarith)
      have h3 : ‖z - s‖ ^ (N + 1) ≤ (2 * ‖z‖) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg _) h2 _
      calc ‖F₁ z‖ = ‖z - s‖ ^ (N + 1) * ‖F z‖ := by rw [hF₁]; simp only [norm_mul, norm_pow]
        _ ≤ (2 * ‖z‖) ^ (N + 1) * (|C'| * ‖z‖ ^ N') :=
            mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
        _ = 2 ^ (N + 1) * |C'| * ‖z‖ ^ (N + 1 + N') := by ring
    obtain ⟨A, B, hB, hAB⟩ := ih F₁ hF₁a hfin₁ hinf₁
    refine ⟨A, B * (X - Polynomial.C s) ^ (N + 1), fun z hz => ?_, fun z hz => ?_⟩
    · rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at hz
      rcases hz with h | h
      · exact Finset.mem_insert_of_mem (hB z h)
      · rw [sub_eq_zero.1 (pow_eq_zero_iff (Nat.succ_ne_zero N) |>.1 h)]
        exact Finset.mem_insert_self _ _
    · have hz' : z ∉ S' := fun h => hz (Finset.mem_insert_of_mem h)
      rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_assoc]
      exact hAB z hz'

/-! ### Single-valued extension -/

/-- The straight path from `b` to `c`. -/
def segPath (b c : ℂ) : Path b c where
  toFun t := b + (t : ℝ) • (c - b)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem segPath_apply (b c : ℂ) (t : I) : segPath b c t = b + (t : ℝ) • (c - b) := rfl

theorem segPath_mem_segment (b c : ℂ) (t : I) : segPath b c t ∈ segment ℝ b c := by
  refine ⟨1 - (t : ℝ), (t : ℝ), by linarith [t.2.2], t.2.1, by ring, ?_⟩
  rw [segPath_apply]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem segPath_mem_of_convex {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {b c : ℂ} (hb : b ∈ Ω) (hc : c ∈ Ω)
    (t : I) : segPath b c t ∈ Ω :=
  hΩ.segment_subset hb hc (segPath_mem_segment b c t)

/-- **Single-valued extension.**  A germ at `z₁ ∈ Ω` (`Ω` open, any two points joined inside
`Ω`) which continues along every path in `Ω`, the result depending only on the end point, is the
germ of a function holomorphic on `Ω`, and the continuation along any path of `Ω` is the germ of
that function. -/
theorem exists_extension_of_pathIndep {Ω : Set ℂ} (hΩ : IsOpen Ω) {z₁ : ℂ} {g : GermAt z₁}
    (hjoin : ∀ b ∈ Ω, ∃ γ : Path z₁ b, ∀ t, γ t ∈ Ω)
    (hcont : ∀ (b : ℂ) (γ : Path z₁ b), (∀ t, γ t ∈ Ω) → ∃ h, PCont γ g h)
    (hind : ∀ (b : ℂ) (γ γ' : Path z₁ b), (∀ t, γ t ∈ Ω) → (∀ t, γ' t ∈ Ω) →
      ∀ h h', PCont γ g h → PCont γ' g h' → h = h') :
    ∃ F : ℂ → ℂ, (∀ z ∈ Ω, AnalyticAt ℂ F z) ∧
      ∀ (b : ℂ) (γ : Path z₁ b), (∀ t, γ t ∈ Ω) → PCont γ g ((F : ℂ → ℂ) : GermAt b) := by
  classical
  -- a representative of the continuation at every point of `Ω`
  have hrep : ∀ b : ℂ, ∃ f : ℂ → ℂ, b ∈ Ω → ∃ γ : Path z₁ b, (∀ t, γ t ∈ Ω) ∧
      PCont γ g ((f : ℂ → ℂ) : GermAt b) := by
    intro b
    by_cases hb : b ∈ Ω
    · obtain ⟨γ, hγ⟩ := hjoin b hb
      obtain ⟨h, hh⟩ := hcont b γ hγ
      obtain ⟨K, hK, hK0, hK1⟩ := hh
      exact ⟨K 1, fun _ => ⟨γ, hγ, K, hK, hK0, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using hrep
  set F : ℂ → ℂ := fun b => f b b with hFdef
  have key : ∀ (b : ℂ) (γ : Path z₁ b), (∀ t, γ t ∈ Ω) → ∀ k : ℂ → ℂ,
      PCont γ g ((k : ℂ → ℂ) : GermAt b) → AnalyticAt ℂ k b ∧ F =ᶠ[𝓝 b] k := by
    intro b γ hγ k hk
    have hb : b ∈ Ω := by have := hγ 1; rwa [γ.target] at this
    have hka : AnalyticAt ℂ k b := by
      obtain ⟨K, hK, -, hK1⟩ := hk
      have := hK.analyticAt 1
      rw [γ.target] at this
      exact this.congr (Germ.coe_eq.1 hK1)
    refine ⟨hka, ?_⟩
    obtain ⟨ρ, hρ, hana⟩ := hka.exists_ball_analyticOnNhd
    obtain ⟨ρ₁, hρ₁, hsub⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hb)
    have hmem : ball b (min ρ ρ₁) ∈ 𝓝 b := ball_mem_nhds b (lt_min hρ hρ₁)
    filter_upwards [hmem] with c hc
    have hcΩ : c ∈ Ω := hsub (ball_subset_ball (min_le_right _ _) hc)
    have hseg : ∀ t, segPath b c t ∈ ball b (min ρ ρ₁) := fun t =>
      segPath_mem_of_convex (convex_ball b _) (mem_ball_self (lt_min hρ hρ₁)) hc t
    have hsegΩ : ∀ t, segPath b c t ∈ Ω := fun t =>
      hsub (ball_subset_ball (min_le_right _ _) (hseg t))
    have hsegk : PCont (segPath b c) ((k : ℂ → ℂ) : GermAt b) ((k : ℂ → ℂ) : GermAt c) :=
      PCont.of_analytic _ fun t => hana _ (ball_subset_ball (min_le_left _ _) (hseg t))
    obtain ⟨η, hη, hηc⟩ := hf c hcΩ
    have hcat : ∀ t, (γ.trans (segPath b c)) t ∈ Ω := by
      intro t
      have : (γ.trans (segPath b c)) t ∈ range (γ.trans (segPath b c)) := mem_range_self t
      rw [Path.trans_range] at this
      rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]; exact hγ u
      · rw [← hu]; exact hsegΩ u
    obtain ⟨m, hm⟩ := hcont c _ hcat
    obtain ⟨m', hm1, hm2⟩ := hm.split
    have e1 : m' = ((k : ℂ → ℂ) : GermAt b) := hm1.unique hk
    rw [e1] at hm2
    have e2 : m = ((k : ℂ → ℂ) : GermAt c) := hm2.unique hsegk
    have e3 : ((f c : ℂ → ℂ) : GermAt c) = m := hind c η _ hη hcat _ _ hηc hm
    have e4 : f c =ᶠ[𝓝 c] k := Germ.coe_eq.1 (e3.trans e2)
    exact e4.self_of_nhds
  refine ⟨F, fun z hz => ?_, fun b γ hγ => ?_⟩
  · obtain ⟨η, hη, hηc⟩ := hf z hz
    obtain ⟨ha, he⟩ := key z η hη _ hηc
    exact ha.congr he.symm
  · obtain ⟨h, hh⟩ := hcont b γ hγ
    obtain ⟨K, hK, hK0, hK1⟩ := hh
    have hk : PCont γ g ((K 1 : ℂ → ℂ) : GermAt b) := ⟨K, hK, hK0, rfl⟩
    obtain ⟨-, he⟩ := key b γ hγ _ hk
    rwa [Germ.coe_eq.2 he]

/-- Loop invariance gives continuation along paths and independence of the path. -/
theorem pathIndep_of_loopInvariant {S : Set ℂ} {t₀ : ℂ} {g : GermAt t₀}
    (hinv : ∀ γ : Loop S t₀, Cont γ.1 g g) :
    (∀ (b : ℂ) (γ : Path t₀ b), (∀ t, γ t ∈ Sᶜ) → ∃ h, PCont γ g h) ∧
    (∀ (b : ℂ) (γ γ' : Path t₀ b), (∀ t, γ t ∈ Sᶜ) → (∀ t, γ' t ∈ Sᶜ) →
      ∀ h h', PCont γ g h → PCont γ' g h' → h = h') := by
  have hloop : ∀ (b : ℂ) (γ γ' : Path t₀ b), (∀ t, γ t ∈ Sᶜ) → (∀ t, γ' t ∈ Sᶜ) →
      ∃ k, PCont γ g k ∧ PCont γ' g k := by
    intro b γ γ' hγ hγ'
    have hav : ∀ t, (γ.trans γ'.symm) t ∉ S := by
      intro t
      have : (γ.trans γ'.symm) t ∈ range (γ.trans γ'.symm) := mem_range_self t
      rw [Path.trans_range] at this
      rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]; exact hγ u
      · rw [← hu]; exact hγ' _
    obtain ⟨k, hk1, hk2⟩ := (cont_iff_pCont.1 (hinv ⟨_, hav⟩)).split
    exact ⟨k, hk1, hk2.of_symm⟩
  refine ⟨fun b γ hγ => ?_, fun b γ γ' hγ hγ' h h' hh hh' => ?_⟩
  · obtain ⟨k, hk, -⟩ := hloop b γ γ hγ hγ
    exact ⟨k, hk⟩
  · obtain ⟨k, hk1, hk2⟩ := hloop b γ γ' hγ hγ'
    rw [hh.unique hk1, hh'.unique hk2]

/-- **A loop-invariant germ extends to the complement of the singular set.** -/
theorem exists_extension_of_loopInvariant {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} (h0 : t₀ ∉ S)
    {g : GermAt t₀} (hinv : ∀ γ : Loop S t₀, Cont γ.1 g g) :
    ∃ F : ℂ → ℂ, (∀ z, z ∉ S → AnalyticAt ℂ F z) ∧ ((F : ℂ → ℂ) : GermAt t₀) = g ∧
      ∀ (b : ℂ) (γ : Path t₀ b), (∀ t, γ t ∉ S) → PCont γ g ((F : ℂ → ℂ) : GermAt b) := by
  obtain ⟨hcont, hind⟩ := pathIndep_of_loopInvariant hinv
  have hjoin : ∀ b ∈ Sᶜ, ∃ γ : Path t₀ b, ∀ t, γ t ∈ Sᶜ := by
    intro b hb
    obtain ⟨η, hη, -⟩ := exists_path_in_ball_avoiding (r := max ‖t₀‖ ‖b‖ + 1) hS
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) h0 hb
    exact ⟨η, hη⟩
  obtain ⟨F, hF, hFc⟩ := exists_extension_of_pathIndep hS.isClosed.isOpen_compl hjoin hcont hind
  refine ⟨F, hF, ?_, hFc⟩
  have h1 := hFc t₀ (Path.refl t₀) fun _ => h0
  have h2 : PCont (Path.refl t₀) g g := cont_iff_pCont.1 (hinv (constLoop h0))
  exact h1.unique h2

end SemialgMoments.OneVar

end
end
