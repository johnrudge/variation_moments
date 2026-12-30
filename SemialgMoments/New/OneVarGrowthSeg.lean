module

public import SemialgMoments.New.OneVarRegMain
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Moderate growth of arc integrals, I: segments in the parameter plane

For `φ`, `ρ` holomorphic on a disc `ball P r` of the parameter plane, `segC φ ρ A B` is the Cauchy
transform of the form `ρ dx` pushed forward by `φ` along the straight segment from `A` to `B`.  It
is the Cauchy transform `cau` of the analytic arc `τ ↦ φ (A + τ (B - A))`, `τ ∈ [0, 1]`, so the
continuation theorem `ArcData.cau_continuation` applies to it.

* `DiscData`: the local data (a disc on which `φ - φ P` and `φ'` vanish at most at the centre, and
  on which `ρ / φ'` is a branch of the algebraic function `p`).
* `DiscData.polygon_algZ`: **the Cauchy transform of a closed polygon in the disc is, off a null
  set, `2πi` times an integer combination of branches of `p`.**  No contour is deformed: the
  transform vanishes near infinity (the integrand has a primitive on the disc), and it continues
  along every path avoiding a finite set, picking up elements of `AlgZ`; continue `0` from
  infinity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-! ### Sums of Cauchy transforms -/

/-- Continuation of a finite sum of Cauchy transforms of analytic arcs with the same curve `p`. -/
theorem sum_cau_continuation {ι : Type*} (T : Finset ι) {φ ρ : ι → ℂ → ℂ} {a b : ι → ℝ}
    {p : ℂ[X][X]} (H : ∀ i ∈ T, ArcData (φ i) (ρ i) (a i) (b i) p) {γ : I → ℂ}
    (hγ : Continuous γ) (hE : ∀ i ∈ T, ∀ t, γ t ∉ excSet (φ i) (a i) (b i) p)
    (h0 : ∀ i ∈ T, γ 0 ∉ arc (φ i) (a i) (b i)) (h1 : ∀ i ∈ T, γ 1 ∉ arc (φ i) (a i) (b i)) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      F 0 =ᶠ[𝓝 (γ 0)] (fun s => ∑ i ∈ T, cau (φ i) (ρ i) (a i) (b i) s) ∧
      ∃ g, AlgZ p twoPiI (γ 1) g ∧
        F 1 =ᶠ[𝓝 (γ 1)] fun s => ∑ i ∈ T, cau (φ i) (ρ i) (a i) (b i) s + g s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0, isContinuation_const fun _ => analyticAt_const, by simp,
      fun _ => 0, AlgZ.zero, by simp⟩
  | insert k T hk ih =>
    obtain ⟨F, hF, hF0, g, hg, hF1⟩ := ih (fun j hj => H j (Finset.mem_insert_of_mem hj))
      (fun j hj => hE j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    obtain ⟨F', hF', hF0', g', hg', hF1'⟩ := (H k (Finset.mem_insert_self _ _)).cau_continuation
      hγ (hE k (Finset.mem_insert_self _ _)) (h0 k (Finset.mem_insert_self _ _))
      (h1 k (Finset.mem_insert_self _ _))
    refine ⟨_, hF.add hF', ?_, fun s => g s + g' s, hg.add hg', ?_⟩
    · filter_upwards [hF0, hF0'] with z e1 e2
      simp only [Pi.add_apply, e1, e2, Finset.sum_insert hk]
      ring
    · filter_upwards [hF1, hF1'] with z e1 e2
      simp only [Pi.add_apply, e1, e2, Finset.sum_insert hk]
      ring

/-- **A sum of Cauchy transforms which vanishes near one point is, near every other generic
point, minus an element of `AlgZ`.** -/
theorem algZ_of_sum_cau_eq_zero {ι : Type*} (T : Finset ι) {φ ρ : ι → ℂ → ℂ} {a b : ι → ℝ}
    {p : ℂ[X][X]} (H : ∀ i ∈ T, ArcData (φ i) (ρ i) (a i) (b i) p)
    (hfin : ∀ i ∈ T, (excSet (φ i) (a i) (b i) p).Finite) {s₀ s₁ : ℂ}
    (h0E : ∀ i ∈ T, s₀ ∉ excSet (φ i) (a i) (b i) p) (h0 : ∀ i ∈ T, s₀ ∉ arc (φ i) (a i) (b i))
    (h1E : ∀ i ∈ T, s₁ ∉ excSet (φ i) (a i) (b i) p) (h1 : ∀ i ∈ T, s₁ ∉ arc (φ i) (a i) (b i))
    (hz : ∀ᶠ s in 𝓝 s₀, ∑ i ∈ T, cau (φ i) (ρ i) (a i) (b i) s = 0) :
    ∃ g, AlgZ p twoPiI s₁ g ∧
      ∀ᶠ z in 𝓝 s₁, ∑ i ∈ T, cau (φ i) (ρ i) (a i) (b i) z + g z = 0 := by
  classical
  set E : Set ℂ := ⋃ i ∈ T, excSet (φ i) (a i) (b i) p with hEdef
  have hEfin : E.Finite := Set.Finite.biUnion T.finite_toSet fun i hi => hfin i hi
  have hconn : IsPathConnected Eᶜ :=
    hEfin.countable.isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have hs₀ : s₀ ∈ Eᶜ := by
    simp only [hEdef, mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi => h0E i hi
  have hs₁ : s₁ ∈ Eᶜ := by
    simp only [hEdef, mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi => h1E i hi
  have hj := hconn.joinedIn s₀ hs₀ s₁ hs₁
  set γ := hj.somePath with hγdef
  have hγE : ∀ i ∈ T, ∀ t, γ t ∉ excSet (φ i) (a i) (b i) p := fun i hi t hmem =>
    hj.somePath_mem t (mem_iUnion₂.2 ⟨i, hi, hmem⟩)
  obtain ⟨F, hF, hF0, g, hg, hF1⟩ := sum_cau_continuation T H γ.continuous hγE
    (fun i hi => by rw [γ.source]; exact h0 i hi) (fun i hi => by rw [γ.target]; exact h1 i hi)
  rw [γ.source] at hF0
  rw [γ.target] at hF1 hg
  have hzero : IsContinuation γ (fun _ _ => (0 : ℂ)) :=
    isContinuation_const (f := fun _ => (0 : ℂ)) fun _ => analyticAt_const
  have e0 : F 0 =ᶠ[𝓝 (γ 0)] (fun _ => (0 : ℂ)) := by
    rw [γ.source]
    filter_upwards [hF0, hz] with z e1 e2
    rw [e1, e2]
  have e1 := hF.eventuallyEq γ.continuous hzero e0 1
  rw [γ.target] at e1
  refine ⟨g, hg, ?_⟩
  filter_upwards [hF1, e1] with z a1 a2
  rw [← a1, a2]

/-! ### Segments -/

/-- `φ` along the segment from `A` to `B`. -/
def segφ (φ : ℂ → ℂ) (A B : ℂ) : ℂ → ℂ := fun y => φ (A + y * (B - A))

/-- `ρ dx` along the segment from `A` to `B`. -/
def segρ (ρ : ℂ → ℂ) (A B : ℂ) : ℂ → ℂ := fun y => (B - A) * ρ (A + y * (B - A))

/-- The Cauchy transform along the segment from `A` to `B` of the parameter plane. -/
def segC (φ ρ : ℂ → ℂ) (A B : ℂ) : ℂ → ℂ := cau (segφ φ A B) (segρ ρ A B) 0 1

theorem segC_apply (φ ρ : ℂ → ℂ) (A B s : ℂ) :
    segC φ ρ A B s = ∫ τ in (0 : ℝ)..1,
      (B - A) * ρ (A + (τ : ℂ) * (B - A)) / (s - φ (A + (τ : ℂ) * (B - A))) := rfl

/-- Reversal of the segment. -/
theorem segC_symm (φ ρ : ℂ → ℂ) (A B s : ℂ) : segC φ ρ A B s = -segC φ ρ B A s := by
  rw [segC_apply, segC_apply, ← intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun τ : ℝ => -((A - B) * ρ (B + (τ : ℂ) * (A - B)) / (s - φ (B + (τ : ℂ) * (A - B))))) 1
  simp only [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : B + ((1 - x : ℝ) : ℂ) * (A - B) = A + (x : ℂ) * (B - A) := by push_cast; ring
  simp only [e]
  ring

/-- A real interval is a segment. -/
theorem cau_eq_segC (φ ρ : ℂ → ℂ) (c d : ℝ) (s : ℂ) :
    cau φ ρ c d s = segC φ ρ (c : ℂ) (d : ℂ) s := by
  rw [segC_apply]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun x : ℝ => ρ (x : ℂ) / (s - φ (x : ℂ))) (d - c) c
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  change (∫ x in c..d, ρ (x : ℂ) / (s - φ (x : ℂ))) = _
  rw [← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : ((c + (d - c) * x : ℝ) : ℂ) = (c : ℂ) + (x : ℂ) * ((d : ℂ) - (c : ℂ)) := by
    push_cast; ring
  simp only [e, Complex.real_smul]
  push_cast
  ring

/-! ### Discs in the parameter plane -/

/-- Local data on a disc of the parameter plane: `φ`, `ρ` holomorphic, `φ - φ P` and `φ'` without
zeros off the centre, and `ρ / φ'` a branch of `p` over `φ`. -/
structure DiscData (φ ρ : ℂ → ℂ) (p : ℂ[X][X]) (P : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  anφ : AnalyticOnNhd ℂ φ (ball P r)
  anρ : AnalyticOnNhd ℂ ρ (ball P r)
  ne : ∀ x ∈ ball P r, x ≠ P → φ x ≠ φ P
  dne : ∀ x ∈ ball P r, x ≠ P → deriv φ x ≠ 0
  alg : ∀ x ∈ ball P r, deriv φ x ≠ 0 → (spec p (φ x)).eval (ρ x / deriv φ x) = 0

namespace DiscData

variable {φ ρ : ℂ → ℂ} {p : ℂ[X][X]} {P : ℂ} {r : ℝ}

theorem mono (D : DiscData φ ρ p P r) {r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) :
    DiscData φ ρ p P r' :=
  ⟨h0, D.anφ.mono (ball_subset_ball h), D.anρ.mono (ball_subset_ball h),
    fun x hx => D.ne x (ball_subset_ball h hx), fun x hx => D.dne x (ball_subset_ball h hx),
    fun x hx => D.alg x (ball_subset_ball h hx)⟩

theorem seg_mem {A B : ℂ} (hA : A ∈ ball P r) (hB : B ∈ ball P r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    A + (x : ℂ) * (B - A) ∈ ball P r := by
  have := (convex_ball P r).add_smul_sub_mem hA hB hx
  rwa [Complex.real_smul] at this

theorem seg_mem_nhds {A B : ℂ} (hA : A ∈ ball P r) (hB : B ∈ ball P r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∀ᶠ y : ℂ in 𝓝 (x : ℂ), A + y * (B - A) ∈ ball P r := by
  have hc : ContinuousAt (fun y : ℂ => A + y * (B - A)) (x : ℂ) := by fun_prop
  exact hc.eventually (isOpen_ball.mem_nhds (seg_mem hA hB hx))

theorem hasDerivAt_segφ (D : DiscData φ ρ p P r) {A B y : ℂ} (hy : A + y * (B - A) ∈ ball P r) :
    HasDerivAt (segφ φ A B) ((B - A) * deriv φ (A + y * (B - A))) y := by
  have h1 : HasDerivAt (fun y : ℂ => A + y * (B - A)) (B - A) y := by
    simpa using ((hasDerivAt_id y).mul_const (B - A)).const_add A
  have h2 : HasDerivAt φ (deriv φ (A + y * (B - A))) (A + y * (B - A)) :=
    (D.anφ _ hy).differentiableAt.hasDerivAt
  have := h2.comp y h1
  rw [mul_comm] at this
  exact this

/-- The segment between two points of the disc is an analytic arc with the same curve `p`. -/
theorem arcData (D : DiscData φ ρ p P r) {A B : ℂ} (hA : A ∈ ball P r) (hB : B ∈ ball P r) :
    ArcData (segφ φ A B) (segρ ρ A B) 0 1 p where
  le := zero_le_one
  analytic_φ x hx := AnalyticAt.comp (g := φ) (f := fun y : ℂ => A + y * (B - A))
    (D.anφ _ (seg_mem hA hB hx)) (by fun_prop)
  analytic_ρ x hx := analyticAt_const.mul
    (AnalyticAt.comp (g := ρ) (f := fun y : ℂ => A + y * (B - A))
      (D.anρ _ (seg_mem hA hB hx)) (by fun_prop))
  alg x hx hd := by
    have hmem := seg_mem hA hB hx
    have hBA : B - A ≠ 0 := by
      intro h
      rw [(D.hasDerivAt_segφ hmem).deriv, h, zero_mul] at hd
      exact hd rfl
    have hd' : deriv φ (A + (x : ℂ) * (B - A)) ≠ 0 := by
      intro h
      rw [(D.hasDerivAt_segφ hmem).deriv, h, mul_zero] at hd
      exact hd rfl
    have hc : ContinuousAt (fun y : ℂ => deriv φ (A + y * (B - A))) (x : ℂ) :=
      ContinuousAt.comp (g := deriv φ) (f := fun y : ℂ => A + y * (B - A))
        (D.anφ _ hmem).deriv.continuousAt (by fun_prop)
    filter_upwards [seg_mem_nhds hA hB hx, hc.eventually_ne hd'] with y hy hne
    rw [(D.hasDerivAt_segφ hy).deriv]
    change (spec p (φ (A + y * (B - A)))).eval
      ((B - A) * ρ (A + y * (B - A)) / ((B - A) * deriv φ (A + y * (B - A)))) = 0
    rw [mul_div_mul_left _ _ hBA]
    exact D.alg _ hy hne

theorem excSet_finite (D : DiscData φ ρ p P r) (hreg : (Regular p)ᶜ.Finite) {A B : ℂ}
    (hA : A ∈ ball P r) (hB : B ∈ ball P r) : (excSet (segφ φ A B) 0 1 p).Finite := by
  refine (((Set.finite_singleton _).insert _).union ?_).union hreg
  refine ((Set.finite_singleton (φ A)).insert (φ P)).subset ?_
  rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩
  have hmem := seg_mem hA hB hx
  rw [(D.hasDerivAt_segφ hmem).deriv] at hd
  rcases mul_eq_zero.1 hd with h | h
  · right
    change φ (A + (x : ℂ) * (B - A)) = φ A
    rw [h, mul_zero, add_zero]
  · left
    change φ (A + (x : ℂ) * (B - A)) = φ P
    by_contra hne
    exact D.dne _ hmem (fun e => hne (by rw [e])) h

theorem arc_subset {A B : ℂ} (hA : A ∈ ball P r) (hB : B ∈ ball P r) :
    arc (segφ φ A B) 0 1 ⊆ φ '' ball P r := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, seg_mem hA hB hx, rfl⟩

/-- Off the image of the disc, the Cauchy transform of a segment is the increment of a
primitive. -/
theorem exists_primitive (D : DiscData φ ρ p P r) {s : ℂ} (hs : ∀ x ∈ ball P r, φ x ≠ s) :
    ∃ F : ℂ → ℂ, ∀ A ∈ ball P r, ∀ B ∈ ball P r, segC φ ρ A B s = F B - F A := by
  have hd : DifferentiableOn ℂ (fun x => ρ x / (s - φ x)) (ball P r) :=
    D.anρ.differentiableOn.div (D.anφ.differentiableOn.const_sub s)
      fun x hx => sub_ne_zero.2 (hs x hx).symm
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  refine ⟨F, fun A hA B hB => ?_⟩
  rw [segC_apply]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => F (A + (τ : ℂ) * (B - A)))
      ((B - A) * ρ (A + (x : ℂ) * (B - A)) / (s - φ (A + (x : ℂ) * (B - A)))) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : HasDerivAt (fun y : ℂ => A + y * (B - A)) (B - A) (x : ℂ) := by
      simpa using ((hasDerivAt_id (x : ℂ)).mul_const (B - A)).const_add A
    have h2 := (hF _ (seg_mem hA hB hx)).comp (x : ℂ) h1
    have h3 := h2.comp_ofReal
    exact HasDerivAt.congr_deriv (f := fun τ : ℝ => F (A + (τ : ℂ) * (B - A))) h3
      (by beta_reduce; ring)
  have hcont : ContinuousOn (fun τ : ℝ => (B - A) * ρ (A + (τ : ℂ) * (B - A)) /
      (s - φ (A + (τ : ℂ) * (B - A)))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hmem := seg_mem hA hB hx
    have hL : ContinuousAt (fun τ : ℝ => A + (τ : ℂ) * (B - A)) x := by fun_prop
    have c1 : ContinuousAt (fun τ : ℝ => ρ (A + (τ : ℂ) * (B - A))) x :=
      ContinuousAt.comp (g := ρ) (D.anρ _ hmem).continuousAt hL
    have c2 : ContinuousAt (fun τ : ℝ => φ (A + (τ : ℂ) * (B - A))) x :=
      ContinuousAt.comp (g := φ) (D.anφ _ hmem).continuousAt hL
    exact ((continuousAt_const.mul c1).div (continuousAt_const.sub c2)
      (sub_ne_zero.2 (hs _ hmem).symm)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

/-- **The Cauchy transform of a closed polygon in the disc** is, off a null set, minus an element
of `AlgZ`. -/
theorem polygon_algZ (D : DiscData φ ρ p P r) (hreg : (Regular p)ᶜ.Finite) {r' : ℝ}
    (hr' : 0 < r') (hr'r : r' < r) {n : ℕ} (A B : Fin n → ℂ) (hA : ∀ i, A i ∈ ball P r')
    (hB : ∀ i, B i ∈ ball P r') (hclosed : ∀ F : ℂ → ℂ, ∑ i, (F (B i) - F (A i)) = 0) :
    ∃ N : Set ℂ, volume N = 0 ∧ ∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧
      ∀ᶠ z in 𝓝 s, ∑ i, segC φ ρ (A i) (B i) z + g z = 0 := by
  have hsub : ball P r' ⊆ ball P r := ball_subset_ball hr'r.le
  have hAD : ∀ i, ArcData (segφ φ (A i) (B i)) (segρ ρ (A i) (B i)) 0 1 p := fun i =>
    D.arcData (hsub (hA i)) (hsub (hB i))
  have hfin : ∀ i, (excSet (segφ φ (A i) (B i)) 0 1 p).Finite := fun i =>
    D.excSet_finite hreg (hsub (hA i)) (hsub (hB i))
  set N : Set ℂ := ⋃ i, (excSet (segφ φ (A i) (B i)) 0 1 p ∪ arc (segφ φ (A i) (B i)) 0 1)
    with hN
  have hNnull : volume N = 0 :=
    measure_iUnion_null fun i => measure_union_null ((hfin i).measure_zero volume) (hAD i).volume_arc
  refine ⟨N, hNnull, fun s₁ hs₁ => ?_⟩
  have hs₁' : ∀ i, s₁ ∉ excSet (segφ φ (A i) (B i)) 0 1 p ∧ s₁ ∉ arc (segφ φ (A i) (B i)) 0 1 :=
    fun i => ⟨fun h => hs₁ (mem_iUnion.2 ⟨i, Or.inl h⟩), fun h => hs₁ (mem_iUnion.2 ⟨i, Or.inr h⟩)⟩
  -- a far point
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall P r').exists_bound_of_continuousOn
    (D.anφ.continuousOn.mono (closedBall_subset_ball hr'r))
  have hEfin : (⋃ i, excSet (segφ φ (A i) (B i)) 0 1 p).Finite := Set.finite_iUnion hfin
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hEfin.isBounded
  set s₀ : ℂ := ((max B₀ R₁ + 1 : ℝ) : ℂ) with hs₀
  have hs₀n : ‖s₀‖ = max B₀ R₁ + 1 := by
    rw [hs₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ P (mem_closedBall_self hr'.le))
    have := le_max_left B₀ R₁
    linarith
  have himg : ∀ s, B₀ < ‖s‖ → ∀ x ∈ ball P r', φ x ≠ s := fun s hs x hx e => by
    have := hB₀ x (ball_subset_closedBall hx)
    rw [e] at this
    linarith
  have h0E : ∀ i, s₀ ∉ excSet (segφ φ (A i) (B i)) 0 1 p := fun i h => by
    have := hR₁ s₀ (mem_iUnion.2 ⟨i, h⟩)
    have := le_max_right B₀ R₁
    linarith
  have h0a : ∀ i, s₀ ∉ arc (segφ φ (A i) (B i)) 0 1 := fun i h => by
    obtain ⟨x, hx, e⟩ := arc_subset (hA i) (hB i) h
    exact himg s₀ (by rw [hs₀n]; have := le_max_left B₀ R₁; linarith) x hx e
  have hz : ∀ᶠ s in 𝓝 s₀, ∑ i, cau (segφ φ (A i) (B i)) (segρ ρ (A i) (B i)) 0 1 s = 0 := by
    have hlt : ∀ᶠ s in 𝓝 s₀, B₀ < ‖s‖ :=
      continuousAt_const.eventually_lt continuous_norm.continuousAt (by
        rw [hs₀n]; have := le_max_left B₀ R₁; linarith)
    filter_upwards [hlt] with s hs
    obtain ⟨F, hF⟩ := (D.mono hr' hr'r.le).exists_primitive (himg s hs)
    have : ∀ i, cau (segφ φ (A i) (B i)) (segρ ρ (A i) (B i)) 0 1 s = F (B i) - F (A i) :=
      fun i => hF _ (hA i) _ (hB i)
    simp only [this]
    exact hclosed F
  exact algZ_of_sum_cau_eq_zero Finset.univ (fun i _ => hAD i) (fun i _ => hfin i)
    (fun i _ => h0E i) (fun i _ => h0a i) (fun i _ => (hs₁' i).1) (fun i _ => (hs₁' i).2) hz

end DiscData

end SemialgMoments.OneVar

end
end
