module

public import SemialgMoments.ThmE.Analytic.Single
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# The single-valued ratio of a monodromy-fixed quotient

For `a, b ∈ O S t₀` with `b ≠ 0` and `γ(a) b = a γ(b)` for all loops, `ratio a b z` is
`A(z)/B(z)` for continuations `(A, B)` of `(a, b)` along any path to `z` with `B(z) ≠ 0`
(`ratio_eq`). It is meromorphic at every point of `ℂ ∖ S` (`ratio_meromorphicAt`) when `S`
is countable and closed.
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval Metric
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- A pair of continuations of `(a, b)` along a path from `t₀` to `z`. -/
structure Br (a b : O S t₀) (z : ℂ) where
  δ : Path t₀ z
  hδ : ∀ t, δ t ∉ S
  A : I → ℂ → ℂ
  B : I → ℂ → ℂ
  hA : IsContinuation δ A
  hB : IsContinuation δ B
  hA0 : A 0 =ᶠ[𝓝 t₀] rep a
  hB0 : B 0 =ᶠ[𝓝 t₀] rep b

/-- The ratio function. -/
def ratio (a b : O S t₀) (z : ℂ) : ℂ :=
  if h : ∃ β : Br a b z, β.B 1 z ≠ 0 then h.choose.A 1 z / h.choose.B 1 z else 0

theorem Br.cross {a b : O S t₀} (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b)
    {z : ℂ} (β β' : Br a b z) : β.A 1 * β'.B 1 =ᶠ[𝓝 z] β'.A 1 * β.B 1 :=
  cross_eq a b hfix β.δ β'.δ β.hδ β'.hδ β.hA β.hB β'.hA β'.hB β.hA0 β.hB0 β'.hA0 β'.hB0

theorem ratio_eq {a b : O S t₀} (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b)
    {z : ℂ} (β : Br a b z) (hβ : β.B 1 z ≠ 0) : ratio a b z = β.A 1 z / β.B 1 z := by
  have h : ∃ β : Br a b z, β.B 1 z ≠ 0 := ⟨β, hβ⟩
  rw [ratio, dite_eq_left h]
  have hc := (Br.cross hfix h.choose β).eq_of_nhds
  simp only [Pi.mul_apply] at hc
  rw [div_eq_div_iff h.choose_spec hβ]
  linear_combination hc

/-- Continuations of a nonzero germ do not vanish identically near the end point. -/
theorem Br.B_ne {a b : O S t₀} (hb : b ≠ 0) {z : ℂ} (β : Br a b z) :
    ¬ β.B 1 =ᶠ[𝓝 z] 0 := by
  intro h
  have h' := β.hB.eq_zero_of_end β.δ.continuous (by simpa [β.δ.target] using h)
  rw [β.δ.source] at h'
  apply hb
  rw [eq_mk b]
  have h0 : rep b =ᶠ[𝓝 t₀] (0 : ℂ → ℂ) := β.hB0.symm.trans h'
  have : Analytic.mk (rep_cont b) = Analytic.mk (Cont.entire (S := S) (t₀ := t₀) (differentiable_const (0 : ℂ))) :=
    mk_eq_mk _ _ h0
  rw [this]
  rfl

/-- Extension of a branch along a short segment. -/
def Br.ext {a b : O S t₀} {z y : ℂ} (β : Br a b z) (hs : ∀ t, seg z y t ∉ S)
    (hA : ∀ t, AnalyticAt ℂ (β.A 1) (seg z y t)) (hB : ∀ t, AnalyticAt ℂ (β.B 1) (seg z y t)) :
    Br a b y where
  δ := β.δ.trans (seg z y)
  hδ := by
    intro t; rw [Path.trans_apply]; split_ifs
    · exact β.hδ _
    · exact hs _
  A := transFam β.A (fun _ => β.A 1)
  B := transFam β.B (fun _ => β.B 1)
  hA := β.hA.trans' (isContinuation_const hA) EventuallyEq.rfl
  hB := β.hB.trans' (isContinuation_const hB) EventuallyEq.rfl
  hA0 := by rw [transFam_zero]; exact β.hA0
  hB0 := by rw [transFam_zero]; exact β.hB0

theorem Br.ext_A {a b : O S t₀} {z y : ℂ} (β : Br a b z) (hs) (hA) (hB) :
    (β.ext (y := y) hs hA hB).A 1 = β.A 1 := by
  simp [Br.ext, transFam_one]

theorem Br.ext_B {a b : O S t₀} {z y : ℂ} (β : Br a b z) (hs) (hA) (hB) :
    (β.ext (y := y) hs hA hB).B 1 = β.B 1 := by
  simp [Br.ext, transFam_one]

/-- Near `z`, the ratio is `A/B` for any branch at `z`. -/
theorem ratio_local {a b : O S t₀} (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b)
    (hb : b ≠ 0) (hS : IsClosed S) {z : ℂ} (β : Br a b z) :
    ratio a b =ᶠ[𝓝[≠] z] fun y => β.A 1 y / β.B 1 y := by
  have hzS : z ∉ S := by simpa [β.δ.target] using β.hδ 1
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  obtain ⟨r₁, hr₁, hA⟩ := hAz.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hB⟩ := hBz.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hS'⟩ := Metric.isOpen_iff.1 hS.isOpen_compl z hzS
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hne : ∀ᶠ y in 𝓝[≠] z, β.B 1 y ≠ 0 :=
    (hBz.eventually_eq_zero_or_eventually_ne_zero).resolve_left (Br.B_ne hb β)
  have hball : ∀ᶠ y in 𝓝[≠] z, y ∈ ball z r :=
    nhdsWithin_le_nhds (ball_mem_nhds z hr)
  filter_upwards [hne, hball] with y hy hyb
  have hseg : ∀ t, seg z y t ∈ ball z r :=
    seg_mem (convex_ball z r) (mem_ball_self hr) hyb
  have hs : ∀ t, seg z y t ∉ S := fun t h =>
    hS' (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) (hseg t)) h
  have hA' : ∀ t, AnalyticAt ℂ (β.A 1) (seg z y t) := fun t =>
    hA _ (ball_subset_ball (min_le_left _ _) (hseg t))
  have hB' : ∀ t, AnalyticAt ℂ (β.B 1) (seg z y t) := fun t =>
    hB _ (ball_subset_ball (min_le_right _ _ |>.trans (min_le_left _ _)) (hseg t))
  have := ratio_eq hfix (β.ext hs hA' hB') (by rw [Br.ext_B]; exact hy)
  rw [this, Br.ext_A, Br.ext_B]

/-- Near `z`, the ratio is `A/B` for any branch at `z` with `B(z) ≠ 0`. -/
theorem ratio_local' {a b : O S t₀} (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b)
    (hb : b ≠ 0) (hS : IsClosed S) {z : ℂ} (β : Br a b z) (hβ : β.B 1 z ≠ 0) :
    ratio a b =ᶠ[𝓝 z] fun y => β.A 1 y / β.B 1 y := by
  have hzS : z ∉ S := by simpa [β.δ.target] using β.hδ 1
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  obtain ⟨r₁, hr₁, hA⟩ := hAz.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hB⟩ := hBz.exists_ball_analyticOnNhd
  obtain ⟨r₃, hr₃, hS'⟩ := Metric.isOpen_iff.1 hS.isOpen_compl z hzS
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hne : ∀ᶠ y in 𝓝 z, β.B 1 y ≠ 0 := hBz.continuousAt.eventually_ne hβ
  have hball : ∀ᶠ y in 𝓝 z, y ∈ ball z r := ball_mem_nhds z hr
  filter_upwards [hne, hball] with y hy hyb
  have hseg : ∀ t, seg z y t ∈ ball z r :=
    seg_mem (convex_ball z r) (mem_ball_self hr) hyb
  have hs : ∀ t, seg z y t ∉ S := fun t h =>
    hS' (ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) (hseg t)) h
  have hA' : ∀ t, AnalyticAt ℂ (β.A 1) (seg z y t) := fun t =>
    hA _ (ball_subset_ball (min_le_left _ _) (hseg t))
  have hB' : ∀ t, AnalyticAt ℂ (β.B 1) (seg z y t) := fun t =>
    hB _ (ball_subset_ball (min_le_right _ _ |>.trans (min_le_left _ _)) (hseg t))
  have := ratio_eq hfix (β.ext hs hA' hB') (by rw [Br.ext_B]; exact hy)
  rw [this, Br.ext_A, Br.ext_B]

theorem ratio_meromorphicAt_of_br {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) (hb : b ≠ 0) (hS : IsClosed S)
    {z : ℂ} (β : Br a b z) : MeromorphicAt (ratio a b) z := by
  have hAz : AnalyticAt ℂ (β.A 1) z := by simpa [β.δ.target] using β.hA.analyticAt 1
  have hBz : AnalyticAt ℂ (β.B 1) z := by simpa [β.δ.target] using β.hB.analyticAt 1
  exact (hAz.meromorphicAt.div hBz.meromorphicAt).congr (ratio_local hfix hb hS β).symm

/-- A branch exists at every point of `ℂ ∖ S` when `S` is countable. -/
theorem exists_br (a b : O S t₀) (hS : S.Countable) (ht₀ : t₀ ∉ S) {z : ℂ} (hz : z ∉ S) :
    Nonempty (Br a b z) := by
  have hpc := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ) (by
    rw [Complex.rank_real_complex]; norm_num) hS
  obtain ⟨δ, hδ⟩ := hpc.joinedIn t₀ ht₀ z hz
  obtain ⟨A, hA, hA0⟩ := (rep_cont a).2 z δ hδ
  obtain ⟨B, hB, hB0⟩ := (rep_cont b).2 z δ hδ
  exact ⟨⟨δ, hδ, A, B, hA, hB, hA0, hB0⟩⟩

theorem ratio_meromorphicAt {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) (hb : b ≠ 0) (hS : IsClosed S)
    (hSc : S.Countable) (ht₀ : t₀ ∉ S) {z : ℂ} (hz : z ∉ S) : MeromorphicAt (ratio a b) z :=
  ratio_meromorphicAt_of_br hfix hb hS (exists_br a b hSc ht₀ hz).some

/-- Near `t₀` the ratio is `rep a / rep b`. -/
theorem ratio_base {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) (hb : b ≠ 0) (hS : IsClosed S)
    (ht₀ : t₀ ∉ S) : ratio a b =ᶠ[𝓝[≠] t₀] fun y => rep a y / rep b y := by
  have ha := (rep_cont a).1
  have hb' := (rep_cont b).1
  let β : Br a b t₀ := ⟨Path.refl t₀, fun _ => ht₀, fun _ => rep a, fun _ => rep b,
    isContinuation_const fun _ => ha, isContinuation_const fun _ => hb', EventuallyEq.rfl,
    EventuallyEq.rfl⟩
  exact ratio_local hfix hb hS β

end SemialgMoments.ThmE.Analytic
