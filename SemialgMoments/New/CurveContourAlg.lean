module

public import SemialgMoments.New.CurveContourGlue

/-!
# The local system of integer combinations of branches of an algebraic function

For `p : ℂ[X][X]` and a constant `c` (in the applications `c = 2πi`), `AlgZ p c s g` says that
the germ of `g` at `s` is `c` times an integer combination of germs of continuous (hence
analytic) root functions of `p`, i.e. of branches of the algebraic function `p(s, w) = 0`.

* `AlgZ.exists_eq_sum`: the normal form.  On the disc of a `LocalBranches` structure, such a
  germ is `c * Σ_j n_j φ_j` with `n_j : ℤ` and `φ_j` the local branches.
* `algZ_sum`: conversely every such combination is in the system at every point of the disc.
* `germSystem_algZ`: `AlgZ p c` is a `GermSystem` on the regular locus `Regular p`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set Polynomial

namespace SemialgMoments.OneVar

open Monodromy

/-- The germ of `g` at `s` is `c` times an integer combination of germs of root functions of
`p`. -/
inductive AlgZ (p : ℂ[X][X]) (c : ℂ) (s : ℂ) : (ℂ → ℂ) → Prop
  | root (ψ : ℂ → ℂ) (hψ : ContinuousAt ψ s)
      (hroot : ∀ᶠ z in 𝓝 s, (spec p z).eval (ψ z) = 0) : AlgZ p c s fun z => c * ψ z
  | zero : AlgZ p c s fun _ => 0
  | add {g g' : ℂ → ℂ} : AlgZ p c s g → AlgZ p c s g' → AlgZ p c s fun z => g z + g' z
  | neg {g : ℂ → ℂ} : AlgZ p c s g → AlgZ p c s fun z => -g z
  | congr {g g' : ℂ → ℂ} : AlgZ p c s g → g =ᶠ[𝓝 s] g' → AlgZ p c s g'

variable {p : ℂ[X][X]} {c : ℂ}

theorem AlgZ.natMul {s : ℂ} {g : ℂ → ℂ} (h : AlgZ p c s g) (n : ℕ) :
    AlgZ p c s fun z => (n : ℂ) * g z := by
  induction n with
  | zero => exact AlgZ.zero.congr (Eventually.of_forall fun z => by simp)
  | succ n ih => exact (ih.add h).congr (Eventually.of_forall fun z => by push_cast; ring)

theorem AlgZ.intMul {s : ℂ} {g : ℂ → ℂ} (h : AlgZ p c s g) (n : ℤ) :
    AlgZ p c s fun z => (n : ℂ) * g z := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.natMul m
  · exact (h.natMul m).neg.congr (Eventually.of_forall fun z => by push_cast; ring)

theorem AlgZ.sum {s : ℂ} {ι : Type*} (T : Finset ι) {g : ι → ℂ → ℂ}
    (h : ∀ i ∈ T, AlgZ p c s (g i)) : AlgZ p c s fun z => ∑ i ∈ T, g i z := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using AlgZ.zero
  | insert a T ha ih =>
    refine ((h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Finset.sum_insert ha]

/-- Integer combinations of the local branches are in the system at every point of the disc. -/
theorem algZ_sum {z₀ : ℂ} (B : LocalBranches p z₀) (c : ℂ) (n : Fin p.natDegree → ℤ) {s : ℂ}
    (hs : s ∈ ball z₀ B.ε) : AlgZ p c s fun z => c * ∑ j, (n j : ℂ) * B.φ j z := by
  have h1 : ∀ j, AlgZ p c s fun z => c * B.φ j z := fun j =>
    AlgZ.root _ ((B.continuousOn j).continuousAt (isOpen_ball.mem_nhds hs))
      (mem_of_superset (isOpen_ball.mem_nhds hs) fun z hz => B.root z hz j)
  refine (AlgZ.sum Finset.univ fun j _ => (h1 j).intMul (n j)).congr
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Normal form.**  On the disc of a system of local branches, an element of the system is `c`
times an integer combination of the branches. -/
theorem AlgZ.exists_eq_sum {z₀ : ℂ} (B : LocalBranches p z₀) {s : ℂ} (hs : s ∈ ball z₀ B.ε)
    {g : ℂ → ℂ} (h : AlgZ p c s g) :
    ∃ n : Fin p.natDegree → ℤ, g =ᶠ[𝓝 s] fun z => c * ∑ j, (n j : ℂ) * B.φ j z := by
  induction h with
  | root ψ hψ hroot =>
    obtain ⟨j, hj⟩ := B.exists_eq hs hroot.self_of_nhds
    have := B.eventuallyEq_of_root hs hψ j hj hroot
    refine ⟨Pi.single j 1, this.mono fun z hz => ?_⟩
    simp only [hz, Pi.single_apply]
    simp
  | zero => exact ⟨0, Eventually.of_forall fun z => by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨n', hn'⟩ := ih'
    refine ⟨n + n', ?_⟩
    filter_upwards [hn, hn'] with z a b
    rw [a, b, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; push_cast; ring
  | neg _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨-n, hn.mono fun z a => ?_⟩
    dsimp only at a ⊢
    rw [a, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; push_cast; ring
  | congr _ e ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, e.symm.trans hn⟩

/-- `AlgZ p c` is a local system of groups of analytic germs on the regular locus. -/
theorem germSystem_algZ (p : ℂ[X][X]) (c : ℂ) : GermSystem (Regular p) (AlgZ p c) where
  congr := AlgZ.congr
  zero _ := AlgZ.zero
  add := AlgZ.add
  neg := AlgZ.neg
  loc s₀ hs₀ := by
    set B := localBranches hs₀
    refine ⟨B.ε, B.pos, fun s hs g hg => ?_⟩
    obtain ⟨n, hn⟩ := hg.exists_eq_sum B hs
    refine ⟨fun z => c * ∑ j, (n j : ℂ) * B.φ j z, ?_, hn.symm, fun s' hs' => algZ_sum B c n hs'⟩
    exact analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul (B.analytic j))

/-- An analytic root function of `p` gives an element of the system. -/
theorem AlgZ.of_root {s : ℂ} {ψ : ℂ → ℂ} (hψ : ContinuousAt ψ s)
    (hroot : ∀ᶠ z in 𝓝 s, (spec p z).eval (ψ z) = 0) (c : ℂ) : AlgZ p c s fun z => c * ψ z :=
  AlgZ.root ψ hψ hroot

end SemialgMoments.OneVar
