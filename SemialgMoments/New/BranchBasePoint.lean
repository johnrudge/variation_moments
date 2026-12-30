module

public import SemialgMoments.New.BranchClaimOneVar
public import SemialgMoments.Monodromy.General
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The branch space claim does not depend on the base point or on the choice of the singular set

`ClaimAt S t₀ Y` (`New/BranchClaimStatement.lean`) is stated for a singular set `S` and a base
point `t₀`.  This file proves the two invariance statements that the statement file mentions
without proof, and deduces that `ClaimFor` follows from `ClaimAt` at a single base point.

## General position

* `exists_path_near_avoiding` — a path with end points off a finite set `T` can be moved, by
  less than any `δ > 0` and with the same end points, to a path avoiding `T`.  (Weierstrass
  approximation, then a generic perturbation `c · s(1-s)`; the bad `c` form a set of Hausdorff
  dimension `≤ 1`.)
* `PCont.exists_avoiding` — hence (stability of continuation, `IsContinuation.exists_stable`) a
  continuation along a path can be realised along a path avoiding any given finite set.

## (i) Enlarging the singular set

* `branches_enlarge`, `isInv_enlarge` — for `S ⊆ S'`, `S'` finite, `t₀ ∉ S'`: the branches and
  the invariant subspaces for `S` and `S'` are the same.
* `ClaimAt.enlarge`, `claimAt_enlarge_iff` — `ClaimAt S t₀ Y → ClaimAt S' t₀ Y`, and the converse
  when `Y` continues along the loops avoiding `S`.

## (ii) Transport along a path

* `PCont η g h` — continuation along a path `η` from `a` to `b` (`Cont` is the case of loops).
* `transportEquiv` — for a path `η` avoiding `S` and `Y` continuable at `a` with continuation
  `Y₁` along `η`: the linear isomorphism `V_a(Y) ≃ V_b(Y₁)` by continuation along `η`;
  `transport_loopAct` — it intertwines `η δ η⁻¹` with `δ`.
* `ClaimAt.transport` — **`ClaimAt S a Y → ClaimAt S b Y₁`.**

## (iii) One base point suffices

* `claimForDisc_of_claimAt` — if the series converges on the disc of radius `r`, `S` is finite
  and `ClaimAt S t₀ (germ of the sum)` holds at one point `t₀ ∉ S` of the disc, then
  `ClaimForDisc M` (hence `ClaimFor M`) holds, with the same `r` and `S`.
* `claimFor_iff_exists_claimAt` — `ClaimFor M` is equivalent to `ClaimAt` at one real base point.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace

/-! ### General position -/

/-- **General position.**  A path whose end points are not in the finite set `T` can be moved by
less than `δ`, keeping the end points, to a path avoiding `T`. -/
theorem exists_path_near_avoiding {x y : ℂ} (γ : Path x y) {T : Set ℂ} (hT : T.Finite)
    (hx : x ∉ T) (hy : y ∉ T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : Path x y, (∀ t, dist (γ' t) (γ t) < δ) ∧ ∀ t, γ' t ∉ T := by
  set ε : ℝ := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hc : Continuous γ.extend := γ.continuous_extend
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => (γ.extend s).re)
    (Complex.continuous_re.comp hc).continuousOn ε hε0
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => (γ.extend s).im)
    (Complex.continuous_im.comp hc).continuousOn ε hε0
  have hpd : ∀ p : Polynomial ℝ, ContDiff ℝ 1 fun s : ℝ => ((p.eval s : ℝ) : ℂ) := by
    intro p
    have h1 : ContDiff ℝ 1 fun s : ℝ => p.eval s := by
      simpa using p.contDiff_aeval (𝕜 := ℝ) 1
    exact Complex.ofRealCLM.contDiff.comp h1
  set q : ℝ → ℂ := fun s => ((p₁.eval s : ℝ) : ℂ) + ((p₂.eval s : ℝ) : ℂ) * Complex.I with hq
  have hqd : ContDiff ℝ 1 q := (hpd p₁).add ((hpd p₂).mul contDiff_const)
  have hqn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖q s - γ.extend s‖ < 2 * ε := by
    intro s hs
    have h1 := hp₁ s hs
    have h2 := hp₂ s hs
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (q s - γ.extend s).re = p₁.eval s - (γ.extend s).re := by simp [hq]
    have e2 : (q s - γ.extend s).im = p₂.eval s - (γ.extend s).im := by simp [hq]
    rw [e1, e2]
    linarith
  set Q : ℝ → ℂ := fun s => q s + ((1 - s : ℝ) : ℂ) * (x - q 0) + ((s : ℝ) : ℂ) * (y - q 1)
    with hQ
  have hlin : ContDiff ℝ 1 fun s : ℝ => ((s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff
  have hlin' : ContDiff ℝ 1 fun s : ℝ => ((1 - s : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
  have hQd : ContDiff ℝ 1 Q :=
    (hqd.add (hlin'.mul contDiff_const)).add (hlin.mul contDiff_const)
  have hQ0 : Q 0 = x := by simp [hQ]
  have hQ1 : Q 1 = y := by simp [hQ]
  have hx0 : ‖x - q 0‖ < 2 * ε := by
    have := hqn 0 (by simp)
    rwa [γ.extend_zero, ← norm_neg, neg_sub] at this
  have hy1 : ‖y - q 1‖ < 2 * ε := by
    have := hqn 1 (by simp)
    rwa [γ.extend_one, ← norm_neg, neg_sub] at this
  have hQn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Q s - γ.extend s‖ < 6 * ε := by
    intro s hs
    have e : Q s - γ.extend s = (q s - γ.extend s) + ((1 - s : ℝ) : ℂ) * (x - q 0) +
        ((s : ℝ) : ℂ) * (y - q 1) := by
      simp only [hQ]; ring
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    have h1 : ‖((1 - s : ℝ) : ℂ) * (x - q 0)‖ ≤ ‖x - q 0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
    have h2 : ‖((s : ℝ) : ℂ) * (y - q 1)‖ ≤ ‖y - q 1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [hqn s hs]
  -- the bad perturbations
  set Fa : ℂ → ℝ → ℂ := fun a s => ((s * (1 - s))⁻¹ : ℝ) • (a - Q s) with hFa
  have hFd : ∀ a, ContDiffOn ℝ 1 (Fa a) (Set.Ioo 0 1) := by
    intro a
    have h1 : ContDiffOn ℝ 1 (fun s : ℝ => (s * (1 - s))⁻¹) (Set.Ioo 0 1) :=
      ContDiffOn.inv (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
        fun s hs => (mul_pos hs.1 (by linarith [hs.2])).ne'
    exact h1.smul (contDiff_const.sub hQd).contDiffOn
  set Bad : Set ℂ := ⋃ a ∈ T, Fa a '' Set.Ioo 0 1 with hBad
  have hdim : dimH Bad < Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, hBad, dimH_bUnion hT.countable]
    refine lt_of_le_of_lt (iSup₂_le fun a _ => ?_) (by norm_num : (1 : ENNReal) < (2 : ℕ))
    calc dimH (Fa a '' Set.Ioo 0 1) ≤ dimH (Set.Ioo (0 : ℝ) 1) :=
          ((hFd a).differentiableOn one_ne_zero).dimH_image_le
      _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ
  obtain ⟨c, hcB, hcε⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    Metric.isOpen_ball ⟨(0 : ℂ), Metric.mem_ball_self hε0⟩
  have hcn : ‖c‖ < ε := by simpa using hcε
  let g : I → ℂ := fun t => Q t + c * (((t : ℝ) * (1 - t) : ℝ) : ℂ)
  have hg : Continuous g :=
    (hQd.continuous.comp continuous_subtype_val).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  refine ⟨⟨⟨g, hg⟩, by simp [g, hQ0], by simp [g, hQ1]⟩, fun t => ?_, fun t ha => ?_⟩
  · change dist (g t) (γ t) < δ
    rw [dist_eq_norm, ← γ.extend_apply t.2]
    have e : g t - γ.extend t = (Q t - γ.extend t) + c * (((t : ℝ) * (1 - t) : ℝ) : ℂ) := by
      simp only [g]; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 := hQn t t.2
    have h2 : ‖c * (((t : ℝ) * (1 - t) : ℝ) : ℂ)‖ ≤ ‖c‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have := t.2.1; have := t.2.2
      rw [abs_le]; constructor <;> nlinarith
    rw [hε] at *
    linarith
  · change g t ∈ T at ha
    by_cases h0 : (t : ℝ) = 0
    · apply hx
      have : g t = x := by simp [g, h0, hQ0]
      rwa [this] at ha
    by_cases h1 : (t : ℝ) = 1
    · apply hy
      have : g t = y := by simp [g, h1, hQ1]
      rwa [this] at ha
    have ht : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
    apply hcB
    rw [hBad]
    simp only [Set.mem_iUnion]
    refine ⟨g t, ha, (t : ℝ), ht, ?_⟩
    have hne : (((t : ℝ) * (1 - t) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos ht.1 (by linarith [ht.2])).ne'
    simp only [hFa, g, Complex.real_smul, Complex.ofReal_inv]
    field_simp
    ring

/-! ### Continuation along paths -/

/-- The germ `g` at `a` has an analytic continuation along the path `γ` from `a` to `b`, ending
with the germ `h` at `b`.  For loops this is `Cont`. -/
def PCont {a b : ℂ} (γ : Path a b) (g : GermAt a) (h : GermAt b) : Prop :=
  ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ ((F 0 : ℂ → ℂ) : GermAt a) = g ∧
    ((F 1 : ℂ → ℂ) : GermAt b) = h

theorem cont_iff_pCont {t₀ : ℂ} {γ : Path t₀ t₀} {g h : GermAt t₀} : Cont γ g h ↔ PCont γ g h :=
  Iff.rfl

section PCont

variable {a b c : ℂ}

theorem PCont.unique {γ : Path a b} {g : GermAt a} {h h' : GermAt b} (H : PCont γ g h)
    (H' : PCont γ g h') : h = h' := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  obtain ⟨F', hF', h0, rfl⟩ := H'
  have h0' : F 0 =ᶠ[𝓝 (γ 0)] F' 0 := by
    rw [γ.source]; exact (Germ.coe_eq.1 h0).symm
  have := hF.eventuallyEq γ.continuous hF' h0' 1
  rw [γ.target] at this
  exact Germ.coe_eq.2 this

theorem PCont.add {γ : Path a b} {g g' : GermAt a} {h h' : GermAt b} (H : PCont γ g h)
    (H' : PCont γ g' h') : PCont γ (g + g') (h + h') := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  obtain ⟨F', hF', rfl, rfl⟩ := H'
  exact ⟨_, hF.add hF', rfl, rfl⟩

theorem PCont.smul {γ : Path a b} {g : GermAt a} {h : GermAt b} (z : ℂ) (H : PCont γ g h) :
    PCont γ (z • g) (z • h) := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  exact ⟨_, hF.const_smul z, rfl, rfl⟩

theorem PCont.zero (γ : Path a b) : PCont γ (0 : GermAt a) (0 : GermAt b) :=
  ⟨fun _ _ => 0, isContinuation_const fun _ => analyticAt_const, rfl, rfl⟩

/-- A function holomorphic along the path continues to itself. -/
theorem PCont.of_analytic (γ : Path a b) {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f (γ t)) :
    PCont γ (f : GermAt a) (f : GermAt b) :=
  ⟨fun _ => f, isContinuation_const hf, rfl, rfl⟩

/-- Continuation along the reversed path. -/
theorem PCont.symm {γ : Path a b} {g : GermAt a} {h : GermAt b} (H : PCont γ g h) :
    PCont γ.symm h g := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  have h1 : IsContinuation γ.symm (F ∘ unitInterval.symm) := hF.comp unitInterval.continuous_symm
  exact ⟨_, h1, by simp, by simp⟩

theorem PCont.of_symm {γ : Path a b} {g : GermAt a} {h : GermAt b} (H : PCont γ.symm h g) :
    PCont γ g h := by
  have := H.symm
  rwa [Path.symm_symm] at this

theorem path_trans_halfL (γ : Path a b) (δ : Path b c) (t : I) :
    (γ.trans δ) (halfL t) = γ t := by
  have hle : ((halfL t : I) : ℝ) ≤ 1 / 2 := by have := t.2.2; simp only [halfL]; linarith
  rw [Path.trans_apply]
  split_ifs
  congr 1
  ext
  simp [halfL]
  ring

theorem path_trans_halfR (γ : Path a b) (δ : Path b c) (t : I) :
    (γ.trans δ) (halfR t) = δ t := by
  rw [Path.trans_apply]
  split_ifs with h
  · have h0 : (t : ℝ) = 0 := by
      have := t.2.1; simp only [halfR] at h; linarith
    have ht : t = 0 := Subtype.ext h0
    subst ht
    have : (⟨2 * ((halfR 0 : I) : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨(halfR 0).2.1, h⟩⟩ : I)
        = 1 := by
      ext; simp [halfR]
    rw [this, γ.target, δ.source]
  · congr 1
    ext
    simp [halfR]
    ring

/-- A continuation along a concatenation of paths splits. -/
theorem PCont.split {γ : Path a b} {δ : Path b c} {g : GermAt a} {k : GermAt c}
    (H : PCont (γ.trans δ) g k) : ∃ h, PCont γ g h ∧ PCont δ h k := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  have h1 := hF.comp continuous_halfL
  have h2 := hF.comp continuous_halfR
  have e1 : ((γ.trans δ : I → ℂ) ∘ halfL) = γ := funext (path_trans_halfL γ δ)
  have e2 : ((γ.trans δ : I → ℂ) ∘ halfR) = δ := funext (path_trans_halfR γ δ)
  rw [e1] at h1
  rw [e2] at h2
  have a0 : halfL 0 = 0 := by ext; simp [halfL]
  have a1 : halfL 1 = halfR 0 := by ext; simp [halfL, halfR]
  have a2 : halfR 1 = 1 := by ext; simp [halfR]
  refine ⟨((F (halfL 1) : ℂ → ℂ) : GermAt b), ⟨_, h1, ?_, rfl⟩, ⟨_, h2, ?_, ?_⟩⟩
  · simp [a0]
  · simp [a1]
  · simp [a2]

/-- A continuation along `α · β · γ` splits in three. -/
theorem PCont.split₃ {d : ℂ} {α : Path a b} {β : Path b c} {γ : Path c d} {g : GermAt a}
    {k : GermAt d} (H : PCont (α.trans (β.trans γ)) g k) :
    ∃ h₁ h₂, PCont α g h₁ ∧ PCont β h₁ h₂ ∧ PCont γ h₂ k := by
  obtain ⟨h₁, H1, H2⟩ := H.split
  obtain ⟨h₂, H3, H4⟩ := H2.split
  exact ⟨h₁, h₂, H1, H3, H4⟩

/-- **A continuation can be realised along a path avoiding a given finite set.** -/
theorem PCont.exists_avoiding {γ : Path a b} {g : GermAt a} {h : GermAt b} (H : PCont γ g h)
    {T : Set ℂ} (hT : T.Finite) (ha : a ∉ T) (hb : b ∉ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' : Path a b, (∀ t, γ' t ∉ T) ∧ (∀ t, dist (γ' t) (γ t) < ε) ∧ PCont γ' g h := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  obtain ⟨δ, hδ, hstab⟩ := hF.exists_stable γ.continuous
  obtain ⟨γ', hγ', hav⟩ := exists_path_near_avoiding γ hT ha hb (lt_min hδ hε)
  obtain ⟨G, hG, hfix⟩ := hstab γ' fun t => (hγ' t).trans_le (min_le_left _ _)
  refine ⟨γ', hav, fun t => (hγ' t).trans_le (min_le_right _ _), G, hG, ?_, ?_⟩
  · have := hfix 0 (by rw [γ'.source, γ.source])
    rw [γ.source] at this
    exact Germ.coe_eq.2 this
  · have := hfix 1 (by rw [γ'.target, γ.target])
    rw [γ.target] at this
    exact Germ.coe_eq.2 this

end PCont

/-! ### (i) Enlarging the singular set -/

section Enlarge

variable {S S' : Set ℂ} {t₀ : ℂ} {Y : GermAt t₀}

/-- A loop avoiding the larger set avoids the smaller one. -/
def Loop.restrict (hSS' : S ⊆ S') (γ : Loop S' t₀) : Loop S t₀ := ⟨γ.1, fun t h => γ.2 t (hSS' h)⟩

theorem Cont.exists_loop_avoiding {γ : Path t₀ t₀} {g h : GermAt t₀} (H : Cont γ g h)
    (hfin : S'.Finite) (h0 : t₀ ∉ S') : ∃ γ' : Loop S' t₀, Cont γ'.1 g h := by
  obtain ⟨γ', hav, -, H'⟩ := PCont.exists_avoiding (cont_iff_pCont.1 H) hfin h0 h0 one_pos
  exact ⟨⟨γ', hav⟩, H'⟩

/-- Enlarging the singular set to a finite set does not change the branches. -/
theorem branches_enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S') (Y : GermAt t₀) :
    branches S' t₀ Y = branches S t₀ Y := by
  ext b
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.restrict hSS', hγ⟩
  · rintro ⟨γ, hγ⟩
    exact hγ.exists_loop_avoiding hfin h0

theorem branchSpace_enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S') (Y : GermAt t₀) :
    branchSpace S' t₀ Y = branchSpace S t₀ Y := by
  rw [branchSpace, branchSpace, branches_enlarge hSS' hfin h0]

theorem diffSpace_enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S') (Y : GermAt t₀) :
    diffSpace S' t₀ Y = diffSpace S t₀ Y := by
  rw [diffSpace, diffSpace, branches_enlarge hSS' hfin h0]

/-- Enlarging the singular set to a finite set does not change the invariant subspaces. -/
theorem isInv_enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S')
    (U : Submodule ℂ (GermAt t₀)) : IsInv S' t₀ U ↔ IsInv S t₀ U := by
  constructor
  · intro H γ g h hg hγ
    obtain ⟨γ', hγ'⟩ := hγ.exists_loop_avoiding hfin h0
    exact H γ' g h hg hγ'
  · intro H γ g h hg hγ
    exact H (γ.restrict hSS') g h hg hγ

theorem Continuable.enlarge (hSS' : S ⊆ S') (hc : Continuable S t₀ Y) : Continuable S' t₀ Y :=
  fun γ => hc (γ.restrict hSS')

/-- **(i) Invariance under enlarging the singular set.**  If the claim holds for `S`, it holds
for every finite `S' ⊇ S` not containing the base point. -/
theorem ClaimAt.enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S')
    (H : ClaimAt S t₀ Y) : ClaimAt S' t₀ Y := by
  have eV := branchSpace_enlarge hSS' hfin h0 Y
  have eW := diffSpace_enlarge hSS' hfin h0 Y
  refine ⟨H.continuable.enlarge hSS', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eV]; exact H.finite
  · rw [eW]; exact (isInv_enlarge hSS' hfin h0 _).2 H.diff_inv
  · rw [eV, eW]; exact H.diff_lt
  · intro U hU hUinv hUne
    rw [eV] at hU hUne
    rw [eW]
    exact H.maximal U hU ((isInv_enlarge hSS' hfin h0 U).1 hUinv) hUne
  · rw [eV, eW]; exact H.rank_quot
  · intro γ g h hg hγ
    rw [eV] at hg
    rw [eW]
    exact H.trivial_quot (γ.restrict hSS') g h hg hγ

/-- The converse of `ClaimAt.enlarge`, when `Y` continues along the loops avoiding `S`. -/
theorem ClaimAt.of_enlarge (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S')
    (hc : Continuable S t₀ Y) (H : ClaimAt S' t₀ Y) : ClaimAt S t₀ Y := by
  have eV := branchSpace_enlarge hSS' hfin h0 Y
  have eW := diffSpace_enlarge hSS' hfin h0 Y
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eV]; exact H.finite
  · rw [← eW]; exact (isInv_enlarge hSS' hfin h0 _).1 H.diff_inv
  · rw [← eV, ← eW]; exact H.diff_lt
  · intro U hU hUinv hUne
    rw [← eV] at hU hUne
    rw [← eW]
    exact H.maximal U hU ((isInv_enlarge hSS' hfin h0 U).2 hUinv) hUne
  · rw [← eV, ← eW]; exact H.rank_quot
  · intro γ g h hg hγ
    rw [← eV] at hg
    rw [← eW]
    obtain ⟨γ', hγ'⟩ := hγ.exists_loop_avoiding hfin h0
    exact H.trivial_quot γ' g h hg hγ'

theorem claimAt_enlarge_iff (hSS' : S ⊆ S') (hfin : S'.Finite) (h0 : t₀ ∉ S')
    (hc : Continuable S t₀ Y) : ClaimAt S' t₀ Y ↔ ClaimAt S t₀ Y :=
  ⟨ClaimAt.of_enlarge hSS' hfin h0 hc, ClaimAt.enlarge hSS' hfin h0⟩

end Enlarge

/-! ### (ii) Transport along a path -/

/-- Transfer of `TrivialCosocle` along a linear isomorphism matching the two families of
operators. -/
theorem trivialCosocle_of_equiv {k : Type*} [Field k] {V V' : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup V'] [Module k V'] {G G' : Type*} [Monoid G] [Monoid G']
    (ρ : G →* Module.End k V) (ρ' : G' →* Module.End k V') (e : V ≃ₗ[k] V') (Y : V)
    (h1 : ∀ g, ∃ g', ∀ v, e (ρ g v) = ρ' g' (e v))
    (h2 : ∀ g', ∃ g, ∀ v, e (ρ g v) = ρ' g' (e v))
    (H : TrivialCosocle ρ Y) : TrivialCosocle ρ' (e Y) := by
  intro M' hM' hM'top hmax
  have hM : IsInvariant ρ (M'.comap e.toLinearMap) := by
    intro g v hv
    obtain ⟨g', hg'⟩ := h1 g
    change e (ρ g v) ∈ M'
    rw [hg']
    exact hM' g' _ hv
  have hMtop : M'.comap e.toLinearMap ≠ ⊤ := by
    intro h
    apply hM'top
    rw [eq_top_iff]
    intro v' _
    have : e.symm v' ∈ M'.comap e.toLinearMap := h ▸ mem_top
    simpa using this
  have hmaxM : ∀ U : Submodule k V, IsInvariant ρ U → M'.comap e.toLinearMap ≤ U →
      U = M'.comap e.toLinearMap ∨ U = ⊤ := by
    intro U hU hle
    have hU' : IsInvariant ρ' (U.map e.toLinearMap) := by
      rintro g' _ ⟨u, hu, rfl⟩
      obtain ⟨g, hg⟩ := h2 g'
      exact ⟨ρ g u, hU g u hu, hg u⟩
    have hle' : M' ≤ U.map e.toLinearMap := by
      intro v' hv'
      refine ⟨e.symm v', hle ?_, by simp⟩
      change e (e.symm v') ∈ M'
      simpa using hv'
    rcases hmax _ hU' hle' with h | h
    · left
      refine le_antisymm (fun u hu => ?_) hle
      change e u ∈ M'
      rw [← h]
      exact ⟨u, hu, rfl⟩
    · right
      rw [eq_top_iff]
      intro u _
      have : e u ∈ U.map e.toLinearMap := h ▸ mem_top
      obtain ⟨u', hu', he⟩ := this
      have : u' = u := e.injective he
      rwa [← this]
  have key := H _ hM hMtop hmaxM
  rw [branchDiff, span_le]
  rintro _ ⟨g', rfl⟩
  obtain ⟨g, hg⟩ := h2 g'
  have h3 : ρ g Y - Y ∈ M'.comap e.toLinearMap := key (sub_mem_branchDiff ρ Y g)
  have h4 : e (ρ g Y - Y) ∈ M' := h3
  rwa [map_sub, hg] at h4

section Transport

variable {S : Set ℂ} {a b : ℂ} {Y : GermAt a} {Y₁ : GermAt b}

/-- The loop `η · δ · η⁻¹` at `a`, for a loop `δ` at `b` and a path `η` from `a` to `b`. -/
def conjLoop (η : Path a b) (hη : ∀ t, η t ∉ S) (δ : Loop S b) : Loop S a :=
  ⟨η.trans (δ.1.trans η.symm), fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact hη _
    · rw [Path.trans_apply]
      split_ifs
      · exact δ.2 _
      · exact hη _⟩

theorem symm_avoid {η : Path a b} (hη : ∀ t, η t ∉ S) : ∀ t, η.symm t ∉ S := fun _ => hη _

/-- Continuability is transported along a path. -/
theorem Continuable.transport (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) : Continuable S b Y₁ := by
  intro δ
  obtain ⟨m, hm⟩ := hc (conjLoop η hη δ)
  obtain ⟨h₁, h₂, H1, H2, -⟩ := PCont.split₃ (cont_iff_pCont.1 hm)
  rw [H1.unique hY] at H2
  exact ⟨h₂, H2⟩

/-- A branch at `a` continues along `η` to a branch at `b`. -/
theorem exists_transport_branch (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) {v : GermAt a} (hv : v ∈ branches S a Y) :
    ∃ k ∈ branches S b Y₁, PCont η v k := by
  obtain ⟨γ, hγ⟩ := hv
  have ha : a ∉ S := by have := hη 0; rwa [η.source] at this
  -- continue `Y` along `γ · η · η⁻¹`
  obtain ⟨m, hm⟩ := hc (γ.trans (conjLoop η hη (constLoop (S := S) (by
    have := hη 1; rwa [η.target] at this))))
  obtain ⟨v', H1, H2⟩ := PCont.split (cont_iff_pCont.1 hm)
  rw [H1.unique hγ] at H2
  obtain ⟨k, -, H3, -, -⟩ := PCont.split₃ H2
  -- `k` is the branch of `Y₁` along `η⁻¹ · γ · η`
  have hc₁ := hc.transport η hη hY
  obtain ⟨k', hk'⟩ := hc₁ (conjLoop η.symm (symm_avoid hη) γ)
  obtain ⟨y, v'', H4, H5, H6⟩ := PCont.split₃ (cont_iff_pCont.1 hk')
  rw [H4.unique hY.symm] at H5
  rw [H5.unique hγ] at H6
  rw [Path.symm_symm] at H6
  have hkk : k' = k := H6.unique H3
  exact ⟨k, ⟨_, hkk ▸ hk'⟩, H3⟩

/-- Every element of `V_a(Y)` continues along `η` into `V_b(Y₁)`. -/
theorem exists_transport_mem (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) {v : GermAt a} (hv : v ∈ branchSpace S a Y) :
    ∃ k ∈ branchSpace S b Y₁, PCont η v k := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, hk'⟩ := exists_transport_branch η hη hc hY hx
    exact ⟨k, subset_span hk, hk'⟩
  | zero => exact ⟨0, zero_mem _, PCont.zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk, hk'⟩ := hx
    obtain ⟨l, hl, hl'⟩ := hy
    exact ⟨k + l, add_mem hk hl, hk'.add hl'⟩
  | smul z x _ hx =>
    obtain ⟨k, hk, hk'⟩ := hx
    exact ⟨z • k, smul_mem _ z hk, hk'.smul z⟩

/-- **Transport of the branch space along a path**, by analytic continuation. -/
def transportLin (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) : branchSpace S a Y →ₗ[ℂ] branchSpace S b Y₁ where
  toFun v := ⟨(exists_transport_mem η hη hc hY v.2).choose,
    (exists_transport_mem η hη hc hY v.2).choose_spec.1⟩
  map_add' v w := by
    apply Subtype.ext
    exact (exists_transport_mem η hη hc hY (v + w).2).choose_spec.2.unique
      ((exists_transport_mem η hη hc hY v.2).choose_spec.2.add
        (exists_transport_mem η hη hc hY w.2).choose_spec.2)
  map_smul' z v := by
    apply Subtype.ext
    exact (exists_transport_mem η hη hc hY (z • v).2).choose_spec.2.unique
      ((exists_transport_mem η hη hc hY v.2).choose_spec.2.smul z)

theorem pCont_transportLin (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) (v : branchSpace S a Y) :
    PCont η (v : GermAt a) (transportLin η hη hc hY v : GermAt b) :=
  (exists_transport_mem η hη hc hY v.2).choose_spec.2

theorem transportLin_eq (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) (v : branchSpace S a Y) {k : GermAt b} (H : PCont η (v : GermAt a) k) :
    (transportLin η hη hc hY v : GermAt b) = k :=
  (pCont_transportLin η hη hc hY v).unique H

/-- **Transport intertwines the loop actions**: continuation along `η δ η⁻¹` at `a` corresponds
to continuation along `δ` at `b`. -/
theorem transport_loopAct (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) (hc₁ : Continuable S b Y₁) (δ : Loop S b) (v : branchSpace S a Y) :
    transportLin η hη hc hY (loopAct hc (conjLoop η hη δ) v) =
      loopAct hc₁ δ (transportLin η hη hc hY v) := by
  apply Subtype.ext
  obtain ⟨h₁, h₂, H1, H2, H3⟩ :=
    PCont.split₃ (cont_iff_pCont.1 (cont_loopAct hc (conjLoop η hη δ) v))
  rw [← transportLin_eq η hη hc hY v H1] at H2
  rw [loopAct_eq hc₁ δ _ H2]
  exact transportLin_eq η hη hc hY _ H3.of_symm

/-- **The branch spaces at the two ends of a path are isomorphic**, by continuation. -/
def transportEquiv (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) : branchSpace S a Y ≃ₗ[ℂ] branchSpace S b Y₁ :=
  LinearEquiv.ofLinearMap (transportLin η hη hc hY)
    (transportLin η.symm (symm_avoid hη) (hc.transport η hη hY) hY.symm)
    (by
      ext w
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      exact transportLin_eq η hη hc hY _ (pCont_transportLin η.symm _ _ hY.symm w).of_symm)
    (by
      ext v
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      exact transportLin_eq η.symm _ _ hY.symm _ (pCont_transportLin η hη hc hY v).symm)

theorem transportEquiv_apply (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) (v : branchSpace S a Y) :
    transportEquiv η hη hc hY v = transportLin η hη hc hY v := rfl

theorem transportEquiv_symm_apply (η : Path a b) (hη : ∀ t, η t ∉ S) (hc : Continuable S a Y)
    (hY : PCont η Y Y₁) (w : branchSpace S b Y₁) :
    (transportEquiv η hη hc hY).symm w =
      transportLin η.symm (symm_avoid hη) (hc.transport η hη hY) hY.symm w := rfl

/-- A germ satisfying the claim is not zero. -/
theorem ClaimAt.ne_zero {t₀ : ℂ} {Y : GermAt t₀} (H : ClaimAt S t₀ Y) : Y ≠ 0 := by
  rintro rfl
  have hV : branchSpace S t₀ (0 : GermAt t₀) = ⊥ := by
    rw [branchSpace, span_eq_bot]
    rintro b ⟨γ, hγ⟩
    exact hγ.unique (Cont.zero _)
  have := H.diff_lt
  rw [hV] at this
  exact not_lt_bot this

/-- **(ii) Transport of the claim along a path.**  Let `η` be a path from `a` to `b` avoiding
`S`, and let `Y₁` be the continuation of `Y` along `η`.  If the claim holds for `Y` at `a`, it
holds for `Y₁` at `b`. -/
theorem ClaimAt.transport (η : Path a b) (hη : ∀ t, η t ∉ S) (hY : PCont η Y Y₁)
    (H : ClaimAt S a Y) : ClaimAt S b Y₁ := by
  have ha : a ∉ S := by have := hη 0; rwa [η.source] at this
  have hb : b ∉ S := by have := hη 1; rwa [η.target] at this
  have hc := H.continuable
  have hc₁ := hc.transport η hη hY
  have hne := H.ne_zero
  have hne₁ : Y₁ ≠ 0 := by
    rintro rfl
    exact hne (hY.symm.unique (PCont.zero _))
  have hfin := H.finite
  set e := transportEquiv η hη hc hY with he
  have hfin₁ : Module.Finite ℂ (branchSpace S b Y₁) := Module.Finite.equiv e
  have hT := (claimAt_iff_trivialCosocle ha hc hne).1 H
  have hbase : e (baseVec ha hc) = baseVec hb hc₁ :=
    Subtype.ext (transportLin_eq η hη hc hY _ hY)
  -- generators at `b` correspond to conjugated loops at `a`
  have hgen2 : ∀ (δ : Loop S b) (v : branchSpace S a Y),
      e (loopAct hc (conjLoop η hη δ) v) = loopAct hc₁ δ (e v) := fun δ v =>
    transport_loopAct η hη hc hY hc₁ δ v
  -- generators at `a` correspond to conjugated loops at `b`
  have hgen1 : ∀ (γ : Loop S a) (v : branchSpace S a Y),
      e (loopAct hc γ v) = loopAct hc₁ (conjLoop η.symm (symm_avoid hη) γ) (e v) := by
    intro γ v
    have h := transport_loopAct η.symm (symm_avoid hη) hc₁ hY.symm hc γ (e v)
    have h' : e.symm (loopAct hc₁ (conjLoop η.symm (symm_avoid hη) γ) (e v)) =
        loopAct hc γ (e.symm (e v)) := h
    rw [e.symm_apply_apply] at h'
    rw [← h', e.apply_symm_apply]
  have h1 : ∀ w : FreeMonoid (Loop S a), ∃ w' : FreeMonoid (Loop S b),
      ∀ v, e (loopRep hc w v) = loopRep hc₁ w' (e v) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => exact ⟨1, fun v => by simp⟩
    | of_mul γ w ih =>
      obtain ⟨w', hw'⟩ := ih
      refine ⟨FreeMonoid.of (conjLoop η.symm (symm_avoid hη) γ) * w', fun v => ?_⟩
      rw [map_mul, map_mul, loopRep_of, loopRep_of, Module.End.mul_apply, Module.End.mul_apply,
        hgen1, hw']
  have h2 : ∀ w' : FreeMonoid (Loop S b), ∃ w : FreeMonoid (Loop S a),
      ∀ v, e (loopRep hc w v) = loopRep hc₁ w' (e v) := by
    intro w'
    induction w' using FreeMonoid.inductionOn' with
    | one => exact ⟨1, fun v => by simp⟩
    | of_mul δ w' ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨FreeMonoid.of (conjLoop η hη δ) * w, fun v => ?_⟩
      rw [map_mul, map_mul, loopRep_of, loopRep_of, Module.End.mul_apply, Module.End.mul_apply,
        hgen2, hw]
  have hT₁ := trivialCosocle_of_equiv (loopRep hc) (loopRep hc₁) e (baseVec ha hc) h1 h2 hT
  rw [hbase] at hT₁
  exact claimAt_of_trivialCosocle hb hc₁ hne₁ hT₁

end Transport

/-! ### (iii) One base point suffices -/

/-- Two points of the disc off a finite set are joined by a path in the disc avoiding the set. -/
theorem exists_path_in_ball_avoiding {r : ℝ} {S : Set ℂ} (hS : S.Finite) {t₀ t₁ : ℂ}
    (h0 : ‖t₀‖ < r) (h1 : ‖t₁‖ < r) (h0S : t₀ ∉ S) (h1S : t₁ ∉ S) :
    ∃ η : Path t₀ t₁, (∀ t, η t ∉ S) ∧ ∀ t, ‖η t‖ < r := by
  have hj : JoinedIn (Metric.ball (0 : ℂ) r) t₀ t₁ :=
    ((convex_ball (0 : ℂ) r).isPathConnected ⟨t₀, mem_ball_zero_iff.2 h0⟩).joinedIn _
      (mem_ball_zero_iff.2 h0) _ (mem_ball_zero_iff.2 h1)
  set γ := hj.somePath with hγ
  have hmem : ∀ t, ‖γ t‖ < r := fun t => mem_ball_zero_iff.1 (hj.somePath_mem t)
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := I))
    (continuous_norm.comp γ.continuous).continuousOn
  have hδ : 0 < r - ‖γ s‖ := by linarith [hmem s]
  obtain ⟨η, hη, hav⟩ := exists_path_near_avoiding γ hS h0S h1S hδ
  refine ⟨η, hav, fun t => ?_⟩
  have h2 : ‖γ t‖ ≤ ‖γ s‖ := hs (Set.mem_univ t)
  have h3 := hη t
  rw [dist_eq_norm] at h3
  have h4 : ‖η t‖ ≤ ‖γ t‖ + ‖η t - γ t‖ := by
    have := norm_add_le (γ t) (η t - γ t)
    rwa [add_sub_cancel] at this
  linarith

/-- **(iii) One base point suffices.**  If the series converges on the disc of radius `r`, `S` is
finite, and the claim holds for the germ of the sum at one point `t₀ ∉ S` of the disc, then it
holds at every point of the disc off `S`. -/
theorem claimForDisc_of_claimAt {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) {S : Set ℂ} (hS : S.Finite)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ S)
    (H : ClaimAt S t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀)) : ClaimForDisc M := by
  refine ⟨r, hr, hs, S, hS, fun t₁ ht₁ h1 => ?_⟩
  obtain ⟨η, hav, hball⟩ := exists_path_in_ball_avoiding hS ht₀ ht₁ h0 h1
  refine H.transport η hav (PCont.of_analytic η fun t => ?_)
  exact analyticOnNhd_seriesSum_disc hr hs _ (mem_ball_zero_iff.2 (hball t))

theorem claimFor_of_claimAt {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) {S : Set ℂ} (hS : S.Finite)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ S)
    (H : ClaimAt S t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀)) : ClaimFor M :=
  (claimForDisc_of_claimAt hr hs hS ht₀ h0 H).claimFor

/-- The same with the singular set enlarged first: the claim at one base point for `S` gives
`ClaimForDisc` with any finite `S' ⊇ S` as singular set. -/
theorem claimForDisc_of_claimAt_enlarge {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) {S S' : Set ℂ} (hSS' : S ⊆ S')
    (hS' : S'.Finite) {t₀ : ℂ} (ht₀ : ‖t₀‖ < r) (h0 : t₀ ∉ S')
    (H : ClaimAt S t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀)) : ClaimForDisc M :=
  claimForDisc_of_claimAt hr hs hS' ht₀ h0 (H.enlarge hSS' hS' h0)

/-- **`ClaimFor` is `ClaimAt` at one real base point.** -/
theorem claimFor_iff_exists_claimAt (M : ℕ → ℂ) :
    ClaimFor M ↔ ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) ∧
      ∃ S : Set ℂ, S.Finite ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < r ∧ (t₀ : ℂ) ∉ S ∧
        ClaimAt S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  constructor
  · rintro ⟨r, hr, hs, S, hS, H⟩
    have hfin : (Complex.ofReal ⁻¹' S).Finite := hS.preimage Complex.ofReal_injective.injOn
    obtain ⟨t₀, ht₀, ht₀S⟩ := ((Set.Ioo_infinite hr).sdiff hfin).nonempty
    exact ⟨r, hr, hs, S, hS, t₀, ht₀.1, ht₀.2, ht₀S, H t₀ ht₀.1 ht₀.2 ht₀S⟩
  · rintro ⟨r, hr, hs, S, hS, t₀, h0, h1, h0S, H⟩
    refine claimFor_of_claimAt hr hs hS ?_ h0S H
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]

/-- `ClaimFor` and `ClaimForDisc` are equivalent. -/
theorem claimFor_iff_claimForDisc (M : ℕ → ℂ) : ClaimFor M ↔ ClaimForDisc M := by
  refine ⟨fun h => ?_, ClaimForDisc.claimFor⟩
  obtain ⟨r, hr, hs, S, hS, t₀, h0, h1, h0S, H⟩ := (claimFor_iff_exists_claimAt M).1 h
  refine claimForDisc_of_claimAt hr hs hS ?_ h0S H
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.exists_path_near_avoiding
#print axioms SemialgMoments.BranchClaim.ClaimAt.enlarge
#print axioms SemialgMoments.BranchClaim.ClaimAt.transport
#print axioms SemialgMoments.BranchClaim.claimForDisc_of_claimAt
#print axioms SemialgMoments.BranchClaim.claimFor_iff_exists_claimAt
