module

public import SemialgMoments.Shifts.SlitMain
public import SemialgMoments.ThmE.Analytic.ComplexData

/-!
# Invariants of lassos are rational

`fixedN_lasso`: an element of the Nilsson field `FN` (base point `t₀` in general position with
respect to `S`) which is fixed by the lassos around every point of `S` — a segment from `t₀` to a
point `y` near `s`, a loop around `s` in a small disc, and the segment back — is rational.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval
open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic

namespace SemialgMoments.Shifts

variable {S : Set ℂ} {t₀ : ℂ}

/-- The lasso: a segment, a loop and the segment back. -/
def lasso (t₀ : ℂ) {y : ℂ} (lp : Path y y) : Path t₀ t₀ :=
  (seg t₀ y).trans (lp.trans (seg t₀ y).symm)

/-- `γ` is a lasso around `s` inside the disc `B(s, r)`. -/
def LassoAt (S : Set ℂ) (t₀ s : ℂ) (r : ℝ) (γ : Loop S t₀) : Prop :=
  ∃ y ∈ Dom S t₀ ∩ ball s r, ∃ lp : Path y y, (∀ t, lp t ∈ ball s r ∧ lp t ≠ s) ∧
    γ.1 = lasso t₀ lp

theorem LassoAt.mono {s : ℂ} {r r' : ℝ} (h : r' ≤ r) {γ : Loop S t₀} (hγ : LassoAt S t₀ s r' γ) :
    LassoAt S t₀ s r γ := by
  obtain ⟨y, ⟨hyD, hyb⟩, lp, hlp, he⟩ := hγ
  exact ⟨y, ⟨hyD, ball_subset_ball h hyb⟩, lp, fun t => ⟨ball_subset_ball h (hlp t).1,
    (hlp t).2⟩, he⟩

/-- Small discs about a point of a finite set avoid the other points. -/
theorem exists_ball_avoid (hS : S.Finite) (s : ℂ) : ∃ r > 0, ∀ z ∈ ball s r, z ∈ S → z = s := by
  have ho : IsOpen (S \ {s})ᶜ := (hS.sdiff).isClosed.isOpen_compl
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho s (by simp)
  refine ⟨r, hr, fun z hz hzS => ?_⟩
  by_contra hne
  exact hb hz ⟨hzS, hne⟩

/-- A lasso in a disc avoiding the other points is a loop. -/
theorem lasso_avoid (hg : Generic S t₀) {s : ℂ} {r : ℝ} (hr : ∀ z ∈ ball s r, z ∈ S → z = s)
    {y : ℂ} (hy : y ∈ Dom S t₀) {lp : Path y y} (hlp : ∀ t, lp t ∈ ball s r ∧ lp t ≠ s) (t : I) :
    lasso t₀ lp t ∉ S := by
  have hseg : ∀ t, seg t₀ y t ∈ Dom S t₀ := star_seg_mem (starConvex_dom hg) hy
  have : ∀ t, lasso t₀ lp t ∈ {z | z ∉ S} := by
    refine trans_mem (fun t => not_mem_of_mem_dom (hseg t))
      (trans_mem (fun t h => (hlp t).2 (hr _ (hlp t).1 h)) fun t => not_mem_of_mem_dom (hseg _))
  exact this t

/-- **Lemma invariants(1) for lassos.** -/
theorem fixedN_lasso (hS : S.Finite) (hg : Generic S t₀) (x : FN (t₀ := t₀) hS)
    (hx : ∀ s ∈ S, ∃ r > 0, ∀ γ : Loop S t₀, LassoAt S t₀ s r γ → FreeGroup.of γ • x = x) :
    x ∈ KN hS := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (NR t₀ hS)) x
  simp only at hx ⊢
  have hb : (b : NR t₀ hS) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbO : ((b : NR t₀ hS) : O S t₀) ≠ 0 := fun h => hb (Subtype.ext h)
  -- a fixed lasso gives the identity of continuations
  have hfix : ∀ γ : Loop S t₀, FreeGroup.of γ • IsLocalization.mk' (FN (t₀ := t₀) hS) a b =
      IsLocalization.mk' (FN (t₀ := t₀) hS) a b →
      ThmE.Analytic.contMap γ (a : O S t₀) * (b : NR t₀ hS) =
        (a : O S t₀) * ThmE.Analytic.contMap γ ((b : NR t₀ hS) : O S t₀) := by
    intro γ h
    have hb' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) b ≠ 0 := by
      rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb
    have hb'' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (contEquivN hS γ b) ≠ 0 := by
      rw [ne_eq, IsFractionRing.to_map_eq_zero_iff, map_eq_zero_iff _ (contEquivN hS γ).injective]
      exact hb
    rw [smul_of, IsFractionRing.mk'_eq_div, map_div₀, contFieldN_algebraMap,
      contFieldN_algebraMap, div_eq_div_iff hb'' hb', ← map_mul, ← map_mul] at h
    have h' := IsFractionRing.injective (NR t₀ hS) (FN (t₀ := t₀) hS) h
    have h'' := congrArg Subtype.val h'
    simp only [Subring.coe_mul] at h''
    exact h''
  have hcross : CrossHyp (a : O S t₀) ((b : NR t₀ hS) : O S t₀) := by
    refine crossHyp_of_local hS hg hbO fun s hs => ?_
    obtain ⟨r₁, hr₁, hl⟩ := hx s hs
    obtain ⟨r₂, hr₂, hav⟩ := exists_ball_avoid hS s
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy lp hlp => ?_⟩
    have hr₂' : ∀ z ∈ ball s (min r₁ r₂), z ∈ S → z = s := fun z hz =>
      hav z (ball_subset_ball (min_le_right _ _) hz)
    set γ : Loop S t₀ := ⟨lasso t₀ lp, lasso_avoid hg hr₂' hy.1 hlp⟩
    have hγ : LassoAt S t₀ s r₁ γ :=
      LassoAt.mono (min_le_left _ _) ⟨y, hy, lp, hlp, rfl⟩
    have e := hfix γ (hl γ hγ)
    intro A B hA hB hA0 hB0
    have e1 := rep_contMap_of γ (a : O S t₀) hA hA0
    have e2 := rep_contMap_of γ ((b : NR t₀ hS) : O S t₀) hB hB0
    have e3 : rep (ThmE.Analytic.contMap γ (a : O S t₀) * ((b : NR t₀ hS) : O S t₀)) =ᶠ[𝓝 t₀]
        rep ((a : O S t₀) * ThmE.Analytic.contMap γ ((b : NR t₀ hS) : O S t₀)) := by rw [e]
    filter_upwards [e1, e2, e3, rep_mul (ThmE.Analytic.contMap γ (a : O S t₀)) ((b : NR t₀ hS) : O S t₀),
      rep_mul (a : O S t₀) (ThmE.Analytic.contMap γ ((b : NR t₀ hS) : O S t₀))] with z h1 h2 h3 h4 h5
    simp only [Pi.mul_apply] at h4 h5 ⊢
    rw [← h1, ← h2, ← h4, ← h5, h3]
  obtain ⟨P, Q, hQ, hPQ⟩ := invariants_coreX hS hg.1 hcross hbO (fun p hp => a.2.1 p hp)
    (fun p hp => b.1.2.1 p hp) a.2.2 b.1.2.2
  have hPQ' : polyN hS Q * a = polyN hS P * (b : NR t₀ hS) := Subtype.ext hPQ
  have hQ' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS Q) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact fun h => polyO_ne_zero hQ (congrArg Subtype.val h)
  have hb' : algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) b ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hb
  have : IsLocalization.mk' (FN (t₀ := t₀) hS) a b =
      algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS P) /
        algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) (polyN hS Q) := by
    rw [IsFractionRing.mk'_eq_div, div_eq_div_iff hb' hQ', ← map_mul, ← map_mul, mul_comm,
      hPQ', mul_comm]
  rw [this]
  exact div_mem (Subfield.subset_closure ⟨P, rfl⟩) (Subfield.subset_closure ⟨Q, rfl⟩)

end SemialgMoments.Shifts

end
