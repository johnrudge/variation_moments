module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Certificates of independence (Lemma invariants(3))

`exists_det_ne_zero`: if functions `f_i : X → F` are linearly independent over `F`, there are
points `x_j` with `det (f_i (x_j)) ≠ 0`.

`exists_cert_det`: if a group `Γ` acts on a field `F` with fixed field `K`, and `y_1, …, y_r` are
linearly independent over `K`, there are `γ_j ∈ Γ` with `det (γ_j y_i) ≠ 0`. This is
Lemma invariants(3) (with Artin's lemma from Mathlib in place of invariants(2)).
-/

@[expose] public section
noncomputable section

open Module

namespace SemialgMoments.ThmE.Analytic

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem span_eval_eq_top {X : Type*} (f : ι → X → F) (hf : LinearIndependent F f) :
    Submodule.span F (Set.range fun x : X => fun i => f i x) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  set c : ι → F := fun i => φ (Pi.single i 1)
  have hφa : ∀ a : ι → F, φ a = ∑ i, c i * a i := by
    intro a
    conv_lhs => rw [show a = ∑ i, a i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, c]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz : ∀ x : X, ∑ i, c i * f i x = 0 := by
    intro x
    rw [← hφa]
    have : φ (fun i => f i x) ∈ (Submodule.span F (Set.range fun x : X => fun i => f i x)).map φ :=
      ⟨_, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
    rw [hmap] at this
    exact this
  have hc : c = 0 := by
    have := (Fintype.linearIndependent_iff.1 hf) c (by
      funext x; simpa [Finset.sum_apply] using hz x)
    funext i; exact this i
  apply hφ
  apply LinearMap.ext
  intro a
  rw [hφa, hc]; simp

/-- **Points with a nonzero determinant.** -/
theorem exists_det_ne_zero {X : Type*} (f : ι → X → F) (hf : LinearIndependent F f) :
    ∃ x : ι → X, (Matrix.of fun j i => f i (x j)).det ≠ 0 := by
  set w : X → ι → F := fun x i => f i x
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent F (Set.range w)
  rw [span_eval_eq_top f hf] at hspan
  let B := Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have hcard : Fintype.card ι = Module.finrank F (ι → F) := by simp
  have : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = Fintype.card ι := by
    rw [hcard, Module.finrank_eq_card_basis B]
  obtain ⟨e⟩ : Nonempty (ι ≃ b) := ⟨(Fintype.equivOfCardEq hcb).symm⟩
  have hx : ∀ j, ∃ x, w x = (e j : ι → F) := fun j => hb (e j).2
  choose x hx using hx
  refine ⟨x, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun j i => f i (x j)).row := by
    have : (Matrix.of fun j i => f i (x j)).row = fun j => ((e j : b) : ι → F) := by
      funext j; exact hx j
    rw [this]
    exact hli.comp e e.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]

/-- **Lemma invariants(3)**: independence over the fixed field gives a nonzero determinant. -/
theorem exists_cert_det (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) ↔ x ∈ K)
    (y : ι → F) (hy : LinearIndependent K y) :
    ∃ g : ι → Γ, (Matrix.of fun j i => g j • y i).det ≠ 0 := by
  classical
  have hKfix : K = FixedPoints.subfield Γ F := by
    ext x; rw [← hK]; rfl
  subst hKfix
  have hinj : Function.Injective y := hy.injective
  have hs : LinearIndepOn (FixedPoints.subfield Γ F) id
      ((Finset.univ.image y : Finset F) : Set F) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (linearIndepOn_id_range_iff hinj).2 hy
  have h := FixedPoints.linearIndependent_smul_of_linearIndependent (G := Γ) (F := F) hs
  have h2 : LinearIndependent F (fun i => MulAction.toFun Γ F (y i)) := by
    have := LinearIndependent.comp h (fun i : ι => (⟨y i, by simp⟩ :
      ((Finset.univ.image y : Finset F) : Set F))) (fun i j hij => hinj (congrArg Subtype.val hij))
    exact this
  obtain ⟨g, hg⟩ := exists_det_ne_zero (fun i => MulAction.toFun Γ F (y i)) h2
  exact ⟨g, hg⟩

open Classical in
/-- The support size of a vector. -/
def suppCard {r : ℕ} (a : Fin r → F) : ℕ := (Finset.univ.filter fun i => a i ≠ 0).card

/-- **Lemma invariants(2)**, in the form used: a nonzero `Γ`-stable subspace of `F^r` contains a
nonzero vector with coordinates in the fixed field. -/
theorem exists_fixed_vector (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) ↔ x ∈ K)
    {r : ℕ} (M : Submodule F (Fin r → F)) (hM : ∀ γ : Γ, ∀ a ∈ M, (fun i => γ • a i) ∈ M)
    (hne : M ≠ ⊥) : ∃ a ∈ M, a ≠ 0 ∧ ∀ i, a i ∈ K := by
  classical
  have hex : ∃ n, ∃ a ∈ M, a ≠ 0 ∧ suppCard a = n := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, a, ha, ha0, rfl⟩
  obtain ⟨b, hb, hb0, hbmin⟩ := Nat.find_spec hex
  have hmin : ∀ a ∈ M, a ≠ 0 → Nat.find hex ≤ suppCard a := fun a ha ha0 =>
    Nat.find_min' hex ⟨a, ha, ha0, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, b i0 ≠ 0 := by
    by_contra h; push Not at h; exact hb0 (funext h)
  set c := (b i0)⁻¹ • b with hc
  have hcM : c ∈ M := M.smul_mem _ hb
  have hc1 : c i0 = 1 := by simp [c, inv_mul_cancel₀ hi0]
  have hcsupp : suppCard c = suppCard b := by
    unfold suppCard; congr 1; ext i
    simp [c, inv_ne_zero hi0]
  refine ⟨c, hcM, fun h => by simp [h] at hc1, fun i => (hK _).1 fun γ => ?_⟩
  -- `γ c - c` has smaller support
  set d : Fin r → F := fun j => γ • c j - c j
  have hdM : d ∈ M := M.sub_mem (hM γ c hcM) hcM
  have hd0 : d = 0 := by
    by_contra hd
    have h1 := hmin d hdM hd
    have hsub : (Finset.univ.filter fun j => d j ≠ 0) ⊂ (Finset.univ.filter fun j => c j ≠ 0) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i0, ?_, ?_⟩
      · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
        intro hj hcj; apply hj; rw [hcj, smul_zero, sub_zero]
      · simp [hc1]
      · simp [d, hc1]
    have := Finset.card_lt_card hsub
    unfold suppCard at h1 hcsupp hbmin
    omega
  have := congrFun hd0 i
  simpa [d, sub_eq_zero] using this

end SemialgMoments.ThmE.Analytic
