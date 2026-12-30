module

public import SemialgMoments.Families.CHCover

/-!
# Normalised cubical homology over `ℤ`, VI: pairs

For `A ⊆ X`, relative cycles have boundary in `A` modulo degenerate chains (`relCyc`), and
relative boundaries are boundaries plus chains in `A` plus degenerate chains (`relBnd`).

* **`fgRel_of_fg`**: if the homology of `X` (degree `n`) and of `A` (degree `n - 1`) is finitely
  generated, so is the relative homology of `(X, A)` in degree `n`.
* **`fgRel_of_mvFinite`**: for `X` and `A` of Mayer–Vietoris finite type.
-/

@[expose] public section
noncomputable section

open Set
open scoped Classical
open OAI.NumberTheory.Transcendence.Betti

namespace SemialgMoments.CubHom

variable {X : Type*} [TopologicalSpace X]

/-- Chains supported in `A`. -/
def chA (A : Set X) (q : ℕ) : Submodule ℤ (Ch q X) := LinearMap.range (push (incl A))

variable (X) in
/-- Relative cycles. -/
def relCyc (A : Set X) : (q : ℕ) → Submodule ℤ (Ch q X)
  | 0 => ⊤
  | q + 1 => (chA A q ⊔ Dg q X).comap bd

/-- Relative boundaries. -/
def relBnd (A : Set X) (q : ℕ) : Submodule ℤ (Ch q X) := bnd q X ⊔ chA A q

/-- Finitely generated relative homology. -/
def FGRel (A : Set X) (q : ℕ) : Prop :=
  ∃ s : Finset (Ch q X), (↑s ⊆ (relCyc X A q : Set (Ch q X))) ∧
    relCyc X A q ≤ Submodule.span ℤ ↑s ⊔ relBnd A q

theorem cyc_le_relCyc (A : Set X) (q : ℕ) : cyc X q ≤ relCyc X A q := by
  cases q with
  | zero => exact le_top
  | succ q => exact fun z hz => Submodule.mem_sup_right hz

/-- **Relative finite generation.** -/
theorem fgRel_of_fg (A : Set X) {n : ℕ} (hX : FG (n + 1) X) (hA : FG n ↥A) : FGRel A (n + 1) := by
  obtain ⟨SX, hSX', hSX⟩ := hX
  obtain ⟨SA, -, hSA⟩ := hA
  set M₀ : Set (Ch n ↥A) :=
    {w | w ∈ cyc ↥A n ∧ ∃ z : Ch (n + 1) X, bd z - push (incl A) w ∈ Dg n X}
  obtain ⟨T, hTM, hT⟩ := fg_select (B := bnd n ↥A) (S := SA) (M₀ := M₀) (fun w hw => hSA hw.1)
  have hlift : ∀ τ ∈ T, ∃ z : Ch (n + 1) X, bd z - push (incl A) τ ∈ Dg n X :=
    fun τ hτ => (hTM hτ).2
  choose! zτ hzτ using hlift
  have hzτrel : ∀ τ ∈ T, zτ τ ∈ relCyc X A (n + 1) := fun τ hτ => by
    show bd (zτ τ) ∈ chA A n ⊔ Dg n X
    have : bd (zτ τ) = push (incl A) τ + (bd (zτ τ) - push (incl A) τ) := by abel
    rw [this]; exact Submodule.add_mem_sup ⟨τ, rfl⟩ (hzτ τ hτ)
  refine ⟨SX ∪ T.image zτ, ?_, fun z hz => ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact cyc_le_relCyc A _ (hSX' h)
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h; exact hzτrel τ hτ
  obtain ⟨_, ⟨w, rfl⟩, δ, hδ, hzw⟩ := Submodule.mem_sup.1 (show bd z ∈ chA A n ⊔ Dg n X from hz)
  have hwc : w ∈ cyc ↥A n := by
    rw [← push_mem_cyc_iff (incl_injective A)]
    cases n with
    | zero => trivial
    | succ n =>
      show bd (push (incl A) w) ∈ Dg n X
      have : push (incl A) w = bd z - δ := by rw [← hzw]; abel
      rw [this, map_sub, bd_bd, zero_sub]; exact Submodule.neg_mem _ (bd_Dg hδ)
  have hwM : w ∈ M₀ := ⟨hwc, z, by rw [← hzw, add_sub_cancel_left]; exact hδ⟩
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT hwM)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  obtain ⟨_, ⟨f, rfl⟩, g, hg, hfg⟩ := Submodule.mem_sup.1 hβ
  set z' := z - ∑ τ ∈ T, r τ • zτ τ - push (incl A) f
  have hz'c : z' ∈ cyc X (n + 1) := by
    show bd z' ∈ Dg n X
    have e : bd z' = δ - ∑ τ ∈ T, r τ • (bd (zτ τ) - push (incl A) τ) + push (incl A) g := by
      have h1 : push (incl A) w = ∑ τ ∈ T, r τ • push (incl A) τ + push (incl A) (bd f) +
          push (incl A) g := by
        rw [← hyβ, ← hr, ← hfg]; simp only [map_add, map_sum, map_smul]; abel
      have h2 : bd z = push (incl A) w + δ := hzw.symm
      simp only [z', map_sub, map_sum, map_smul, h2, h1, push_bd, smul_sub,
        Finset.sum_sub_distrib]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hδ (Submodule.sum_mem _ fun τ hτ =>
      Submodule.smul_mem _ _ (hzτ τ hτ))) (push_Dg _ hg)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hSX hz'c)
  have hz : z = (u + ∑ τ ∈ T, r τ • zτ τ) + (v + push (incl A) f) := by
    rw [add_add_add_comm, huv]; simp only [z']; abel
  rw [hz]
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem_sup hv ⟨f, rfl⟩)
  refine Submodule.add_mem _ (Submodule.span_mono (fun x hx => ?_) hu)
    (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ))

theorem fgRel_zero (A : Set X) (hX : FG 0 X) : FGRel A 0 := by
  obtain ⟨SX, -, hSX⟩ := hX
  exact ⟨SX, fun _ _ => trivial, fun z _ => sup_le_sup_left (le_sup_left : bnd 0 X ≤ relBnd A 0) _ (hSX trivial)⟩

/-- **Finite generation of relative homology for pairs of finite type.** -/
theorem fgRel_of_mvFinite {X : Type} [TopologicalSpace X] (A : Set X) (hX : MVFinite X)
    (hA : MVFinite ↥A) (q : ℕ) : FGRel A q := by
  cases q with
  | zero => exact fgRel_zero A (fg_of_mvFinite hX 0)
  | succ n => exact fgRel_of_fg A (fg_of_mvFinite hX (n + 1)) (fg_of_mvFinite hA n)

end SemialgMoments.CubHom
