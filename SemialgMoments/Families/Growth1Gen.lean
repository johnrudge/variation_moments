module

public import SemialgMoments.Families.ExpReduceR

/-!
# Lemma growth (1) without a continuity hypothesis: the reduction

`expHypCK_holds` proves Lemma growth (1) for presentations whose germ is continuous on some
`(0,ρ)`. Here we only need continuity off a finite set: `ECont P` says that `P` is continuous at
every point of some `(0,κ)` outside a finite set. This class is closed under finite sums and under
changes on finite sets, and an `ECont` germ is continuous on some `(0,ρ)`.

* `ECont.continuousOn`: `ECont P → ∃ ρ > 0, ContinuousOn P (Ioo 0 ρ)`.
* `growth_one_of_eCont`: hence Lemma growth (1).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SemialgMoments.Growth1Gen

open SemialgMoments.ArithVar

/-- Continuous at every point of some `(0,κ)` outside a finite set. -/
def ECont (g : ℝ → ℂ) : Prop :=
  ∃ κ > 0, ∃ E : Set ℝ, E.Finite ∧ ∀ r ∈ Ioo 0 κ, r ∉ E → ContinuousAt g r

namespace ECont

theorem zero : ECont fun _ => 0 :=
  ⟨1, one_pos, ∅, finite_empty, fun _ _ _ => continuousAt_const⟩

theorem of_continuousOn {g : ℝ → ℂ} {κ : ℝ} (hκ : 0 < κ) (h : ContinuousOn g (Ioo 0 κ)) :
    ECont g :=
  ⟨κ, hκ, ∅, finite_empty, fun r hr _ => h.continuousAt (Ioo_mem_nhds hr.1 hr.2)⟩

theorem add {f g : ℝ → ℂ} (hf : ECont f) (hg : ECont g) : ECont (f + g) := by
  obtain ⟨κ, hκ, E, hE, h⟩ := hf
  obtain ⟨κ', hκ', E', hE', h'⟩ := hg
  refine ⟨min κ κ', lt_min hκ hκ', E ∪ E', hE.union hE', fun r hr hrE => ?_⟩
  have hr1 : r ∈ Ioo 0 κ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hr2 : r ∈ Ioo 0 κ' := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  exact (h r hr1 fun e => hrE (Or.inl e)).add (h' r hr2 fun e => hrE (Or.inr e))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i ∈ s, ECont (f i)) :
    ECont fun r => ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

/-- A finite set does not accumulate. -/
theorem eventually_notMem {E : Set ℝ} (hE : E.Finite) {r : ℝ} (hr : r ∉ E) :
    ∀ᶠ x in 𝓝 r, x ∉ E :=
  hE.isClosed.isOpen_compl.mem_nhds hr

/-- Changes on a finite set. -/
theorem congr {f g : ℝ → ℂ} (hf : ECont f) {κ : ℝ} (hκ : 0 < κ) {E : Set ℝ} (hE : E.Finite)
    (h : ∀ r ∈ Ioo 0 κ, r ∉ E → f r = g r) : ECont g := by
  obtain ⟨κ', hκ', E', hE', h'⟩ := hf
  refine ⟨min κ κ', lt_min hκ hκ', E ∪ E', hE.union hE', fun r hr hrE => ?_⟩
  have hr1 : r ∈ Ioo 0 κ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hr2 : r ∈ Ioo 0 κ' := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  refine (h' r hr2 fun e => hrE (Or.inr e)).congr ?_
  filter_upwards [Ioo_mem_nhds hr1.1 hr1.2, eventually_notMem hE fun e => hrE (Or.inl e)]
    with x hx hxE
  exact h x hx hxE

/-- **An `ECont` germ is continuous near `0+`.** -/
theorem continuousOn {P : ℝ → ℂ} (h : ECont P) : ∃ ρ > 0, ContinuousOn P (Ioo 0 ρ) := by
  classical
  obtain ⟨κ, hκ, E, hE, hP⟩ := h
  set Bp : Finset ℝ := hE.toFinset.filter (fun x => 0 < x)
  set ρ : ℝ := if hB : Bp.Nonempty then min κ (Bp.min' hB) else κ
  have hρ : 0 < ρ := by
    simp only [ρ]
    split_ifs with hB
    · exact lt_min hκ ((Finset.mem_filter.1 (Bp.min'_mem hB)).2)
    · exact hκ
  have hρκ : ρ ≤ κ := by simp only [ρ]; split_ifs <;> simp
  have hfree : ∀ r ∈ Ioo 0 ρ, r ∉ E := by
    intro r hr hrE
    have hpos : r ∈ Bp := Finset.mem_filter.2 ⟨hE.mem_toFinset.2 hrE, hr.1⟩
    have hne : Bp.Nonempty := ⟨r, hpos⟩
    have : ρ ≤ r := by
      simp only [ρ, hne, dite_true]
      exact (min_le_right _ _).trans (Bp.min'_le r hpos)
    linarith [hr.2]
  exact ⟨ρ, hρ, fun r hr => (hP r ⟨hr.1, hr.2.trans_le hρκ⟩ (hfree r hr)).continuousWithinAt⟩

end ECont

/-- **Lemma growth (1)** for a presentation whose germ is `ECont`. -/
theorem growth_one_of_eCont {k : Set ℝ} {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRepK k q K P) (hE : ECont P) : NilGerm P :=
  ExpReduceR.expHypCK_holds k q K P hK hE.continuousOn

end SemialgMoments.Growth1Gen

end
