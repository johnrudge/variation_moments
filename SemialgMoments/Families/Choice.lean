module

public import SemialgMoments.Families.Monotone

/-!
# Definable choice

* `choice1`: for a semialgebraic family of subsets of `ℝ`, a semialgebraic choice of a point in
  each nonempty member. The chosen point is the least element of a finite set of candidates: the
  frontier points in the set, the midpoints of pairs of frontier points, the frontier points
  shifted by `± 1`, and `0`.
* `choice_fin`, `choice_fintype`: definable choice in `ι → ℝ`, coordinate by coordinate.
* `choice_complex`: definable choice in `ι → ℂ`, with semialgebraic real and imaginary parts.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem mem_frontier_iff_real {S : Set ℝ} {x : ℝ} :
    x ∈ frontier S ↔ ∀ ε > 0, (∃ y ∈ S, |y - x| < ε) ∧ (∃ y, y ∉ S ∧ |y - x| < ε) := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, Metric.mem_closure_iff,
    Metric.mem_closure_iff]
  constructor
  · rintro ⟨h1, h2⟩ ε hε
    obtain ⟨y, hy, hd⟩ := h1 ε hε
    obtain ⟨y', hy', hd'⟩ := h2 ε hε
    exact ⟨⟨y, hy, by rwa [abs_sub_comm, ← Real.dist_eq]⟩,
      ⟨y', hy', by rwa [abs_sub_comm, ← Real.dist_eq]⟩⟩
  · intro h
    exact ⟨fun ε hε => by
      obtain ⟨y, hy, hd⟩ := (h ε hε).1
      exact ⟨y, hy, by rwa [Real.dist_eq, abs_sub_comm]⟩, fun ε hε => by
      obtain ⟨y, hy, hd⟩ := (h ε hε).2
      exact ⟨y, hy, by rwa [Real.dist_eq, abs_sub_comm]⟩⟩

/-- The candidates. -/
def cand (S : Set ℝ) : Set ℝ :=
  {x | x ∈ S ∧ (x ∈ frontier S ∨ (∃ f ∈ frontier S, ∃ g ∈ frontier S, x = (f + g) / 2) ∨
    (∃ f ∈ frontier S, x = f + 1 ∨ x = f - 1) ∨ x = 0)}

theorem cand_finite {S : Set ℝ} (hS : (frontier S).Finite) : (cand S).Finite := by
  refine ((((hS.union (hS.image2 (fun f g => (f + g) / 2) hS)).union
    ((hS.image (· + 1)).union (hS.image (· - 1)))).union (finite_singleton 0))).subset ?_
  rintro x ⟨_, h | ⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, rfl | rfl⟩ | rfl⟩
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr ⟨f, hf, g, hg, rfl⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨f, hf, rfl⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨f, hf, rfl⟩))
  · exact Or.inr rfl

/-- A preconnected set without frontier points of `S` and meeting `S` lies in `S`. -/
theorem subset_of_preconnected {S J : Set ℝ} (hJ : IsPreconnected J)
    (hF : ∀ z ∈ J, z ∉ frontier S) {x : ℝ} (hxJ : x ∈ J) (hxS : x ∈ S) : J ⊆ S := by
  have hcov : J ⊆ interior S ∪ interior Sᶜ := fun z hz => by
    have := hF z hz
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    rcases this with h | h
    · right; rw [interior_compl]; exact h
    · left; exact h
  rcases hJ.subset_or_subset isOpen_interior isOpen_interior
    ((disjoint_compl_right (a := S)).mono interior_subset interior_subset) hcov with h | h
  · exact h.trans interior_subset
  · exact absurd hxS (interior_subset (h hxJ))

theorem cand_nonempty {S : Set ℝ} (hS : (frontier S).Finite) {x : ℝ} (hx : x ∈ S) :
    (cand S).Nonempty := by
  by_cases hxF : x ∈ frontier S
  · exact ⟨x, hx, Or.inl hxF⟩
  set L := frontier S ∩ Iio x
  set R := frontier S ∩ Ioi x
  have hL : L.Finite := hS.subset inter_subset_left
  have hR : R.Finite := hS.subset inter_subset_left
  rcases L.eq_empty_or_nonempty with hLe | hLne <;> rcases R.eq_empty_or_nonempty with hRe | hRne
  · -- no frontier points at all near: `S = ℝ`
    have hsub : univ ⊆ S := subset_of_preconnected isPreconnected_univ (fun z _ hz => by
      rcases lt_trichotomy z x with h | rfl | h
      · exact (hLe.subset ⟨hz, h⟩ : z ∈ (∅ : Set ℝ))
      · exact hxF hz
      · exact (hRe.subset ⟨hz, h⟩ : z ∈ (∅ : Set ℝ))) (mem_univ x) hx
    exact ⟨0, hsub (mem_univ 0), Or.inr (Or.inr (Or.inr rfl))⟩
  · set g := sInf R
    have hg : g ∈ R := hRne.csInf_mem hR
    have hsub : Iio g ⊆ S := subset_of_preconnected isPreconnected_Iio (fun z hz hzF => by
      rcases lt_trichotomy z x with h | rfl | h
      · exact (hLe.subset ⟨hzF, h⟩ : z ∈ (∅ : Set ℝ))
      · exact hxF hzF
      · exact absurd (csInf_le hR.bddBelow ⟨hzF, h⟩) (not_le.2 hz)) hg.2 hx
    exact ⟨g - 1, hsub (by simp [Iio]), Or.inr (Or.inr (Or.inl ⟨g, hg.1, Or.inr rfl⟩))⟩
  · set f := sSup L
    have hf : f ∈ L := hLne.csSup_mem hL
    have hsub : Ioi f ⊆ S := subset_of_preconnected isPreconnected_Ioi (fun z hz hzF => by
      rcases lt_trichotomy z x with h | rfl | h
      · exact absurd (le_csSup hL.bddAbove ⟨hzF, h⟩) (not_le.2 hz)
      · exact hxF hzF
      · exact (hRe.subset ⟨hzF, h⟩ : z ∈ (∅ : Set ℝ))) hf.2 hx
    exact ⟨f + 1, hsub (by simp [Ioi]), Or.inr (Or.inr (Or.inl ⟨f, hf.1, Or.inl rfl⟩))⟩
  · set f := sSup L
    set g := sInf R
    have hf : f ∈ L := hLne.csSup_mem hL
    have hg : g ∈ R := hRne.csInf_mem hR
    have hsub : Ioo f g ⊆ S := subset_of_preconnected isPreconnected_Ioo (fun z hz hzF => by
      rcases lt_trichotomy z x with h | rfl | h
      · exact absurd (le_csSup hL.bddAbove ⟨hzF, h⟩) (not_le.2 hz.1)
      · exact hxF hzF
      · exact absurd (csInf_le hR.bddBelow ⟨hzF, h⟩) (not_le.2 hz.2)) ⟨hf.2, hg.2⟩ hx
    have hfg : f < g := hf.2.trans hg.2
    exact ⟨(f + g) / 2, hsub ⟨by linarith, by linarith⟩,
      Or.inr (Or.inl ⟨f, hf.1, g, hg.1, rfl⟩)⟩

/-- **One-dimensional definable choice.** -/
theorem choice1 {X : Type} [SACoord X] {P : X → ℝ → Prop}
    (hP : SA U fun p : X × ℝ => P p.1 p.2) :
    ∃ c : X → ℝ, SA U c ∧ ∀ x, (∃ y, P x y) → P x (c x) := by
  have hfr : ∀ x, (frontier {y | P x y}).Finite := fun x => by
    apply frontier_finite
    have : SA U fun y : ℝ => (x, y) := SA.prod_mk SA.const_univ SA.self
    exact (hP.comp this : _)
  refine ⟨fun x => sInf (cand {y | P x y}), ?_, fun x ⟨y, hy⟩ =>
    ((cand_nonempty (hfr x) hy).csInf_mem (cand_finite (hfr x))).1⟩
  -- the graph, as a first-order formula
  let Fr : X → ℝ → Prop := fun x z => ∀ ε > 0, (∃ y, P x y ∧ |y - z| < ε) ∧
    (∃ y, ¬ P x y ∧ |y - z| < ε)
  let C : X → ℝ → Prop := fun x z => P x z ∧ (Fr x z ∨ (∃ f, Fr x f ∧ ∃ g, Fr x g ∧
    z = (f + g) / 2) ∨ (∃ f, Fr x f ∧ (z = f + 1 ∨ z = f - 1)) ∨ z = 0)
  have hFr : ∀ x z, Fr x z ↔ z ∈ frontier {y | P x y} := fun x z => by
    rw [mem_frontier_iff_real]; simp [Fr]
  have hC : ∀ x z, C x z ↔ z ∈ cand {y | P x y} := fun x z => by
    simp only [C, cand, Set.mem_ofPred_eq, hFr]
  have hCsa : SA U fun p : X × ℝ => C p.1 p.2 := by simp only [C, Fr]; sadef
  refine SA.of_iff (fun x c => (¬ (∃ z, C x z) ∧ c = 0) ∨ (C x c ∧ ∀ z, C x z → c ≤ z))
    (by sadef) fun x c => ?_
  simp only [hC]
  constructor
  · rintro rfl
    rcases (cand {y | P x y}).eq_empty_or_nonempty with he | hne
    · left; refine ⟨fun ⟨z, hz⟩ => by rw [he] at hz; exact hz, by rw [he, Real.sInf_empty]⟩
    · right
      have hfin := cand_finite (hfr x)
      exact ⟨hne.csInf_mem hfin, fun z hz => csInf_le hfin.bddBelow hz⟩
  · rintro (⟨hne, rfl⟩ | ⟨hc, hmin⟩)
    · have : cand {y | P x y} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => hne ⟨z, hz⟩
      rw [this, Real.sInf_empty]
    · exact le_antisymm (csInf_le (cand_finite (hfr x)).bddBelow hc)
        (le_csInf ⟨c, hc⟩ hmin)

/-- **Definable choice in `Fin n → ℝ`.** -/
theorem choice_fin {X : Type} [SACoord X] : ∀ (n : ℕ) {P : X → (Fin n → ℝ) → Prop},
    SA U (fun p : X × (Fin n → ℝ) => P p.1 p.2) →
    ∃ c : X → Fin n → ℝ, SA U c ∧ ∀ x, (∃ y, P x y) → P x (c x)
  | 0, P, _ => ⟨fun _ => Fin.elim0, SA.pi fun i => Fin.elim0 i, fun x ⟨y, hy⟩ => by
      rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) y]⟩
  | n + 1, P, hP => by
    have hQ : SA U fun p : X × ℝ => ∃ y' : Fin n → ℝ, P p.1 (Fin.cons p.2 y') := by sadef
    obtain ⟨c0, hc0, hc0P⟩ := choice1 (P := fun x a => ∃ y' : Fin n → ℝ, P x (Fin.cons a y')) hQ
    have hP' : SA U fun p : X × (Fin n → ℝ) => P p.1 (Fin.cons (c0 p.1) p.2) := by sadef
    obtain ⟨c', hc', hc'P⟩ := choice_fin n (P := fun x y' => P x (Fin.cons (c0 x) y')) hP'
    refine ⟨fun x => Fin.cons (c0 x) (c' x), by sadef, fun x ⟨y, hy⟩ => ?_⟩
    have h1 : ∃ y', P x (Fin.cons (c0 x) y') :=
      hc0P x ⟨y 0, Fin.tail y, by rwa [Fin.cons_self_tail]⟩
    exact hc'P x h1

/-- **Definable choice in `ι → ℝ`, `ι` finite.** -/
theorem choice_fintype {X : Type} [SACoord X] {ι : Type} [Fintype ι] {P : X → (ι → ℝ) → Prop}
    (hP : SA U fun p : X × (ι → ℝ) => P p.1 p.2) :
    ∃ c : X → ι → ℝ, SA U c ∧ ∀ x, (∃ y, P x y) → P x (c x) := by
  set e := Fintype.equivFin ι
  have hP' : SA U fun p : X × (Fin (Fintype.card ι) → ℝ) => P p.1 (fun i => p.2 (e i)) := by
    sadef
  obtain ⟨c, hc, hcP⟩ := choice_fin _ (P := fun x z => P x (fun i => z (e i))) hP'
  refine ⟨fun x i => c x (e i), by sadef, fun x ⟨y, hy⟩ => hcP x ⟨fun j => y (e.symm j), ?_⟩⟩
  simpa using hy

/-- **Definable choice in `ι → ℂ`**, with semialgebraic real and imaginary parts. -/
theorem choice_complex {X : Type} [SACoord X] {ι : Type} [Fintype ι] {P : X → (ι → ℂ) → Prop}
    (hP : SA U fun p : X × (ι → ℂ) => P p.1 p.2) :
    ∃ c : X → ι → ℂ, (∀ i, SA U fun x => (c x i).re) ∧ (∀ i, SA U fun x => (c x i).im) ∧
      ∀ x, (∃ y, P x y) → P x (c x) := by
  have hP' : SA U fun p : X × (ι × Bool → ℝ) =>
      P p.1 (fun i => ⟨p.2 (i, false), p.2 (i, true)⟩) := by sadef
  obtain ⟨c, hc, hcP⟩ := choice_fintype
    (P := fun x (z : ι × Bool → ℝ) => P x (fun i => ⟨z (i, false), z (i, true)⟩)) hP'
  refine ⟨fun x i => ⟨c x (i, false), c x (i, true)⟩, fun i => by sadef, fun i => by sadef,
    fun x ⟨y, hy⟩ => hcP x ⟨fun p => if p.2 then (y p.1).im else (y p.1).re, ?_⟩⟩
  simpa using hy

end SemialgMoments.Families.OMin
