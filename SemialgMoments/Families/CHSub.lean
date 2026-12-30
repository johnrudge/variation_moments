module

public import SemialgMoments.Families.CHRel

/-!
# Normalised cubical homology over `ℤ`, VII: subcomplexes spanned by cubes

A family `P` of cubes closed under faces spans a subcomplex `subC P` of the cubical chains. Its
homology (modulo degenerate chains in it) is `cycK P` modulo `bndK P`.

* **`fgK_of_fg`**: the cubes in a subspace `A` give the homology of `A`.
* **`fgK_or_succ`**, **`fgK_or_zero`**: Mayer–Vietoris for the sum of two such subcomplexes,
  which is exact on the chain level (everything is spanned by cubes).
* **`fgRelK_of_fg`**: the homology of `X` relative to such a subcomplex.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical

namespace SemialgMoments.CubHom

variable {X : Type*} [TopologicalSpace X]

/-- A family of cubes, in every degree, closed under faces. -/
def FaceClosed (P : ∀ q : ℕ, Cu q X → Prop) : Prop :=
  ∀ (q : ℕ) (c : Cu (q + 1) X) (i : Fin (q + 1)) (ε : I), P (q + 1) c → P q (fc i ε c)

section Sub

variable (P : ∀ q : ℕ, Cu q X → Prop)

/-- The chains spanned by the cubes of `P`. -/
def subC (q : ℕ) : Submodule ℤ (Ch q X) := Finsupp.supported ℤ ℤ {c | P q c}

/-- Degenerate chains spanned by cubes of `P`. -/
def DgK (q : ℕ) : Submodule ℤ (Ch q X) := subC (fun q c => P q c ∧ Degen c) q

/-- Cycles of the subcomplex. -/
def cycK (n : ℕ) : Submodule ℤ (Ch n X) := subC P n ⊓ cyc X n

/-- Boundaries of the subcomplex, and its degenerate chains. -/
def bndK (n : ℕ) : Submodule ℤ (Ch n X) :=
  Submodule.map (bd : Ch (n + 1) X →ₗ[ℤ] Ch n X) (subC P (n + 1)) ⊔ DgK P n

/-- Finitely generated homology of the subcomplex. -/
def FGK (n : ℕ) : Prop :=
  ∃ s : Finset (Ch n X), (↑s ⊆ (cycK P n : Set (Ch n X))) ∧ cycK P n ≤ Submodule.span ℤ ↑s ⊔ bndK P n

/-- Relative cycles. -/
def relCycK : (q : ℕ) → Submodule ℤ (Ch q X)
  | 0 => ⊤
  | q + 1 => (subC P q ⊔ Dg q X).comap bd

/-- Relative boundaries. -/
def relBndK (q : ℕ) : Submodule ℤ (Ch q X) := bnd q X ⊔ subC P q

/-- Finitely generated relative homology. -/
def FGRelK (q : ℕ) : Prop :=
  ∃ s : Finset (Ch q X), (↑s ⊆ (relCycK P q : Set (Ch q X))) ∧
    relCycK P q ≤ Submodule.span ℤ ↑s ⊔ relBndK P q

variable {P}

theorem mem_subC {q : ℕ} {z : Ch q X} : z ∈ subC P q ↔ ∀ c ∈ z.support, P q c := by
  simp only [subC, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

theorem single_mem_subC {q : ℕ} {c : Cu q X} (h : P q c) (r : ℤ) : Finsupp.single c r ∈ subC P q :=
  mem_subC.2 fun c' hc' => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]; exact h

theorem mem_DgK {q : ℕ} {z : Ch q X} : z ∈ DgK P q ↔ z ∈ subC P q ∧ z ∈ Dg q X := by
  rw [DgK, mem_subC, mem_subC, mem_Dg_iff]
  exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩

theorem DgK_le_Dg {q : ℕ} : DgK P q ≤ Dg q X := fun _ h => (mem_DgK.1 h).2

theorem DgK_le_subC {q : ℕ} : DgK P q ≤ subC P q := fun _ h => (mem_DgK.1 h).1

theorem subC_mono {P' : ∀ q : ℕ, Cu q X → Prop} (h : ∀ q c, P q c → P' q c) {q : ℕ} :
    subC P q ≤ subC P' q := fun _ hz => mem_subC.2 fun c hc => h _ _ (mem_subC.1 hz c hc)

theorem bndK_mono {P' : ∀ q : ℕ, Cu q X → Prop} (h : ∀ q c, P q c → P' q c) {n : ℕ} :
    bndK P n ≤ bndK P' n :=
  sup_le_sup (Submodule.map_mono (subC_mono h)) (subC_mono fun q c hc => ⟨h q c hc.1, hc.2⟩)

theorem bdryCu_mem_subC (hP : FaceClosed P) {q : ℕ} {c : Cu (q + 1) X} (hc : P (q + 1) c) :
    bdryCu c ∈ subC P q := by
  unfold bdryCu
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (single_mem_subC (hP q c i _ hc) 1) (single_mem_subC (hP q c i _ hc) 1))

theorem bd_subC (hP : FaceClosed P) {q : ℕ} {z : Ch (q + 1) X} (hz : z ∈ subC P (q + 1)) :
    bd z ∈ subC P q := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  rw [bd_single]
  exact Submodule.smul_mem _ _ (bdryCu_mem_subC hP (mem_subC.1 hz c hc))

theorem subC_or_split {P₁ P₂ : ∀ q : ℕ, Cu q X → Prop} {q : ℕ} {z : Ch q X}
    (hz : ∀ c ∈ z.support, P₁ q c ∨ P₂ q c) :
    ∃ a b, a ∈ subC P₁ q ∧ b ∈ subC P₂ q ∧ z = a + b := by
  refine ⟨z.filter (P₁ q), z.filter fun c => ¬ P₁ q c, mem_subC.2 fun c hc => ?_,
    mem_subC.2 fun c hc => ?_, (Finsupp.filter_add_filter_not _ _).symm⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hc; exact hc.2
  · rw [Finsupp.support_filter, Finset.mem_filter] at hc
    exact (hz c hc.1).resolve_left hc.2

theorem subC_inter {P₁ P₂ : ∀ q : ℕ, Cu q X → Prop} {q : ℕ} {z : Ch q X} (h₁ : z ∈ subC P₁ q)
    (h₂ : z ∈ subC P₂ q) : z ∈ subC (fun q c => P₁ q c ∧ P₂ q c) q :=
  mem_subC.2 fun c hc => ⟨mem_subC.1 h₁ c hc, mem_subC.1 h₂ c hc⟩

theorem cyc_of_bd {n : ℕ} {u : Ch n X} {a : Ch (n + 1) X} {δ : Ch n X} (hδ : δ ∈ Dg n X)
    (h : u = bd a - δ) : u ∈ cyc X n := by
  cases n with
  | zero => trivial
  | succ m =>
    show bd u ∈ Dg m X
    rw [h, map_sub, bd_bd, zero_sub]
    exact Submodule.neg_mem _ (bd_Dg hδ)

theorem span_sup_mono {V : Type*} [AddCommGroup V] [Module ℤ V] {s t : Set V}
    {B B' : Submodule ℤ V} (hst : s ⊆ t) (hB : B ≤ B') :
    Submodule.span ℤ s ⊔ B ≤ Submodule.span ℤ t ⊔ B' :=
  sup_le_sup (Submodule.span_mono hst) hB

/-! ## The empty family and subspaces -/

theorem fgK_false (n : ℕ) : FGK (fun _ (_ : Cu _ X) => False) n := by
  refine ⟨∅, by simp, fun z hz => ?_⟩
  have : z = 0 := by
    ext c
    by_contra h
    exact mem_subC.1 hz.1 c (Finsupp.mem_support_iff.2 h)
  rw [this]; exact Submodule.zero_mem _

/-- Cubes in `A`. -/
def InP (A : Set X) : ∀ q : ℕ, Cu q X → Prop := fun _ c => ∀ x, c x ∈ A

theorem faceClosed_InP (A : Set X) : FaceClosed (InP A) := fun _ _ _ _ hc _ => hc _

theorem push_incl_mem_subC {A : Set X} {q : ℕ} (z : Ch q A) : push (incl A) z ∈ subC (InP A) q :=
  mem_subC.2 (push_incl_InS z)

/-- **The cubes in a subspace compute its homology.** -/
theorem fgK_of_fg (A : Set X) {n : ℕ} (h : FG n ↥A) : FGK (InP A) n := by
  obtain ⟨S, hS', hS⟩ := h
  refine ⟨S.image (push (incl A)), ?_, fun z hz => ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨push_incl_mem_subC w, (push_mem_cyc_iff (incl_injective A)).2 (hS' hw)⟩
  · obtain ⟨w, rfl⟩ := InS.lift (mem_subC.1 hz.1)
    have hw : w ∈ cyc ↥A n := (push_mem_cyc_iff (incl_injective A)).1 hz.2
    obtain ⟨y, hy, β, hβ, rfl⟩ := Submodule.mem_sup.1 (hS hw)
    obtain ⟨_, ⟨e, rfl⟩, δ, hδ, rfl⟩ := Submodule.mem_sup.1 hβ
    rw [map_add, map_add]
    refine Submodule.add_mem_sup ?_ (Submodule.add_mem_sup ?_ ?_)
    · have := Submodule.mem_map_of_mem (f := push (incl A)) hy
      rwa [Submodule.map_span, ← Finset.coe_image] at this
    · exact ⟨push (incl A) e, push_incl_mem_subC e, (push_bd _ e).symm⟩
    · exact mem_DgK.2 ⟨push_incl_mem_subC δ, push_Dg _ hδ⟩

/-! ## Mayer–Vietoris for sums of subcomplexes -/

theorem fgK_or_zero {P₁ P₂ : ∀ q : ℕ, Cu q X → Prop} (h₁ : FGK P₁ 0) (h₂ : FGK P₂ 0) :
    FGK (fun q c => P₁ q c ∨ P₂ q c) 0 := by
  obtain ⟨S₁, hS₁', hS₁⟩ := h₁
  obtain ⟨S₂, hS₂', hS₂⟩ := h₂
  have hb₁ := bndK_mono (P := P₁) (P' := fun q c => P₁ q c ∨ P₂ q c) (fun _ _ => Or.inl) (n := 0)
  have hb₂ := bndK_mono (P := P₂) (P' := fun q c => P₁ q c ∨ P₂ q c) (fun _ _ => Or.inr) (n := 0)
  refine ⟨S₁ ∪ S₂, ?_, fun z hz => ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact ⟨subC_mono (fun _ _ => Or.inl) (hS₁' h).1, trivial⟩
    · exact ⟨subC_mono (fun _ _ => Or.inr) (hS₂' h).1, trivial⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := subC_or_split (mem_subC.1 hz.1)
  refine Submodule.add_mem _ (span_sup_mono ?_ hb₁ (hS₁ ⟨ha, trivial⟩))
    (span_sup_mono ?_ hb₂ (hS₂ ⟨hb, trivial⟩))
  · intro x hx; exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  · intro x hx; exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hx))

/-- **Mayer–Vietoris step.** -/
theorem fgK_or_succ {P₁ P₂ : ∀ q : ℕ, Cu q X → Prop} (hP₁ : FaceClosed P₁) (hP₂ : FaceClosed P₂)
    {n : ℕ} (h₁ : FGK P₁ (n + 1)) (h₂ : FGK P₂ (n + 1))
    (h₁₂ : FGK (fun q c => P₁ q c ∧ P₂ q c) n) :
    FGK (fun q c => P₁ q c ∨ P₂ q c) (n + 1) := by
  obtain ⟨S₁, hS₁', hS₁⟩ := h₁
  obtain ⟨S₂, hS₂', hS₂⟩ := h₂
  obtain ⟨S₁₂, -, hS₁₂⟩ := h₁₂
  set M₀ : Set (Ch n X) := {u | u ∈ cycK (fun q c => P₁ q c ∧ P₂ q c) n ∧
    (∃ a ∈ subC P₁ (n + 1), bd a - u ∈ DgK P₁ n) ∧ ∃ b ∈ subC P₂ (n + 1), bd b + u ∈ DgK P₂ n}
    with hM₀
  obtain ⟨T, hTM, hT⟩ := fg_select (B := bndK (fun q c => P₁ q c ∧ P₂ q c) n) (S := S₁₂)
    (M₀ := M₀) (fun u hu => hS₁₂ hu.1)
  have ha : ∀ τ ∈ T, ∃ a ∈ subC P₁ (n + 1), bd a - τ ∈ DgK P₁ n := fun τ hτ => (hTM hτ).2.1
  have hb : ∀ τ ∈ T, ∃ b ∈ subC P₂ (n + 1), bd b + τ ∈ DgK P₂ n := fun τ hτ => (hTM hτ).2.2
  choose! aτ haτ haτ' using ha
  choose! bτ hbτ hbτ' using hb
  have hb₁ := bndK_mono (P := P₁) (P' := fun q c => P₁ q c ∨ P₂ q c) (fun _ _ => Or.inl)
    (n := n + 1)
  have hb₂ := bndK_mono (P := P₂) (P' := fun q c => P₁ q c ∨ P₂ q c) (fun _ _ => Or.inr)
    (n := n + 1)
  have hPor : FaceClosed fun q c => P₁ q c ∨ P₂ q c := fun q c i ε h =>
    h.imp (hP₁ q c i ε) (hP₂ q c i ε)
  set G := S₁ ∪ S₂ ∪ T.image fun τ => aτ τ + bτ τ with hG
  refine ⟨G, ?_, fun z hz => ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ⟨subC_mono (fun _ _ => Or.inl) (hS₁' h).1, (hS₁' h).2⟩
      · exact ⟨subC_mono (fun _ _ => Or.inr) (hS₂' h).1, (hS₂' h).2⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Submodule.add_mem _ (subC_mono (fun _ _ => Or.inl) (haτ τ hτ))
        (subC_mono (fun _ _ => Or.inr) (hbτ τ hτ)), ?_⟩
      show bd (aτ τ + bτ τ) ∈ Dg n X
      have : bd (aτ τ + bτ τ) = (bd (aτ τ) - τ) + (bd (bτ τ) + τ) := by rw [map_add]; abel
      rw [this]
      exact Submodule.add_mem _ (DgK_le_Dg (haτ' τ hτ)) (DgK_le_Dg (hbτ' τ hτ))
  have hzD : bd z ∈ Dg n X := hz.2
  obtain ⟨a, b, ha, hb, rfl⟩ := subC_or_split (mem_subC.1 hz.1)
  have hbz : bd (a + b) ∈ subC (fun q c => P₁ q c ∨ P₂ q c) n := bd_subC hPor hz.1
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ⟩ := subC_or_split (P₁ := fun q c => P₁ q c ∧ Degen c)
    (P₂ := fun q c => P₂ q c ∧ Degen c) (z := bd (a + b)) fun c hc => by
      rcases mem_subC.1 hbz c hc with h | h
      · exact Or.inl ⟨h, mem_Dg_iff.1 hzD c hc⟩
      · exact Or.inr ⟨h, mem_Dg_iff.1 hzD c hc⟩
  have hδ₁' : δ₁ ∈ DgK P₁ n := hδ₁
  have hδ₂' : δ₂ ∈ DgK P₂ n := hδ₂
  rw [map_add] at hδ
  set u := bd a - δ₁ with hu
  have hu₁ : u ∈ subC P₁ n := Submodule.sub_mem _ (bd_subC hP₁ ha) (DgK_le_subC hδ₁')
  have hu₂ : u ∈ subC P₂ n := by
    have : u = -(bd b - δ₂) := by rw [hu]; linear_combination (norm := abel) hδ
    rw [this]; exact Submodule.neg_mem _ (Submodule.sub_mem _ (bd_subC hP₂ hb) (DgK_le_subC hδ₂'))
  have huM : u ∈ M₀ := by
    refine ⟨⟨subC_inter hu₁ hu₂, cyc_of_bd (DgK_le_Dg hδ₁') hu⟩, ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · rw [hu, sub_sub_cancel]; exact hδ₁'
    · have : bd b + u = δ₂ := by rw [hu]; linear_combination (norm := abel) hδ
      rw [this]; exact hδ₂'
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT huM)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  obtain ⟨_, ⟨f, hf, rfl⟩, g, hg, hfg⟩ := Submodule.mem_sup.1 hβ
  have hg' := mem_DgK.1 hg
  have hf₁ : f ∈ subC P₁ (n + 1) := subC_mono (fun _ _ h => h.1) hf
  have hf₂ : f ∈ subC P₂ (n + 1) := subC_mono (fun _ _ h => h.2) hf
  have hue : u = ∑ τ ∈ T, r τ • τ + (bd f + g) := by rw [← hyβ, ← hr, ← hfg]
  set a' := a - ∑ τ ∈ T, r τ • aτ τ - f with ha'
  set b' := b - ∑ τ ∈ T, r τ • bτ τ + f with hb'
  have ha'c : a' ∈ cycK P₁ (n + 1) := by
    refine ⟨Submodule.sub_mem _ (Submodule.sub_mem _ ha (Submodule.sum_mem _ fun τ hτ =>
      Submodule.smul_mem _ _ (haτ τ hτ))) hf₁, ?_⟩
    show bd a' ∈ Dg n X
    have e : bd a' = δ₁ + g - ∑ τ ∈ T, r τ • (bd (aτ τ) - τ) := by
      have h1 : bd a = u + δ₁ := by rw [hu]; abel
      simp only [ha', map_sub, map_sum, map_zsmul, h1, hue, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (DgK_le_Dg hδ₁') hg'.2)
      (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (DgK_le_Dg (haτ' τ hτ)))
  have hb'c : b' ∈ cycK P₂ (n + 1) := by
    refine ⟨Submodule.add_mem _ (Submodule.sub_mem _ hb (Submodule.sum_mem _ fun τ hτ =>
      Submodule.smul_mem _ _ (hbτ τ hτ))) hf₂, ?_⟩
    show bd b' ∈ Dg n X
    have e : bd b' = δ₂ - g - ∑ τ ∈ T, r τ • (bd (bτ τ) + τ) := by
      have h1 : bd b = δ₂ - u := by rw [hu]; linear_combination (norm := abel) hδ
      simp only [hb', map_sub, map_add, map_sum, map_zsmul, h1, hue, smul_add,
        Finset.sum_add_distrib]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (DgK_le_Dg hδ₂') hg'.2)
      (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (DgK_le_Dg (hbτ' τ hτ)))
  have hz' : a + b = a' + b' + ∑ τ ∈ T, r τ • (aτ τ + bτ τ) := by
    simp only [ha', hb', smul_add, Finset.sum_add_distrib]; abel
  rw [hz']
  have hsub₁ : (↑S₁ : Set (Ch (n + 1) X)) ⊆ ↑G := fun x hx =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.1 hx)))
  have hsub₂ : (↑S₂ : Set (Ch (n + 1) X)) ⊆ ↑G := fun x hx =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_coe.1 hx)))
  refine Submodule.add_mem _ (Submodule.add_mem _ (span_sup_mono hsub₁ hb₁ (hS₁ ha'c))
    (span_sup_mono hsub₂ hb₂ (hS₂ hb'c))) (Submodule.mem_sup_left (Submodule.sum_mem _
      fun τ hτ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
  exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ))

/-! ## Relative homology -/

theorem cyc_le_relCycK (q : ℕ) : cyc X q ≤ relCycK P q := by
  cases q with
  | zero => exact le_top
  | succ q => exact fun z hz => Submodule.mem_sup_right hz

theorem fgRelK_zero (hX : FG 0 X) : FGRelK P 0 := by
  obtain ⟨SX, -, hSX⟩ := hX
  exact ⟨SX, fun _ _ => trivial, fun z _ =>
    sup_le_sup_left (le_sup_left : bnd 0 X ≤ relBndK P 0) _ (hSX trivial)⟩

/-- **Relative finite generation.** -/
theorem fgRelK_of_fg {n : ℕ} (hX : FG (n + 1) X) (hK : FGK P n) : FGRelK P (n + 1) := by
  obtain ⟨SX, hSX', hSX⟩ := hX
  obtain ⟨SK, -, hSK⟩ := hK
  set M₀ : Set (Ch n X) := {w | w ∈ cycK P n ∧ ∃ z : Ch (n + 1) X, bd z - w ∈ Dg n X}
  obtain ⟨T, hTM, hT⟩ := fg_select (B := bndK P n) (S := SK) (M₀ := M₀) (fun w hw => hSK hw.1)
  have hlift : ∀ τ ∈ T, ∃ z : Ch (n + 1) X, bd z - τ ∈ Dg n X := fun τ hτ => (hTM hτ).2
  choose! zτ hzτ using hlift
  have hzτrel : ∀ τ ∈ T, zτ τ ∈ relCycK P (n + 1) := fun τ hτ => by
    show bd (zτ τ) ∈ subC P n ⊔ Dg n X
    have : bd (zτ τ) = τ + (bd (zτ τ) - τ) := by abel
    rw [this]; exact Submodule.add_mem_sup (hTM hτ).1.1 (hzτ τ hτ)
  refine ⟨SX ∪ T.image zτ, ?_, fun z hz => ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact cyc_le_relCycK _ (hSX' h)
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h; exact hzτrel τ hτ
  obtain ⟨w, hw, δ, hδ, hzw⟩ := Submodule.mem_sup.1 (show bd z ∈ subC P n ⊔ Dg n X from hz)
  have hwc : w ∈ cycK P n := ⟨hw, cyc_of_bd hδ (by rw [← hzw]; abel)⟩
  have hwM : w ∈ M₀ := ⟨hwc, z, by rw [← hzw, add_sub_cancel_left]; exact hδ⟩
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT hwM)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  obtain ⟨_, ⟨f, hf, rfl⟩, g, hg, hfg⟩ := Submodule.mem_sup.1 hβ
  have hwe : w = ∑ τ ∈ T, r τ • τ + (bd f + g) := by rw [← hyβ, ← hr, ← hfg]
  set z' := z - ∑ τ ∈ T, r τ • zτ τ - f with hz'
  have hz'c : z' ∈ cyc X (n + 1) := by
    show bd z' ∈ Dg n X
    have e : bd z' = δ + g - ∑ τ ∈ T, r τ • (bd (zτ τ) - τ) := by
      have h1 : bd z = w + δ := hzw.symm
      simp only [hz', map_sub, map_sum, map_zsmul, h1, hwe, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hδ (mem_DgK.1 hg).2)
      (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (hzτ τ hτ))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hSX hz'c)
  have hz : z = (u + ∑ τ ∈ T, r τ • zτ τ) + (v + f) := by
    rw [add_add_add_comm, huv]; simp only [hz']; abel
  rw [hz]
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem _ (Submodule.mem_sup_left hv)
    (Submodule.mem_sup_right hf))
  refine Submodule.add_mem _ (Submodule.span_mono (fun x hx => ?_) hu)
    (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ))

end Sub

end SemialgMoments.CubHom
