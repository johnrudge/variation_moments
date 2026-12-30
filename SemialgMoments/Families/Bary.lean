module

public import SemialgMoments.Families.TriangBase

/-!
# Barycentric subdivision, part 1

Triangulation, stage T4a. Let `K` be a simplicial complex.

* `bary s`: the barycentre of `s`. It lies in the open simplex of `s` (`bary_mem_openSimplex`).
* `bary_injOn`: distinct faces of `K` have distinct barycentres.
* `IsFlag K F`: `F` is a nonempty chain of faces of `K`.
* **`flag_affineIndependent`**: the barycentres of a flag are affinely independent.
* `openSimplex_flag_subset`: the open simplex spanned by the barycentres of a flag lies in the open
  simplex of its largest face.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The barycentre. -/
def bary (s : Finset E) : E := (s.card : ℝ)⁻¹ • ∑ v ∈ s, v

theorem bary_eq_sum (s : Finset E) : bary s = ∑ v ∈ s, (s.card : ℝ)⁻¹ • v := by
  rw [bary, Finset.smul_sum]

theorem bary_mem_openSimplex {s : Finset E} (hs : s.Nonempty) : bary s ∈ openSimplex s := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hc, ?_, (bary_eq_sum s).symm⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

variable {K : Geometry.SimplicialComplex ℝ E}

theorem bary_injOn : Set.InjOn bary K.faces := fun s hs t ht h =>
  SimplicialComplex.eq_of_mem_openSimplex hs ht (bary_mem_openSimplex (K.nonempty_of_mem_faces hs))
    (h ▸ bary_mem_openSimplex (K.nonempty_of_mem_faces ht))

/-- A flag of faces. -/
def IsFlag (K : Geometry.SimplicialComplex ℝ E) (F : Finset (Finset E)) : Prop :=
  F.Nonempty ∧ (∀ σ ∈ F, σ ∈ K.faces) ∧ IsChain (· ⊆ ·) (F : Set (Finset E))

theorem IsFlag.subset_or_subset {F : Finset (Finset E)} (hF : IsFlag K F) {σ τ : Finset E}
    (hσ : σ ∈ F) (hτ : τ ∈ F) : σ ⊆ τ ∨ τ ⊆ σ := by
  by_cases h : σ = τ
  · exact Or.inl (h ▸ subset_rfl)
  · exact hF.2.2 hσ hτ h

/-- The largest face of a flag. -/
theorem IsFlag.exists_top {F : Finset (Finset E)} (hF : IsFlag K F) :
    ∃ τ ∈ F, ∀ σ ∈ F, σ ⊆ τ := by
  obtain ⟨τ, hτ, hmax⟩ := F.exists_max_image Finset.card hF.1
  refine ⟨τ, hτ, fun σ hσ => ?_⟩
  rcases hF.subset_or_subset hσ hτ with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax σ hσ)) ▸ subset_rfl

/-- A combination of the barycentres of a flag, in the vertices of the top face. -/
theorem sum_bary_eq {F : Finset (Finset E)} {τ : Finset E} (htop : ∀ σ ∈ F, σ ⊆ τ)
    (c : Finset E → ℝ) :
    ∑ σ ∈ F, c σ • bary σ =
      ∑ v ∈ τ, (∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0) • v := by
  classical
  simp_rw [bary_eq_sum, Finset.smul_sum, smul_smul, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (htop σ hσ)]

theorem sum_coeff_eq {F : Finset (Finset E)} {τ : Finset E} (htop : ∀ σ ∈ F, σ ⊆ τ)
    (hne : ∀ σ ∈ F, σ.Nonempty) (c : Finset E → ℝ) :
    ∑ v ∈ τ, (∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0) = ∑ σ ∈ F, c σ := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (htop σ hσ),
    Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast (hne σ hσ).card_pos
  field_simp

/-- **The barycentres of a flag are affinely independent** (in the form: a vanishing combination
with zero sum has zero coefficients). -/
theorem flag_coeff_zero {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc0 : ∑ σ ∈ F, c σ = 0) (hc1 : ∑ σ ∈ F, c σ • bary σ = 0) : ∀ σ ∈ F, c σ = 0 := by
  classical
  obtain ⟨τ, hτF, htop⟩ := hF.exists_top
  have hne : ∀ σ ∈ F, σ.Nonempty := fun σ hσ => K.nonempty_of_mem_faces (hF.2.1 σ hσ)
  -- the vertex coefficients vanish
  have hvert : ∀ v ∈ τ, (∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0) = 0 := by
    have h1 := sum_bary_eq htop c
    rw [hc1] at h1
    have h2 := sum_coeff_eq htop hne c
    rw [hc0] at h2
    have := (K.indep (hF.2.1 τ hτF)).eq_zero_of_sum_eq_zero_subtype
      (w := fun v => ∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0) h2 h1.symm
    exact this
  by_contra hall
  push Not at hall
  -- a largest face with nonzero coefficient
  obtain ⟨σ₀, hσ₀F, hσ₀c⟩ := hall
  set N := F.filter fun σ => c σ ≠ 0
  have hN : N.Nonempty := ⟨σ₀, Finset.mem_filter.2 ⟨hσ₀F, hσ₀c⟩⟩
  obtain ⟨σ, hσN, hσmax⟩ := N.exists_max_image Finset.card hN
  obtain ⟨hσF, hσc⟩ := Finset.mem_filter.1 hσN
  -- a vertex of `σ` outside all smaller faces of the flag
  have hv : ∃ v ∈ σ, ∀ ρ ∈ F, ρ ⊂ σ → v ∉ ρ := by
    set B := F.filter fun ρ => ρ ⊂ σ
    rcases B.eq_empty_or_nonempty with hB | hB
    · obtain ⟨v, hv⟩ := hne σ hσF
      refine ⟨v, hv, fun ρ hρ hρσ => ?_⟩
      have : ρ ∈ B := Finset.mem_filter.2 ⟨hρ, hρσ⟩
      rw [hB] at this; simp at this
    · obtain ⟨ρ₀, hρ₀B, hρ₀max⟩ := B.exists_max_image Finset.card hB
      obtain ⟨hρ₀F, hρ₀σ⟩ := Finset.mem_filter.1 hρ₀B
      obtain ⟨v, hvσ, hvρ₀⟩ := Finset.exists_of_ssubset hρ₀σ
      refine ⟨v, hvσ, fun ρ hρ hρσ hvρ => hvρ₀ ?_⟩
      rcases hF.subset_or_subset hρ hρ₀F with h | h
      · exact h hvρ
      · have := hρ₀max ρ (Finset.mem_filter.2 ⟨hρ, hρσ⟩)
        exact (Finset.eq_of_subset_of_card_le h this) ▸ hvρ
  obtain ⟨v, hvσ, hvout⟩ := hv
  have hvτ := htop σ hσF hvσ
  have := hvert v hvτ
  -- only `σ` contributes at `v`
  rw [Finset.sum_eq_single σ] at this
  · rw [ite_eq_left hvσ] at this
    have hcard : (σ.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (hne σ hσF).card_pos.ne')
    exact hσc (by simpa [hcard] using this)
  · intro ρ hρ hρσ
    split_ifs with hvρ
    · -- `ρ` contains `v`, so `ρ ⊇ σ`, hence `ρ` is larger and has zero coefficient
      rcases hF.subset_or_subset hρ hσF with h | h
      · exact absurd hvρ (hvout ρ hρ (Finset.ssubset_iff_subset_ne.2 ⟨h, hρσ⟩))
      · have hlt : σ.card < ρ.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨h, Ne.symm hρσ⟩)
        by_contra hne'
        have hρN : ρ ∈ N := Finset.mem_filter.2 ⟨hρ, fun h0 => hne' (by rw [h0, zero_mul])⟩
        exact absurd (hσmax ρ hρN) (not_le.2 hlt)
    · rfl
  · intro h; exact absurd hσF h

/-- **The barycentres of a flag are affinely independent.** -/
theorem flag_affineIndependent {F : Finset (Finset E)} (hF : IsFlag K F) :
    AffineIndependent ℝ ((↑) : ↥(F.image bary) → E) := by
  classical
  -- the family indexed by the flag
  have hfam : AffineIndependent ℝ (fun σ : F => bary (σ : Finset E)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hw1 i
    set c : Finset E → ℝ := fun σ => if h : σ ∈ F then w ⟨σ, h⟩ else 0
    have hc : ∀ g : Finset E → E, ∑ σ ∈ F, c σ • g σ = ∑ j : F, w j • g j := fun g => by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [c, j.2]
    have hc' : ∑ σ ∈ F, c σ = ∑ j : F, w j := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [c, j.2]
    rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hw1
    have := flag_coeff_zero hF (c := c) (hc'.trans hw0) ((hc bary).trans (by simpa using hw1))
      i i.2
    simpa [c, i.2] using this
  have hrange : (↑(F.image bary) : Set E) = Set.range (fun σ : F => bary (σ : Finset E)) := by
    ext x; simp
  have := hfam.range
  rw [← hrange] at this
  exact this

/-- The open simplex of the barycentres of a flag lies in the open simplex of its top face. -/
theorem openSimplex_flag_subset {F : Finset (Finset E)} (hF : IsFlag K F) {τ : Finset E}
    (hτF : τ ∈ F) (htop : ∀ σ ∈ F, σ ⊆ τ) : openSimplex (F.image bary) ⊆ openSimplex τ := by
  classical
  have hinj : Set.InjOn bary (F : Set (Finset E)) := bary_injOn.mono fun σ hσ => hF.2.1 σ hσ
  have hne : ∀ σ ∈ F, σ.Nonempty := fun σ hσ => K.nonempty_of_mem_faces (hF.2.1 σ hσ)
  rintro x ⟨w, hw0, hw1, rfl⟩
  set c : Finset E → ℝ := fun σ => w (bary σ)
  rw [Finset.sum_image hinj] at hw1 ⊢
  rw [sum_bary_eq htop c]
  refine ⟨fun v => ∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0, fun v hv => ?_,
    (sum_coeff_eq htop hne c).trans hw1, rfl⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ => if v ∈ σ then
    c σ * (σ.card : ℝ)⁻¹ else 0) (fun σ hσ => ?_) hτF)
  · rw [ite_eq_left hv]
    exact mul_pos (hw0 _ (Finset.mem_image_of_mem _ hτF))
      (inv_pos.2 (by exact_mod_cast (hne τ hτF).card_pos))
  · split_ifs
    · exact (mul_pos (hw0 _ (Finset.mem_image_of_mem _ hσ))
        (inv_pos.2 (by exact_mod_cast (hne σ hσ).card_pos))).le
    · exact le_rfl

end SemialgMoments.Families.OMin
