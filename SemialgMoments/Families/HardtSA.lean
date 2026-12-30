module

public import SemialgMoments.Families.SASimplex

/-!
# The trivialisation of a semialgebraic level-preserving triangulation is semialgebraic

Stage S3. **`hardt_of_rtri_sa`**: if `Φ` is semialgebraic on `|K| ⊆ ℝᵐ`, the explicit
trivialisation `hardtH K r Φ` of `hardt_of_rtri'` is semialgebraic jointly in `(t, y)`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m n : ℕ} {ι : Type*}

theorem saOn_hardtH {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {r : (Fin m → ℝ) →L[ℝ] ℝ}
    {ρ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} {T : ι → Set (Fin n → ℝ)}
    {Φ : (Fin m → ℝ) → (Fin n → ℝ)} (h : RTri K r ρ S T Φ) (hΦ : SAOn K.space Φ)
    (hρ : SA U ρ) {b : ℝ} (hgap : ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ 0 ∨ b ≤ r v) :
    SAOn {z : ℝ × (Fin n → ℝ) | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b}
      (fun z => hardtH K r Φ z.1 z.2) := by
  set Ψ := Function.invFunOn Φ K.space
  set D := {z : ℝ × (Fin n → ℝ) | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b}
  have hΨ : SAOn S Ψ := by rw [← h.img]; exact hΦ.inv h.inj
  have hS := hΨ.dom
  have hD : SA U fun z => z ∈ D := by
    show SA U fun z : ℝ × (Fin n → ℝ) => 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b
    sadef
  have hmem : ∀ y ∈ S, Ψ y ∈ K.space ∧ Φ (Ψ y) = y := fun y hy => by
    rw [← h.img] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have h1 : SAOn D fun z : ℝ × (Fin n → ℝ) => (z.1, Ψ z.2) := by
    refine SAOn.prodMk (SA.saOn (f := fun z : ℝ × (Fin n → ℝ) => z.1) (by sadef) hD) ?_
    exact (SA.saOn (f := fun z : ℝ × (Fin n → ℝ) => z.2) (by sadef) hD).comp hΨ
      fun z hz => hz.2.2.1
  have h2 := h1.comp (saOn_gslide h.fin r 0) fun z hz => (hmem z.2 hz.2.2.1).1
  have h3 := h2.comp hΦ fun z hz => by
    obtain ⟨hK, hΦ'⟩ := hmem z.2 hz.2.2.1
    have hr : r (Ψ z.2) = ρ z.2 := by rw [← h.pres _ hK, hΦ']
    exact gslide_space hgap hK (by rw [hr]; exact hz.2.2.2.1) (by rw [hr]; exact hz.2.2.2.2)
      hz.1 hz.2.1
  exact h3.congr fun z _ => rfl

/-- **Semialgebraic Hardt from a semialgebraic level-preserving triangulation.** -/
theorem hardt_of_rtri_sa {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}
    {r : (Fin m → ℝ) →L[ℝ] ℝ} {ρ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    {T : ι → Set (Fin n → ℝ)} {Φ : (Fin m → ℝ) → (Fin n → ℝ)} (h : RTri K r ρ S T Φ)
    (hΦ : SAOn K.space Φ) (hρ : SA U ρ) :
    ∃ b > 0, ∃ H : ℝ → (Fin n → ℝ) → (Fin n → ℝ),
      SAOn {z : ℝ × (Fin n → ℝ) | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b}
        (fun z => H z.1 z.2) ∧
      ContinuousOn (fun z : ℝ × (Fin n → ℝ) => H z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b} ∧
      ∀ y ∈ S, 0 < ρ y → ρ y < b → H (ρ y) y = y ∧
        ∀ t, 0 < t → t < b → H t y ∈ S ∧ ρ (H t y) = t ∧ H (ρ y) (H t y) = y ∧
          ∀ i, (H t y ∈ T i ↔ y ∈ T i) := by
  obtain ⟨b, hb, hgap, hc, hH⟩ := hardt_of_rtri' h
  exact ⟨b, hb, hardtH K r Φ, saOn_hardtH h hΦ hρ hgap, hc, hH⟩

end SemialgMoments.Families.OMin
