module

public import SemialgMoments.Families.HardtSA

/-!
# Global semialgebraicity of the ingredients of the vertical map

Stage S4, in `ℝᵐ = Fin m → ℝ`.

* `sa_extendFrom`: the extension `extendFrom A f` of a semialgebraic `f` is semialgebraic
  (with its junk values, which are constants).
* `sa_openSimplex`, `sa_bc`.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m : ℕ}

theorem extendFrom_out {A : Set (Fin m → ℝ)} (f : (Fin m → ℝ) → ℝ) {x : Fin m → ℝ}
    (hx : x ∉ closure A) : extendFrom A f x = @lim ℝ _ ⟨0⟩ ⊥ := by
  have h : 𝓝[A] x = ⊥ := by
    rwa [← notMem_closure_iff_nhdsWithin_eq_bot]
  simp only [extendFrom, limUnder, h, Filter.map_bot]

theorem extendFrom_of_tendsto {A : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hx : x ∈ closure A) {y : ℝ} (hy : Tendsto f (𝓝[A] x) (𝓝 y)) : extendFrom A f x = y := by
  haveI : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨y, hy⟩) hy

theorem extendFrom_of_not {A : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (h : ¬ ∃ y, Tendsto f (𝓝[A] x) (𝓝 y)) :
    extendFrom A f x = Classical.choice (⟨0⟩ : Nonempty ℝ) :=
  @limUnder_of_not_tendsto _ _ _ ⟨f x⟩ _ _ h

theorem tendsto_iff_box {A : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} {y : ℝ} :
    Tendsto f (𝓝[A] x) (𝓝 y) ↔ ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x', x' ∈ A →
      (∀ i, |x' i - x i| < δ) → |f x' - y| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε hε => ?_
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x' hx' hd => ?_⟩
    have := h hx' ((dist_pi_lt_iff hδ).2 fun i => by rw [Real.dist_eq]; exact hd i)
    rwa [Real.dist_eq] at this
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun {x'} hx' hd => ?_⟩
    rw [Real.dist_eq]
    exact h x' hx' fun i => by
      have := (dist_pi_lt_iff hδ).1 hd i; rwa [Real.dist_eq] at this

theorem mem_closure_box' {A : Set (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ closure A ↔ ∀ δ : ℝ, δ > 0 → ∃ x', x' ∈ A ∧ ∀ i, |x' i - x i| < δ := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun δ hδ => ⟨fun ⟨x', hx', hd⟩ => ⟨x', hx', fun i => ?_⟩,
    fun ⟨x', hx', hd⟩ => ⟨x', hx', ?_⟩⟩
  · have := (dist_pi_lt_iff hδ).1 (by rwa [dist_comm] at hd) i; rwa [Real.dist_eq] at this
  · rw [dist_comm]; exact (dist_pi_lt_iff hδ).2 fun i => by rw [Real.dist_eq]; exact hd i

/-- **`extendFrom` of a semialgebraic function is semialgebraic.** -/
theorem sa_extendFrom {A : Set (Fin m → ℝ)} (hA : SA U fun x => x ∈ A) {f : (Fin m → ℝ) → ℝ}
    (hf : SA U f) : SA U (extendFrom A f) := by
  set c₁ : ℝ := @lim ℝ _ ⟨0⟩ ⊥
  set c₀ : ℝ := Classical.choice (⟨0⟩ : Nonempty ℝ)
  refine SA.of_iff (fun x y =>
    (¬ (∀ δ : ℝ, δ > 0 → ∃ x', x' ∈ A ∧ ∀ i, |x' i - x i| < δ) ∧ y = c₁) ∨
    ((∀ δ : ℝ, δ > 0 → ∃ x', x' ∈ A ∧ ∀ i, |x' i - x i| < δ) ∧
      (∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x', x' ∈ A → (∀ i, |x' i - x i| < δ) →
        |f x' - y| < ε)) ∨
    ((∀ δ : ℝ, δ > 0 → ∃ x', x' ∈ A ∧ ∀ i, |x' i - x i| < δ) ∧
      (¬ ∃ y', ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x', x' ∈ A → (∀ i, |x' i - x i| < δ) →
        |f x' - y'| < ε) ∧ y = c₀)) (by sadef) fun x y => ?_
  simp only [← mem_closure_box', ← tendsto_iff_box]
  constructor
  · rintro rfl
    by_cases hx : x ∈ closure A
    · by_cases ht : ∃ y', Tendsto f (𝓝[A] x) (𝓝 y')
      · obtain ⟨y', hy'⟩ := ht
        right; left
        rw [extendFrom_of_tendsto hx hy']; exact ⟨hx, hy'⟩
      · right; right; exact ⟨hx, ht, extendFrom_of_not ht⟩
    · left; exact ⟨hx, extendFrom_out f hx⟩
  · rintro (⟨hx, rfl⟩ | ⟨hx, ht⟩ | ⟨hx, ht, rfl⟩)
    · exact extendFrom_out f hx
    · exact extendFrom_of_tendsto hx ht
    · exact extendFrom_of_not ht

/-! ## Simplices and barycentric coordinates -/

theorem mem_openSimplex_iff_F {s : Finset (Fin m → ℝ)} {p : Fin m → ℝ} :
    p ∈ openSimplex s ↔
      ∃ μ : Fin s.card → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • vx s i = p := by
  constructor
  · rintro ⟨w, hw0, hw1, hw2⟩
    exact ⟨fun i => w (vx s i), fun i => hw0 _ (vx_mem s i), (sum_vx s w) ▸ hw1,
      (sum_vx s (fun y => w y • y)) ▸ hw2⟩
  · rintro ⟨μ, h0, h1, h2⟩
    refine ⟨wOf s μ, fun v hv => by unfold wOf; rw [dite_eq_left hv]; exact h0 _, ?_, ?_⟩
    · rw [sum_vx s]; simp only [wOf_vx]; exact h1
    · rw [sum_vx s (fun y => wOf s μ y • y)]; simp only [wOf_vx]; exact h2

theorem sa_openSimplex (s : Finset (Fin m → ℝ)) : SA U fun p => p ∈ openSimplex s := by
  have : (fun p => p ∈ openSimplex s) = fun p =>
      ∃ μ : Fin s.card → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • vx s i = p :=
    funext fun p => propext mem_openSimplex_iff_F
  rw [this]; sadef

theorem sa_bc {u : Finset (Fin m → ℝ)} (hu : AffineIndependent ℝ ((↑) : u → Fin m → ℝ))
    (v : Fin m → ℝ) : SA U fun p => bc u p v := by
  by_cases hv : v ∈ u
  · set i₀ := u.equivFin ⟨v, hv⟩
    have hvi : vx u i₀ = v := by simp [vx, i₀]
    refine SA.of_iff (fun p y => (∃ μ : Fin u.card → ℝ, ((∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
        ∑ i, μ i • vx u i = p) ∧ y = μ i₀) ∨ ((¬ ∃ μ : Fin u.card → ℝ, (∀ i, 0 ≤ μ i) ∧
        ∑ i, μ i = 1 ∧ ∑ i, μ i • vx u i = p) ∧ y = 0)) (by sadef) fun p y => ?_
    change bc u p v = y ↔ (∃ μ, IsCoordF u p μ ∧ y = μ i₀) ∨ ((¬ ∃ μ, IsCoordF u p μ) ∧ y = 0)
    constructor
    · rintro rfl
      by_cases hp : ∃ μ, IsCoordF u p μ
      · obtain ⟨μ, hμ⟩ := hp
        exact Or.inl ⟨μ, hμ, by rw [← hvi, bc_of_F hu hμ]⟩
      · refine Or.inr ⟨hp, ?_⟩
        have : ¬ ∃ μ, IsCoord u p μ := fun ⟨μ, hμ⟩ =>
          hp (mem_convexHull_iff_F.1 (Finset.mem_convexHull'.2 ⟨μ, hμ⟩))
        simp [bc, this]
    · rintro (⟨μ, hμ, rfl⟩ | ⟨hp, rfl⟩)
      · rw [← hvi, bc_of_F hu hμ]
      · have : ¬ ∃ μ, IsCoord u p μ := fun ⟨μ, hμ⟩ =>
          hp (mem_convexHull_iff_F.1 (Finset.mem_convexHull'.2 ⟨μ, hμ⟩))
        simp [bc, this]
  · have : (fun p => bc u p v) = fun _ => 0 := funext fun p => bc_of_notMem hv
    rw [this]; sadef

end SemialgMoments.Families.OMin
