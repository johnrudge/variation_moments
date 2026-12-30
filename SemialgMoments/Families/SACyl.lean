module

public import SemialgMoments.Families.SAVert
public import SemialgMoments.Families.CylHyps
public import SemialgMoments.Families.CellN

/-!
# The cylindrical step is semialgebraic

Stage S7, in `ℝᵐ`. If the base triangulation `Ψ` and the roots are semialgebraic, so is the
triangulation `Θ z = (Ψ z.1, cylV K k rt B z.1 z.2)` of the cylindrical step: **`saOn_cyl`**.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m n : ℕ}

theorem extendFrom_congr_on {A : Set (Fin m → ℝ)} {f g : (Fin m → ℝ) → ℝ}
    (he : ∀ x ∈ A, f x = g x) : extendFrom A f = extendFrom A g := by
  funext x
  have hev : f =ᶠ[𝓝[A] x] g := eventually_nhdsWithin_of_forall he
  by_cases hx : x ∈ closure A
  · by_cases ht : ∃ y, Tendsto f (𝓝[A] x) (𝓝 y)
    · obtain ⟨y, hy⟩ := ht
      rw [extendFrom_of_tendsto hx hy, extendFrom_of_tendsto hx ((tendsto_congr' hev).1 hy)]
    · have ht' : ¬ ∃ y, Tendsto g (𝓝[A] x) (𝓝 y) := fun ⟨y, hy⟩ =>
        ht ⟨y, (tendsto_congr' hev).2 hy⟩
      rw [extendFrom_of_not ht, extendFrom_of_not ht']
  · rw [extendFrom_out f hx, extendFrom_out g hx]

/-- `extendFrom A f` is semialgebraic if `f` is semialgebraic on `A`. -/
theorem sa_extendFromOn {A : Set (Fin m → ℝ)} (hA : SA U fun x => x ∈ A)
    {f : (Fin m → ℝ) → ℝ} (hf : SAOn A f) : SA U (extendFrom A f) := by
  classical
  set g : (Fin m → ℝ) → ℝ := fun x => if x ∈ A then f x else 0
  have hg : SA U g := by
    refine SA.of_iff (fun x y => (x ∈ A ∧ f x = y) ∨ (x ∉ A ∧ y = 0)) ?_ fun x y => ?_
    · have := hf; unfold SAOn at this; sadef
    · by_cases hx : x ∈ A <;> simp [g, hx, eq_comm]
  rw [extendFrom_congr_on (g := g) fun x hx => by simp [g, hx]]
  exact sa_extendFrom hA hg

theorem cellOf_mem_or (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    cellOf K v ∈ K.faces ∨ cellOf K v = ∅ := by
  unfold cellOf; split_ifs with h
  · exact Or.inl h.choose_spec.1
  · exact Or.inr rfl

theorem openSimplex_empty' : openSimplex (∅ : Finset (Fin m → ℝ)) = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]
  rintro ⟨w, -, h1, -⟩; simp at h1

theorem sa_xiR {k : Finset (Fin m → ℝ) → ℕ} {rt : Finset (Fin m → ℝ) → ℕ → (Fin m → ℝ) → ℝ}
    (B : ℝ) (σ : Finset (Fin m → ℝ)) (hrt : ∀ c, SAOn (openSimplex σ) (rt σ c)) (c : ℕ) :
    SA U (xiR k rt B σ c) := by
  unfold xiR
  split_ifs
  · sadef
  · exact sa_extendFromOn (sa_openSimplex σ) (hrt c)
  · sadef

theorem sa_XiS {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {k : Finset (Fin m → ℝ) → ℕ}
    {rt : Finset (Fin m → ℝ) → ℕ → (Fin m → ℝ) → ℝ} (B : ℝ)
    (hrt : ∀ σ ∈ K.faces, ∀ c, SAOn (openSimplex σ) (rt σ c)) (v : Fin m → ℝ) (c : ℕ) :
    SA U (XiS K (xiR k rt B) v c) := by
  unfold XiS
  rcases cellOf_mem_or K v with h | h
  · exact sa_xiR B _ (hrt _ h) c
  · rw [h]
    refine sa_xiR B ∅ (fun c => ?_) c
    unfold SAOn
    simp only [openSimplex_empty', mem_empty_iff_false, false_and]
    exact SA.prop_const

/-- **The vertical map of the cylinder step is semialgebraic.** -/
theorem sa_cylV {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite)
    {F : (Fin m → ℝ) × ℝ → ℝ} {k : Finset (Fin m → ℝ) → ℕ}
    {rt : Finset (Fin m → ℝ) → ℕ → (Fin m → ℝ) → ℝ} {B : ℝ} (hR : RootsOn K F k rt B)
    (hrt : ∀ σ ∈ K.faces, ∀ c, SAOn (openSimplex σ) (rt σ c)) :
    SA U fun z : (Fin m → ℝ) × ℝ => cylV K k rt B z.1 z.2 :=
  sa_V (subdiv_finite hK) (rootData_of_rootSys (rootSys_of_roots hR))
    (fun v => Nat.strictMono_cast) fun _ _ v _ c => sa_XiS B hrt v c

/-- **The triangulation of the cylinder step is semialgebraic.** -/
theorem saOn_cyl {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} (hK : K.faces.Finite)
    {Ψ : (Fin m → ℝ) → (Fin n → ℝ)} (hΨ : SAOn K.space Ψ)
    {F : (Fin m → ℝ) × ℝ → ℝ} {k : Finset (Fin m → ℝ) → ℕ}
    {rt : Finset (Fin m → ℝ) → ℕ → (Fin m → ℝ) → ℝ} {B : ℝ} (hR : RootsOn K F k rt B)
    (hrt : ∀ σ ∈ K.faces, ∀ c, SAOn (openSimplex σ) (rt σ c))
    {D : Set ((Fin m → ℝ) × ℝ)} (hD : SA U fun z => z ∈ D) (hDK : ∀ z ∈ D, z.1 ∈ K.space) :
    SAOn D fun z => (Ψ z.1, cylV K k rt B z.1 z.2) := by
  refine SAOn.prodMk ?_ (SemialgMoments.Families.OMin.SA.saOn (sa_cylV hK hR hrt) hD)
  exact (SA.saOn (f := fun z : (Fin m → ℝ) × ℝ => z.1) (by sadef) hD).comp hΨ hDK

end SemialgMoments.Families.OMin
