module

public import SemialgMoments.Families.PLTriv

/-!
# Root systems over a complex and their staircase data

Hardt over `(0, ε)`, stage H2. A **root system** over a finite simplicial complex `K` gives, on
each closed face `σ`:
* functions `ξ σ 0 ≤ ⋯ ≤ ξ σ (M σ)`, continuous, and strictly increasing on the open face;
* for each proper face `τ`, monotone index maps `ψ σ τ` with `ξ σ c = ξ τ (ψ σ τ c)` on `τ`.

These are the extended root functions of a cylindrical decomposition over a triangulated base.

* **`rootData_of_rootSys`**: a root system gives `RootData` on the barycentric subdivision.
  A vertex `bary σ` gets rank `card σ`, `M σ` levels and the functions `ξ σ`. With
  `vert_homeo` this gives the vertical homeomorphism over the subdivided base.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {K : Geometry.SimplicialComplex ℝ E}

/-- A root system over `K`. -/
structure RootSys (K : Geometry.SimplicialComplex ℝ E) (M : Finset E → ℕ)
    (ψ : Finset E → Finset E → ℕ → ℕ) (ξ : Finset E → ℕ → E → ℝ) : Prop where
  cont : ∀ σ ∈ K.faces, ∀ c ≤ M σ, ContinuousOn (ξ σ c) (convexHull ℝ (↑σ : Set E))
  le : ∀ σ ∈ K.faces, ∀ c < M σ, ∀ p ∈ convexHull ℝ (↑σ : Set E), ξ σ c p ≤ ξ σ (c + 1) p
  lt : ∀ σ ∈ K.faces, ∀ c < M σ, ∀ p ∈ openSimplex σ, ξ σ c p < ξ σ (c + 1) p
  restr : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, τ ⊆ σ → τ ≠ σ → ∀ c ≤ M σ,
    ∀ p ∈ convexHull ℝ (↑τ : Set E), ξ σ c p = ξ τ (ψ σ τ c) p
  mono : ∀ σ τ, Monotone (ψ σ τ)
  comp : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, ∀ ρ ∈ K.faces, ρ ⊆ τ → ρ ≠ τ → τ ⊆ σ → τ ≠ σ →
    ∀ c, ψ τ ρ (ψ σ τ c) = ψ σ ρ c
  ψle : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, τ ⊆ σ → τ ≠ σ → ∀ c, ψ σ τ c ≤ M τ
  ψtop : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, τ ⊆ σ → τ ≠ σ → ψ σ τ (M σ) = M τ
  ψzero : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, τ ⊆ σ → τ ≠ σ → ψ σ τ 0 = 0

open Classical in
/-- The face of `K` whose barycentre is `v`. -/
def cellOf (K : Geometry.SimplicialComplex ℝ E) (v : E) : Finset E :=
  if h : ∃ σ ∈ K.faces, bary σ = v then h.choose else ∅

theorem cellOf_bary {σ : Finset E} (hσ : σ ∈ K.faces) : cellOf K (bary σ) = σ := by
  have h : ∃ τ ∈ K.faces, bary τ = bary σ := ⟨σ, hσ, rfl⟩
  rw [cellOf, dif_pos h]
  exact bary_injOn h.choose_spec.1 hσ h.choose_spec.2

/-- Rank of a vertex of the subdivision. -/
def rkS (K : Geometry.SimplicialComplex ℝ E) (v : E) : ℕ := (cellOf K v).card

/-- A point with positive weight on the barycentre of the top face lies in its open face. -/
theorem openSimplex_of_top_pos {F : Finset (Finset E)} (hF : IsFlag K F) {τ : Finset E}
    (hτF : τ ∈ F) (htop : ∀ σ ∈ F, σ ⊆ τ) {w : E → ℝ} (hw0 : ∀ v ∈ F.image bary, 0 ≤ w v)
    (hwτ : 0 < w (bary τ)) (hw1 : ∑ v ∈ F.image bary, w v = 1) :
    ∑ v ∈ F.image bary, w v • v ∈ openSimplex τ := by
  have hinj : Set.InjOn bary (F : Set (Finset E)) := bary_injOn.mono fun σ hσ => hF.2.1 σ hσ
  have hne : ∀ σ ∈ F, σ.Nonempty := fun σ hσ => K.nonempty_of_mem_faces (hF.2.1 σ hσ)
  set c : Finset E → ℝ := fun σ => w (bary σ)
  rw [Finset.sum_image hinj] at hw1 ⊢
  rw [sum_bary_eq htop c]
  refine ⟨fun v => ∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0, fun v hv => ?_,
    (sum_coeff_eq htop hne c).trans hw1, rfl⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ => if v ∈ σ then
    c σ * (σ.card : ℝ)⁻¹ else 0) (fun σ hσ => ?_) hτF)
  · rw [if_pos hv]
    exact mul_pos hwτ (inv_pos.2 (by exact_mod_cast (hne τ hτF).card_pos))
  · split_ifs
    · exact mul_nonneg (hw0 _ (Finset.mem_image_of_mem _ hσ))
        (inv_nonneg.2 (by exact_mod_cast (hne σ hσ).card_pos.le))
    · exact le_rfl

/-- Faces of a flag with equal cardinality are equal. -/
theorem IsFlag.eq_of_card {F : Finset (Finset E)} (hF : IsFlag K F) {σ τ : Finset E}
    (hσ : σ ∈ F) (hτ : τ ∈ F) (h : σ.card = τ.card) : σ = τ := by
  rcases hF.subset_or_subset hσ hτ with h' | h'
  · exact Finset.eq_of_subset_of_card_le h' h.ge
  · exact (Finset.eq_of_subset_of_card_le h' h.le).symm

/-- **The structure of a face of the subdivision.** -/
theorem sd_face {u : Finset E} (hu : u ∈ (subdiv K).faces) :
    ∃ F τ, IsFlag K F ∧ u = F.image bary ∧ τ ∈ F ∧ (∀ σ ∈ F, σ ⊆ τ) ∧
      Set.InjOn (rkS K) u ∧ top (rkS K) u = bary τ := by
  obtain ⟨F, hF, rfl⟩ := hu
  obtain ⟨τ, hτF, htop⟩ := hF.exists_top
  have hcell : ∀ σ ∈ F, cellOf K (bary σ) = σ := fun σ hσ => cellOf_bary (hF.2.1 σ hσ)
  have hinj : Set.InjOn (rkS K) (F.image bary : Set E) := by
    intro x hx y hy hxy
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [rkS, hcell σ hσ, hcell σ' hσ'] at hxy
    rw [hF.eq_of_card hσ hσ' hxy]
  refine ⟨F, τ, hF, rfl, hτF, htop, hinj, top_eq hinj (Finset.mem_image_of_mem _ hτF) ?_⟩
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hv
  simp only [rkS, hcell σ hσ, hcell τ hτF]
  exact Finset.card_le_card (htop σ hσ)

theorem hull_flag_sub {F : Finset (Finset E)} (hF : IsFlag K F) {τ : Finset E}
    (htop : ∀ σ ∈ F, σ ⊆ τ) :
    convexHull ℝ (↑(F.image bary) : Set E) ⊆ convexHull ℝ (↑τ : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro y hy
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact convexHull_mono (Finset.coe_subset.2 (htop σ hσ))
    (openSimplex_subset_convexHull σ (bary_mem_openSimplex (K.nonempty_of_mem_faces (hF.2.1 σ hσ))))

/-- Levels of a vertex of the subdivision. -/
def mS (K : Geometry.SimplicialComplex ℝ E) (M : Finset E → ℕ) (v : E) : ℕ := M (cellOf K v)

/-- Index maps on the subdivision. -/
def phiS (K : Geometry.SimplicialComplex ℝ E) (M : Finset E → ℕ)
    (ψ : Finset E → Finset E → ℕ → ℕ) (q p : E) (c : ℕ) : ℕ :=
  if p = q then min c (mS K M q) else ψ (cellOf K q) (cellOf K p) c

/-- Root functions on the subdivision. -/
def XiS (K : Geometry.SimplicialComplex ℝ E) (ξ : Finset E → ℕ → E → ℝ) (v : E) (c : ℕ) : E → ℝ :=
  ξ (cellOf K v) c

/-- **A root system gives staircase data on the barycentric subdivision.** -/
theorem rootData_of_rootSys {M : Finset E → ℕ} {ψ : Finset E → Finset E → ℕ → ℕ}
    {ξ : Finset E → ℕ → E → ℝ} (hR : RootSys K M ψ ξ) :
    RootData (subdiv K) (rkS K) (mS K M) (phiS K M ψ) (XiS K ξ) := by
  -- common facts on a face of the subdivision
  have key : ∀ u ∈ (subdiv K).faces, ∃ F τ, IsFlag K F ∧ u = F.image bary ∧ τ ∈ K.faces ∧
      top (rkS K) u = bary τ ∧ cellOf K (top (rkS K) u) = τ ∧
      convexHull ℝ (↑u : Set E) ⊆ convexHull ℝ (↑τ : Set E) ∧ Set.InjOn (rkS K) u ∧
      τ ∈ F ∧ (∀ v ∈ u, cellOf K v ∈ K.faces ∧ cellOf K v ⊆ τ ∧ v = bary (cellOf K v)) ∧
      ∀ σ ∈ F, σ ⊆ τ := by
    intro u hu
    obtain ⟨F, τ, hF, rfl, hτF, htop, hinj, ht⟩ := sd_face hu
    refine ⟨F, τ, hF, rfl, hF.2.1 τ hτF, ht, by rw [ht, cellOf_bary (hF.2.1 τ hτF)],
      hull_flag_sub hF htop, hinj, hτF, fun v hv => ?_, htop⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hv
    rw [cellOf_bary (hF.2.1 σ hσ)]
    exact ⟨hF.2.1 σ hσ, htop σ hσ, rfl⟩
  -- distinct vertices of a face have distinct cells
  have hne : ∀ u ∈ (subdiv K).faces, ∀ v ∈ u, v ≠ top (rkS K) u →
      cellOf K v ≠ cellOf K (top (rkS K) u) := by
    intro u hu v hv hvt hc
    obtain ⟨F, τ, hF, rfl, hτ, ht, hct, -, -, hτF, hv', -⟩ := key u hu
    apply hvt
    rw [(hv' v hv).2.2, hc, hct, ht]
  refine ⟨fun u hu => ?_, fun u hu c hc => ?_, fun u hu c hc p hp => ?_,
    fun u hu c hc p hp hpos => ?_, fun u hu w hwu hw htw c hc p hp => ?_, fun u hu v hv c => ?_,
    fun u hu v hv => ?_⟩
  · -- flag data
    obtain ⟨F, τ, hF, rfl, hτ, ht, hct, -, hinj, hτF, hv', -⟩ := key u hu
    refine ⟨hinj, fun p q => ?_, fun p hp q hq r hr hpq hqr c => ?_⟩
    · intro a b hab
      simp only [phiS]
      split_ifs
      · exact min_le_min_right _ hab
      · exact hR.mono _ _ hab
    · have hpq' : p ≠ q := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
      have hqr' : q ≠ r := fun h => by rw [h] at hqr; exact lt_irrefl _ hqr
      have hpr' : p ≠ r := fun h => by rw [h] at hpq; exact lt_irrefl _ (hpq.trans hqr)
      simp only [phiS, if_neg hpq', if_neg hqr', if_neg hpr']
      obtain ⟨hpF, -, hpb⟩ := hv' p hp
      obtain ⟨hqF, -, hqb⟩ := hv' q hq
      obtain ⟨hrF, -, hrb⟩ := hv' r hr
      -- the cells form a chain, ordered by rank
      have hch : ∀ x ∈ F.image bary, ∀ y ∈ F.image bary, rkS K x < rkS K y →
          cellOf K x ⊆ cellOf K y ∧ cellOf K x ≠ cellOf K y := by
        intro x hx y hy hxy
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 hy
        simp only [rkS, cellOf_bary (hF.2.1 σ hσ), cellOf_bary (hF.2.1 σ' hσ')] at hxy ⊢
        rcases hF.subset_or_subset hσ hσ' with h | h
        · exact ⟨h, fun he => by rw [he] at hxy; exact lt_irrefl _ hxy⟩
        · exact absurd (Finset.card_le_card h) (not_le.2 hxy)
      obtain ⟨h1, h1'⟩ := hch p hp q hq hpq
      obtain ⟨h2, h2'⟩ := hch q hq r hr hqr
      exact hR.comp _ hrF _ hqF _ hpF h1 h1' h2 h2' c
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, hsub, -, -, -, -⟩ := key u hu
    simp only [XiS, mS] at hc ⊢
    rw [hct] at hc ⊢
    exact (hR.cont τ hτ c hc).mono hsub
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, hsub, -, -, -, -⟩ := key u hu
    simp only [XiS, mS] at hc ⊢
    rw [hct] at hc ⊢
    exact hR.le τ hτ c hc p (hsub hp)
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, hsub, -, hτF, -, htop⟩ := key u hu
    simp only [XiS, mS] at hc ⊢
    rw [hct] at hc ⊢
    obtain ⟨h0, h1, hx⟩ := bc_spec hp
    have hmem := openSimplex_of_top_pos hF hτF htop h0 (by rw [← ht]; exact hpos) h1
    rw [hx] at hmem
    exact hR.lt τ hτ c hc p hmem
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, -, hinj, hτF, hv', -⟩ := key u hu
    have hwf := (subdiv K).down_closed hu hwu hw
    obtain ⟨F', τ', hF', rfl, hτ', ht', hct', hsub', -, -, -, -⟩ := key _ hwf
    have htw' : top (rkS K) (F'.image bary) ∈ F.image bary := hwu (top_mem hw)
    obtain ⟨-, hcs, -⟩ := hv' _ htw'
    have hcne := hne _ hu _ htw' htw
    simp only [XiS, mS, phiS, if_neg htw] at hc ⊢
    rw [hct] at hc hcne ⊢
    rw [hct'] at hcs hcne ⊢
    exact hR.restr τ hτ τ' hτ' hcs hcne c hc p (hsub' hp)
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, -, hinj, hτF, hv', -⟩ := key u hu
    simp only [phiS]
    split_ifs with hvt
    · rw [hvt]; exact min_le_right _ _
    · obtain ⟨hvF, hvs, -⟩ := hv' v hv
      have hcne := hne _ hu _ hv hvt
      simp only [mS]
      rw [hct] at hcne ⊢
      exact hR.ψle τ hτ _ hvF hvs hcne c
  · obtain ⟨F, τ, hF, rfl, hτ, ht, hct, -, hinj, hτF, hv', -⟩ := key u hu
    simp only [phiS]
    split_ifs with hvt
    · rw [hvt, min_self]
    · obtain ⟨hvF, hvs, -⟩ := hv' v hv
      have hcne := hne _ hu _ hv hvt
      simp only [mS]
      rw [hct] at hcne ⊢
      exact hR.ψtop τ hτ _ hvF hvs hcne

theorem phiS_zero {M : Finset E → ℕ} {ψ : Finset E → Finset E → ℕ → ℕ}
    {ξ : Finset E → ℕ → E → ℝ} (hR : RootSys K M ψ ξ) :
    ∀ u ∈ (subdiv K).faces, ∀ v ∈ u, phiS K M ψ (top (rkS K) u) v 0 = 0 := by
  intro u hu v hv
  obtain ⟨F, τ, hF, rfl, hτF, htop, hinj, ht⟩ := sd_face hu
  simp only [phiS]
  split_ifs with hvt
  · exact Nat.zero_min _
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hv
    rw [ht, cellOf_bary (hF.2.1 σ hσ), cellOf_bary (hF.2.1 τ hτF)]
    refine hR.ψzero τ (hF.2.1 τ hτF) σ (hF.2.1 σ hσ) (htop σ hσ) fun he => hvt ?_
    rw [ht, he]

/-- **The vertical homeomorphism over a subdivided base**, from a root system. -/
theorem vert_homeo_rootSys (hK : K.faces.Finite) {M : Finset E → ℕ}
    {ψ : Finset E → Finset E → ℕ → ℕ} {ξ : Finset E → ℕ → E → ℝ} (hR : RootSys K M ψ ξ)
    (hM : ∀ σ, 0 < M σ) {h : ℕ → E → ℝ} (hh : ∀ v, StrictMono fun c => h c v) :
    IsCompact (Gen.region (subdiv K) h (mS K M)) ∧
      ContinuousOn (vmap (subdiv K) (rkS K) (phiS K M ψ) (XiS K ξ) h (mS K M))
        (Gen.region (subdiv K) h (mS K M)) ∧
      InjOn (vmap (subdiv K) (rkS K) (phiS K M ψ) (XiS K ξ) h (mS K M))
        (Gen.region (subdiv K) h (mS K M)) ∧
      vmap (subdiv K) (rkS K) (phiS K M ψ) (XiS K ξ) h (mS K M) ''
        Gen.region (subdiv K) h (mS K M) = actRegion (subdiv K) (rkS K) (mS K M) (XiS K ξ) :=
  vert_homeo (rootData_of_rootSys hR) hh (phiS_zero hR) (fun v => hM _) (subdiv_finite hK)
    (fun ℓ v => (hh v).monotone (Nat.le_succ ℓ))

end SemialgMoments.Families.OMin
