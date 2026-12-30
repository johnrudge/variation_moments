module

public import SemialgMoments.Families.PolyShear

/-!
# Level-preserving triangulations: statement and base case

Hardt over `(0, ε)`, stage H10.

* `RTri.map`: transport of a level-preserving triangulation along an injective continuous map.
* `LTP n`: every compact semialgebraic `S ⊆ ℝⁿ⁺¹`, with finitely many semialgebraic `T i`, has a
  level-preserving triangulation of `S ∩ {0 ≤ x₀ ≤ ε}` adapted to the `T i`, for some `ε > 0`. Combined with `hardt_of_rtri` this is Hardt over `(0, ε)`.
* **`ltp_zero`**: the case `n = 0`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}

/-- **Transport of a level-preserving triangulation.** -/
theorem RTri.map {Y' : Type*} [TopologicalSpace Y'] {K : Geometry.SimplicialComplex ℝ E}
    {r : E →L[ℝ] ℝ} {ρ : Y → ℝ} {S : Set Y} {T : ι → Set Y} {Φ : E → Y}
    (h : RTri K r ρ S T Φ) {g : Y → Y'} (hg : Continuous g) (hgi : Function.Injective g)
    {ρ' : Y' → ℝ} (hρ : ∀ y ∈ S, ρ' (g y) = ρ y) {T' : ι → Set Y'}
    (hT : ∀ i, ∀ y ∈ S, (g y ∈ T' i ↔ y ∈ T i)) : RTri K r ρ' (g '' S) T' (g ∘ Φ) := by
  have hmem : ∀ p ∈ K.space, Φ p ∈ S := fun p hp => h.img ▸ mem_image_of_mem Φ hp
  refine ⟨h.fin, hg.comp_continuousOn h.cont, fun p hp q hq he => h.inj hp hq (hgi he), ?_,
    fun p hp => ?_, fun i s hs p hp q hq => ?_⟩
  · rw [image_comp, h.img]
  · simp only [Function.comp]; rw [hρ _ (hmem p hp), h.pres p hp]
  · have hp' : p ∈ K.space := Geometry.SimplicialComplex.mem_space_iff.2
      ⟨s, hs, openSimplex_subset_convexHull s hp⟩
    have hq' : q ∈ K.space := Geometry.SimplicialComplex.mem_space_iff.2
      ⟨s, hs, openSimplex_subset_convexHull s hq⟩
    simp only [Function.comp]
    rw [hT i _ (hmem p hp'), hT i _ (hmem q hq')]
    exact h.adapt i s hs p hp q hq

/-- The empty simplicial complex. -/
def emptyCx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Geometry.SimplicialComplex ℝ E where
  faces := ∅
  isRelLowerSet_faces := fun _ h => h.elim
  indep := fun h => h.elim
  inter_subset_convexHull := fun h => h.elim

theorem emptyCx_space : (emptyCx E).space = ∅ := by
  ext p; simp [Geometry.SimplicialComplex.mem_space_iff, emptyCx]

/-- The empty set has a level-preserving triangulation. -/
theorem rtri_empty (r : E →L[ℝ] ℝ) (ρ : Y → ℝ) (T : ι → Set Y) (Φ : E → Y) :
    RTri (emptyCx E) r ρ ∅ T Φ := by
  refine ⟨by simp [emptyCx], by simp [emptyCx_space], by simp [emptyCx_space], by
    simp [emptyCx_space], by simp [emptyCx_space], fun i s hs => absurd hs (by simp [emptyCx])⟩

/-- Finitely many semialgebraic subsets of `ℝ` are each constant on some `(0, ε]`. -/
theorem exists_eps_const {ι : Type*} [Finite ι] (s : ι → Set ℝ)
    (hs : ∀ i, SA U fun x : ℝ => x ∈ s i) :
    ∃ ε > 0, ∀ i, Set.Ioc 0 ε ⊆ s i ∨ Disjoint (Set.Ioc 0 ε) (s i) := by
  classical
  set F := ⋃ i, frontier (s i)
  have hF : F.Finite := Set.finite_iUnion fun i => frontier_finite (hs i)
  set P := (hF.inter_of_left (Set.Ioi 0)).toFinset
  obtain ⟨ε, hε, hP⟩ : ∃ ε > 0, ∀ x ∈ F, 0 < x → ε < x := by
    by_cases hne : P.Nonempty
    · refine ⟨P.min' hne / 2, ?_, fun x hx hx0 => ?_⟩
      · have := (Set.Finite.mem_toFinset _).1 (P.min'_mem hne)
        exact half_pos this.2
      · have := P.min'_le x ((Set.Finite.mem_toFinset _).2 ⟨hx, hx0⟩)
        have h0 := (Set.Finite.mem_toFinset _).1 (P.min'_mem hne)
        linarith [h0.2]
    · refine ⟨1, one_pos, fun x hx hx0 => absurd ⟨x, (Set.Finite.mem_toFinset _).2 ⟨hx, hx0⟩⟩ hne⟩
  refine ⟨ε, hε, fun i => ?_⟩
  have hnf : ∀ z ∈ Set.Ioc 0 ε, z ∉ frontier (s i) := fun z hz hzf =>
    absurd (hP z (mem_iUnion.2 ⟨i, hzf⟩) hz.1) (not_lt.2 hz.2)
  by_cases hεs : ε ∈ s i
  · left
    intro z hz
    exact (mem_iff_of_preconnected isPreconnected_Ioc hnf ⟨hε, le_rfl⟩ hz).1 hεs
  · right
    rw [Set.disjoint_left]
    intro z hz hzs
    exact hεs ((mem_iff_of_preconnected isPreconnected_Ioc hnf hz ⟨hε, le_rfl⟩).1 hzs)

/-- **Level-preserving triangulation in dimension `n + 1`.** -/
def LTP (n : ℕ) : Prop :=
  ∀ (S : Set (Fin (n + 1) → ℝ)) {ι : Type} [Finite ι] (T : ι → Set (Fin (n + 1) → ℝ)),
    IsCompact S → SA U (fun x => x ∈ S) → (∀ i, SA U fun x => x ∈ T i) →
    ∃ ε > 0, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : DecidableEq E)
      (K : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) (Φ : E → (Fin (n + 1) → ℝ)),
      RTri K ℓ (fun x => x 0) (S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε}) T Φ

theorem openSimplex_singleton_eq {v p : E} (hp : p ∈ openSimplex ({v} : Finset E)) : p = v := by
  obtain ⟨w, -, h1, rfl⟩ := hp
  rw [Finset.sum_singleton] at h1 ⊢
  rw [h1, one_smul]

theorem openSimplex_pair_real {ε : ℝ} (hε : 0 < ε) {p : ℝ}
    (hp : p ∈ openSimplex ({0, ε} : Finset ℝ)) : 0 < p ∧ p < ε := by
  obtain ⟨w, h0, h1, rfl⟩ := hp
  have hne : (0 : ℝ) ∉ ({ε} : Finset ℝ) := by simp [hε.ne]
  rw [Finset.sum_pair hε.ne] at h1 ⊢
  have a := h0 0 (by simp)
  have b := h0 ε (by simp)
  simp only [smul_eq_mul, mul_zero, zero_add]
  constructor
  · exact mul_pos b hε
  · nlinarith

/-- The embedding `ℝ → ℝ¹`. -/
def e1 : ℝ ≃ₜ (Fin 1 → ℝ) where
  toFun t := fun _ => t
  invFun x := x 0
  left_inv t := rfl
  right_inv x := funext fun i => by rw [Subsingleton.elim i 0]
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

/-- The base case with the triangulation `e1` exhibited. -/
theorem ltp_zero' (S : Set (Fin 1 → ℝ)) {ι : Type} [Finite ι] (T : ι → Set (Fin 1 → ℝ))
    (hS : IsCompact S) (hSsa : SA U (fun x => x ∈ S)) (hT : ∀ i, SA U fun x => x ∈ T i) :
    ∃ ε > 0, ∃ K : Geometry.SimplicialComplex ℝ ℝ,
      RTri K (ContinuousLinearMap.id ℝ ℝ) (fun x => x 0) (S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε}) T e1 := by
  have he : SA U fun t : ℝ => (e1 t : Fin 1 → ℝ) := by
    change SA U fun t : ℝ => (fun _ : Fin 1 => t); sadef
  set s : Option ι → Set ℝ := fun o => o.elim {t | e1 t ∈ S} fun i => {t | e1 t ∈ T i}
  have hs : ∀ o, SA U fun t : ℝ => t ∈ s o := by
    rintro (_ | i)
    · exact hSsa.comp he
    · exact (hT i).comp he
  obtain ⟨ε, hε, hconst⟩ := exists_eps_const s hs
  refine ⟨ε, hε, ?_⟩
  have hset : S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε} = e1 '' ({t | e1 t ∈ S} ∩ Set.Icc 0 ε) := by
    ext x
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hx' : e1 (x 0) = x := e1.right_inv x
      exact ⟨x 0, ⟨show e1 (x 0) ∈ S by rw [hx']; exact hx, h1, h2⟩, hx'⟩
    · rintro ⟨t, ⟨ht, h1, h2⟩, rfl⟩
      exact ⟨ht, h1, h2⟩
  have hscl : IsClosed {t | e1 t ∈ S} := hS.isClosed.preimage e1.continuous
  rcases hconst none with hsub | hdis
  · -- the segment `[0, ε]`
    have hsub' : Set.Ioc 0 ε ⊆ {t | e1 t ∈ S} := hsub
    have hIcc : Set.Icc 0 ε ⊆ {t | e1 t ∈ S} := by
      rw [← closure_Ioc hε.ne]; exact closure_minimal hsub' hscl
    have hindep : AffineIndependent ℝ ((↑) : ({0, ε} : Finset ℝ) → ℝ) := by
      have h := (affineIndependent_of_ne ℝ hε.ne).range
      have heq : Set.range ![(0 : ℝ), ε] = ↑({0, ε} : Finset ℝ) := by
        ext x; simp [eq_comm, or_comm]
      rw [heq] at h; exact h
    set K := simplexComplex ({0, ε} : Finset ℝ) hindep
    have hsp : K.space = Set.Icc 0 ε := by
      rw [simplexComplex_space _ hindep ⟨0, by simp⟩, Finset.coe_pair,
        convexHull_pair, segment_eq_Icc hε.le]
    refine ⟨K, ⟨?_, e1.continuous.continuousOn,
      e1.injective.injOn, ?_, fun p _ => rfl, ?_⟩⟩
    · exact (Finset.powerset ({0, ε} : Finset ℝ)).finite_toSet.subset fun t ht =>
        Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)
    · rw [hsp, hset, Set.inter_eq_right.2 hIcc]
    · intro i t ht p hp q hq
      obtain ⟨htne, hts⟩ := ht
      have hcase : (0 : ℝ) ∈ t ∧ ε ∈ t ∨ t = {0} ∨ t = {ε} := by
        by_cases h0 : (0 : ℝ) ∈ t <;> by_cases h1 : ε ∈ t
        · exact Or.inl ⟨h0, h1⟩
        · right; left
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact h
          · rw [Finset.mem_singleton] at h; exact absurd (h ▸ hx) h1
        · right; right
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨h1, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact absurd (h ▸ hx) h0
          · exact Finset.mem_singleton.1 h
        · exfalso
          obtain ⟨x, hx⟩ := htne
          rcases Finset.mem_insert.1 (hts hx) with h | h
          · exact h0 (h ▸ hx)
          · exact h1 (Finset.mem_singleton.1 h ▸ hx)
      rcases hcase with ⟨h0, h1⟩ | rfl | rfl
      · have ht' : t = {0, ε} := subset_antisymm hts (by
          intro x hx; rcases Finset.mem_insert.1 hx with h | h
          · exact h ▸ h0
          · exact Finset.mem_singleton.1 h ▸ h1)
        subst ht'
        have hp' := openSimplex_pair_real hε hp
        have hq' := openSimplex_pair_real hε hq
        rcases hconst (some i) with h | h
        · exact iff_of_true (h ⟨hp'.1, hp'.2.le⟩) (h ⟨hq'.1, hq'.2.le⟩)
        · exact iff_of_false (Set.disjoint_left.1 h ⟨hp'.1, hp'.2.le⟩)
            (Set.disjoint_left.1 h ⟨hq'.1, hq'.2.le⟩)
      · rw [openSimplex_singleton_eq hp, openSimplex_singleton_eq hq]
      · rw [openSimplex_singleton_eq hp, openSimplex_singleton_eq hq]
  · -- at most the point `0`
    have hIcc : {t | e1 t ∈ S} ∩ Set.Icc 0 ε = {t | e1 t ∈ S} ∩ {0} := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, Set.mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨ht, h1, h2⟩
        refine ⟨ht, ?_⟩
        by_contra hne
        exact Set.disjoint_left.1 hdis ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩ ht
      · rintro ⟨ht, rfl⟩; exact ⟨ht, le_rfl, hε.le⟩
    by_cases h0 : e1 0 ∈ S
    · have hindep : AffineIndependent ℝ ((↑) : ({0} : Finset ℝ) → ℝ) := by
        haveI : Subsingleton ({0} : Finset ℝ) := ⟨fun a b => Subtype.ext (by
          rw [Finset.mem_singleton.1 a.2, Finset.mem_singleton.1 b.2])⟩
        exact affineIndependent_of_subsingleton ℝ _
      set K := simplexComplex ({0} : Finset ℝ) hindep
      have hsp : K.space = {0} := by
        rw [simplexComplex_space _ hindep ⟨0, by simp⟩, Finset.coe_singleton, convexHull_singleton]
      refine ⟨K, ⟨?_, e1.continuous.continuousOn,
        e1.injective.injOn, ?_, fun p _ => rfl, ?_⟩⟩
      · exact (Finset.powerset ({0} : Finset ℝ)).finite_toSet.subset fun t ht =>
          Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)
      · rw [hsp, hset, hIcc, Set.inter_eq_right.2 (by
          rintro t rfl; exact h0)]
      · intro i t ht p hp q hq
        obtain ⟨htne, hts⟩ := ht
        have : t = {0} := (Finset.subset_singleton_iff.1 hts).resolve_left htne.ne_empty
        subst this
        rw [openSimplex_singleton_eq hp, openSimplex_singleton_eq hq]
    · have hempty : S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε} = ∅ := by
        rw [hset, hIcc]
        have : {t | e1 t ∈ S} ∩ {0} = ∅ := by
          ext t; simp only [mem_inter_iff, mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          rintro ht rfl; exact h0 ht
        rw [this, Set.image_empty]
      rw [hempty]
      exact ⟨emptyCx ℝ, rtri_empty _ _ _ _⟩

/-- **The base case `n = 0`.** -/
theorem ltp_zero : LTP 0 := by
  intro S ι _ T hS hSsa hT
  obtain ⟨ε, hε, K, hK⟩ := ltp_zero' S T hS hSsa hT
  exact ⟨ε, hε, ℝ, inferInstance, inferInstance, inferInstance, K, _, _, hK⟩

/-- **Hardt over `(0, b)` from `LTP`.** For a compact semialgebraic `S ⊆ ℝⁿ⁺¹` and semialgebraic
`T i` there are `b > 0` and a jointly continuous family `H t` of maps. Each `H t` restricts to a
homeomorphism of pairs from `(S, T i) ∩ {x₀ = t₀}` onto `(S, T i) ∩ {x₀ = t}` for
`0 < t₀, t < b`, with inverse `H t₀`, and `H t₀` is the identity there. -/
theorem hardt_of_ltp {n : ℕ} (hL : LTP n) {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) :
    ∃ b > 0, ∃ H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) => H z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < z.2 0 ∧ z.2 0 < b} ∧
      ∀ y ∈ S, 0 < y 0 → y 0 < b → H (y 0) y = y ∧
        ∀ t, 0 < t → t < b → H t y ∈ S ∧ H t y 0 = t ∧ H (y 0) (H t y) = y ∧
          ∀ i, (H t y ∈ T i ↔ y ∈ T i) := by
  obtain ⟨ε, hε, E, _, _, _, K, ℓ, Φ, hR⟩ := hL S T hS hSsa hT
  obtain ⟨b, hb, H, hHc, hH⟩ := hardt_of_rtri hR
  set S' := S ∩ {x : Fin (n + 1) → ℝ | 0 ≤ x 0 ∧ x 0 ≤ ε}
  have hS'S : S' ⊆ S := inter_subset_left
  -- below `ε` the two sets agree
  have hSS' : ∀ y ∈ S, 0 < y 0 → y 0 ≤ ε → y ∈ S' := fun y hy h1 h2 => ⟨hy, h1.le, h2⟩
  refine ⟨min b ε, lt_min hb hε, H, hHc.mono fun z hz => ⟨hz.1, hz.2.1.trans_le (min_le_left _ _),
    hSS' _ hz.2.2.1 hz.2.2.2.1 (hz.2.2.2.2.le.trans (min_le_right _ _)), hz.2.2.2.1,
    hz.2.2.2.2.trans_le (min_le_left _ _)⟩, fun y hy hy0 hyb => ?_⟩
  have hyS' := hSS' y hy hy0 (hyb.le.trans (min_le_right _ _))
  obtain ⟨h1, h2⟩ := hH y hyS' hy0 (hyb.trans_le (min_le_left _ _))
  refine ⟨h1, fun t ht htb => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h2 t ht (htb.trans_le (min_le_left _ _))
  exact ⟨hS'S h3, h4, h5, h6⟩

end SemialgMoments.Families.OMin
