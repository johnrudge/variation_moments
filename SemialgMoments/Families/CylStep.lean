module

public import SemialgMoments.Families.Subcx

/-!
# The cylindrical step of the level-preserving triangulation

Hardt over `(0, ε)`, stage H6. Let `Ψ : |K| → Y` be a continuous injection of a finite complex.
Suppose a `RootsOn` datum over `K` gives roots `rt σ c` over each open simplex. Let `S ⊆ Y × ℝ`
be closed, lying over `Ψ(|K|)` within height `B`. Suppose every graph of a root and every
band between consecutive roots (with box levels `∓(B + 1)`) lies in `S` or misses it, and
likewise for sets `T i`.

* **`cyl_rtri`**: then `S` has a triangulation `Θ` from a subcomplex of the staircase complex
  over the barycentric subdivision of `K`. It is adapted to the `T i` and carries
  `ℓ ∘ fst` to `ρ ∘ fst`. In particular a level-preserving triangulation of the base lifts to one
  of `S`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}

/-- The graph of `f` over the open simplex `σ`, pushed forward by `Ψ`. -/
def grS (Ψ : E → Y) (f : E → ℝ) (σ : Finset E) : Set (Y × ℝ) :=
  {w | ∃ x ∈ openSimplex σ, w = (Ψ x, f x)}

/-- The open band between `lo` and `hi` over the open simplex `σ`, pushed forward by `Ψ`. -/
def bdS (Ψ : E → Y) (lo hi : E → ℝ) (σ : Finset E) : Set (Y × ℝ) :=
  {w | ∃ x ∈ openSimplex σ, w.1 = Ψ x ∧ lo x < w.2 ∧ w.2 < hi x}

/-- A set is adapted to `A` if it lies in `A` or misses it. -/
def Adp (C A : Set (Y × ℝ)) : Prop := C ⊆ A ∨ Disjoint C A

variable {K : Geometry.SimplicialComplex ℝ E}

/-- An open simplex of the subdivision lies in the open face of its top cell. -/
theorem sd_open_sub {u : Finset E} (hu : u ∈ (subdiv K).faces) :
    cellOf K (top (rkS K) u) ∈ K.faces ∧ openSimplex u ⊆ openSimplex (cellOf K (top (rkS K) u)) := by
  obtain ⟨F, τ, hF, rfl, hτF, htop, -, ht⟩ := sd_face hu
  rw [ht, cellOf_bary (hF.2.1 τ hτF)]
  exact ⟨hF.2.1 τ hτF, openSimplex_flag_subset hF hτF htop⟩

/-- The vertical map of the cylinder step, explicitly. -/
def cylV (K : Geometry.SimplicialComplex ℝ E) (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ)
    (B : ℝ) : E → ℝ → ℝ :=
  V (subdiv K) (rkS K) (phiS K (fun σ => k σ + 1) (psiR k rt B)) (XiS K (xiR k rt B))
    (fun c _ => (c : ℝ)) (mS K (fun σ => k σ + 1))

/-- `cyl_rtri` with the triangulation exhibited: `Θ z = (Ψ z.1, cylV K k rt B z.1 z.2)`. -/
theorem cyl_rtri' (hK : K.faces.Finite) {Ψ : E → Y} (hΨc : ContinuousOn Ψ K.space)
    (hΨi : InjOn Ψ K.space) {ℓ : E →L[ℝ] ℝ} {ρ : Y → ℝ} (hρ : ∀ x ∈ K.space, ρ (Ψ x) = ℓ x)
    {F : E × ℝ → ℝ} {k : Finset E → ℕ} {rt : Finset E → ℕ → E → ℝ} {B : ℝ}
    (hR : RootsOn K F k rt B) {S : Set (Y × ℝ)} (hS : IsClosed S)
    (hbox : ∀ w ∈ S, ∃ x ∈ K.space, w.1 = Ψ x ∧ |w.2| ≤ B) {T : ι → Set (Y × ℝ)}
    (hG : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (k σ),
      Adp (grS Ψ (rt σ c) σ) S ∧ ∀ i, Adp (grS Ψ (rt σ c) σ) (T i))
    (hB : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (k σ + 1),
      Adp (bdS Ψ (xiR k rt B σ (c - 1)) (xiR k rt B σ c) σ) S ∧
        ∀ i, Adp (bdS Ψ (xiR k rt B σ (c - 1)) (xiR k rt B σ c) σ) (T i)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ (E × ℝ)), (∀ z ∈ Q.space, z.1 ∈ K.space) ∧
      RTri Q (ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (fun w => ρ w.1) S T
        (fun z => (Ψ z.1, cylV K k rt B z.1 z.2)) := by
  classical
  have hRS := rootSys_of_roots hR
  have hRD := rootData_of_rootSys hRS
  set M : Finset E → ℕ := fun σ => k σ + 1
  set L := subdiv K
  set Ξ := XiS K (xiR k rt B)
  set φ := phiS K M (psiR k rt B)
  set m := mS K M
  set h : ℕ → E → ℝ := fun c _ => (c : ℝ)
  have hh : ∀ v, StrictMono fun c => h c v := fun v => Nat.strictMono_cast
  have hmono : ∀ c v, h c v ≤ h (c + 1) v := fun c v => (hh v).monotone (Nat.le_succ c)
  have hm : ∀ v, 0 < m v := fun v => Nat.succ_pos _
  have hφ0 := phiS_zero hRS
  have hLf : L.faces.Finite := subdiv_finite hK
  obtain ⟨hcpt, hvc, hvi, hvim⟩ := vert_homeo hRD hh hφ0 hm hLf hmono
  set P := Gen.stepPrism L hRD.fd h m hmono
  have hsp : P.space = Gen.region L h m := Gen.stepPrism_space hmono hRD.fd hm
  set vm := vmap L (rkS K) φ Ξ h m
  set Θ : E × ℝ → Y × ℝ := fun z => (Ψ (vm z).1, (vm z).2)
  have hLsp : L.space = K.space := subdiv_space
  -- points of the region lie over `|K|`
  have hreg : ∀ z ∈ Gen.region L h m, z.1 ∈ K.space := by
    rintro z ⟨s, hs, μ, h0, h1, hx, -, -⟩
    rw [← hLsp]
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx ▸ Finset.mem_convexHull'.2 ⟨μ, h0, h1, rfl⟩⟩
  have hvm1 : ∀ z, (vm z).1 = z.1 := fun z => rfl
  have hΘc : ContinuousOn Θ P.space := by
    rw [hsp]
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hvc)
    exact hΨc.comp continuous_fst.continuousOn fun z hz => hreg z hz
  have hΘi : InjOn Θ P.space := by
    rw [hsp]
    intro z hz z' hz' he
    have e1 : Ψ z.1 = Ψ z'.1 := congrArg Prod.fst he
    have e2 : (vm z).2 = (vm z').2 := by have := congrArg Prod.snd he; exact this
    have e1' : z.1 = z'.1 := hΨi (hreg z hz) (hreg z' hz') e1
    exact hvi hz hz' (Prod.ext (by simp only [hvm1, e1']) e2)
  -- the box levels
  have hXi0 : ∀ x, Ξ (top (rkS K) (carrier L x)) 0 x = -(B + 1) := fun x => by
    simp [Ξ, XiS, xiR]
  have hXim : ∀ x, Ξ (top (rkS K) (carrier L x)) (m (top (rkS K) (carrier L x))) x = B + 1 :=
    fun x => by simp [Ξ, XiS, xiR, m, mS, M]
  have hSsub : S ⊆ Θ '' P.space := by
    intro w hw
    obtain ⟨x, hx, hw1, hw2⟩ := hbox w hw
    have hB0 := abs_le.1 hw2
    have hact : (x, w.2) ∈ actRegion L (rkS K) m Ξ := by
      refine ⟨hLsp ▸ hx, ?_, ?_⟩
      · rw [hXi0]; linarith
      · rw [hXim]; linarith
    rw [← hvim] at hact
    obtain ⟨z, hz, hze⟩ := hact
    refine ⟨z, hsp ▸ hz, ?_⟩
    simp only [Θ, hze, ← hw1]
  -- each open face of the staircase complex maps into one cell
  have hcell : ∀ A ∈ P.faces, Disjoint (Θ '' openSimplex A) S ∨
      ∃ C : Set (Y × ℝ), Θ '' openSimplex A ⊆ C ∧ C ⊆ S ∧ ∀ i, Adp C (T i) := by
    intro A hA
    have hfin : ∀ C : Set (Y × ℝ), Θ '' openSimplex A ⊆ C → Adp C S → (∀ i, Adp C (T i)) →
        Disjoint (Θ '' openSimplex A) S ∨
          ∃ C : Set (Y × ℝ), Θ '' openSimplex A ⊆ C ∧ C ⊆ S ∧ ∀ i, Adp C (T i) := by
      intro C hC hCS hCT
      rcases hCS with h | h
      · exact Or.inr ⟨C, hC, h, hCT⟩
      · exact Or.inl (h.mono_left hC)
    obtain ⟨u, hu, c, hcase⟩ := vmap_cell hRD hh hφ0 hm hmono hA
    obtain ⟨hσ, hus⟩ := sd_open_sub hu
    set σ := cellOf K (top (rkS K) u)
    have hΞ : ∀ c x, Ξ (top (rkS K) u) c x = xiR k rt B σ c x := fun c x => rfl
    -- points of `S` lie strictly between the box levels
    have hnotS : ∀ z, Θ z ∈ S → -(B + 1) < (vm z).2 ∧ (vm z).2 < B + 1 := by
      intro z hz
      obtain ⟨x, -, -, hb'⟩ := hbox _ hz
      have := abs_le.1 hb'
      constructor <;> simp only [Θ] at this <;> linarith
    rcases hcase with hg | ⟨hc0, hb⟩
    · -- a graph
      by_cases hc : c ∈ Finset.Icc 1 (k σ)
      · refine hfin (grS Ψ (rt σ c) σ) ?_ (hG σ hσ c hc).1 (hG σ hσ c hc).2
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨hz1, hz2⟩ := hg (mem_image_of_mem vm hz)
        refine ⟨(vm z).1, hus hz1, ?_⟩
        simp only [Θ]
        rw [hz2, hΞ, xiR_open hR hσ (Finset.mem_Icc.1 hc).1 (Finset.mem_Icc.1 hc).2 (hus hz1)]
      · -- a box level
        left
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ hS'
        obtain ⟨-, hz2⟩ := hg (mem_image_of_mem vm hz)
        have hb'' := hnotS z hS'
        rw [hz2, hΞ] at hb''
        unfold xiR at hb''
        split_ifs at hb'' with h1 h2
        · linarith [hb''.1]
        · exact hc (Finset.mem_Icc.2 ⟨by omega, h2⟩)
        · linarith [hb''.2]
    · -- a band
      by_cases hc : c ≤ k σ + 1
      · have hc' : c ∈ Finset.Icc 1 (k σ + 1) := Finset.mem_Icc.2 ⟨hc0, hc⟩
        refine hfin (bdS Ψ (xiR k rt B σ (c - 1)) (xiR k rt B σ c) σ) ?_ (hB σ hσ c hc').1
          (hB σ hσ c hc').2
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨hz1, hz2, hz3⟩ := hb (mem_image_of_mem vm hz)
        exact ⟨(vm z).1, hus hz1, rfl, hz2, hz3⟩
      · left
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ -
        obtain ⟨-, hz2, hz3⟩ := hb (mem_image_of_mem vm hz)
        rw [hΞ] at hz2 hz3
        have e1 : xiR k rt B σ (c - 1) (vm z).1 = B + 1 := by
          unfold xiR; rw [if_neg (by omega), if_neg (by omega)]
        have e2 : xiR k rt B σ c (vm z).1 = B + 1 := by
          unfold xiR; rw [if_neg (by omega), if_neg (by omega)]
        rw [e1] at hz2; rw [e2] at hz3; linarith
  obtain ⟨hP, hRT⟩ := select_rtri (stepPrism_finite hLf hRD.fd hmono) hΘc hΘi hS hSsub
    (fun A hA => by
      rcases hcell A hA with h | ⟨C, hC, hCS, -⟩
      · exact Or.inr h
      · exact Or.inl (hC.trans hCS))
    (fun i A hA hAS p hp q hq => by
      rcases hcell A hA with h | ⟨C, hC, hCS, hCT⟩
      · obtain ⟨x, hx⟩ : (openSimplex A).Nonempty := ⟨p, hp⟩
        exact absurd (hAS (mem_image_of_mem Θ hx)) (Set.disjoint_left.1 h (mem_image_of_mem Θ hx))
      · have hpC := hC (mem_image_of_mem Θ hp)
        have hqC := hC (mem_image_of_mem Θ hq)
        rcases hCT i with h | h
        · exact iff_of_true (h hpC) (h hqC)
        · exact iff_of_false (Set.disjoint_left.1 h hpC) (Set.disjoint_left.1 h hqC))
    (r := ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (ρ := fun w => ρ w.1)
    (fun z hz => by
      simp only [Θ, hvm1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
      exact hρ _ (hreg z (hsp ▸ hz)))
  refine ⟨_, fun z hz => ?_, hRT⟩
  obtain ⟨A, hA, hzA⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
  exact hreg z (hsp ▸ Geometry.SimplicialComplex.mem_space_iff.2 ⟨A, hA.1, hzA⟩)

/-- **The cylindrical step.** -/
theorem cyl_rtri (hK : K.faces.Finite) {Ψ : E → Y} (hΨc : ContinuousOn Ψ K.space)
    (hΨi : InjOn Ψ K.space) {ℓ : E →L[ℝ] ℝ} {ρ : Y → ℝ} (hρ : ∀ x ∈ K.space, ρ (Ψ x) = ℓ x)
    {F : E × ℝ → ℝ} {k : Finset E → ℕ} {rt : Finset E → ℕ → E → ℝ} {B : ℝ}
    (hR : RootsOn K F k rt B) {S : Set (Y × ℝ)} (hS : IsClosed S)
    (hbox : ∀ w ∈ S, ∃ x ∈ K.space, w.1 = Ψ x ∧ |w.2| ≤ B) {T : ι → Set (Y × ℝ)}
    (hG : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (k σ),
      Adp (grS Ψ (rt σ c) σ) S ∧ ∀ i, Adp (grS Ψ (rt σ c) σ) (T i))
    (hB : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (k σ + 1),
      Adp (bdS Ψ (xiR k rt B σ (c - 1)) (xiR k rt B σ c) σ) S ∧
        ∀ i, Adp (bdS Ψ (xiR k rt B σ (c - 1)) (xiR k rt B σ c) σ) (T i)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ (E × ℝ)) (Θ : E × ℝ → Y × ℝ),
      RTri Q (ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (fun w => ρ w.1) S T Θ := by
  obtain ⟨Q, -, hQ⟩ := cyl_rtri' hK hΨc hΨi hρ hR hS hbox hG hB
  exact ⟨Q, _, hQ⟩

end SemialgMoments.Families.OMin
