module

public import SemialgMoments.Families.CylStep
public import SemialgMoments.Families.CellDecomp

/-!
# The hypotheses of the cylindrical step from the points of a closed set

Hardt over `(0, ε)`, stage H7. Let `Z ⊆ Y × ℝ` be closed and bounded with finite fibres over
`Ψ(|K|)`. Its fibre points in increasing order are `fr (Zrel Z) j`. Assume:
* over each open simplex the number of fibre points is constant, and the points vary
  continuously;
* the fibrewise frontiers of `S` and of the `T i` lie in `Z`;
* membership of the graph points and of the band midpoints in `S` and the `T i` does not change
  along each open simplex.

* **`cyl_hyps`**: then the roots `fr (Zrel Z) (c - 1) ∘ Ψ` form a `RootsOn` datum, and all graphs
  and bands are adapted. These are the hypotheses of `cyl_rtri`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Metric

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {Y : Type*} [MetricSpace Y] {ι : Type*}

/-- Points of `Z` in fibres that are finite. -/
def Zrel (Z : Set (Y × ℝ)) (x : Y) (y : ℝ) : Prop := (x, y) ∈ Z ∧ {y' | (x, y') ∈ Z}.Finite

theorem finite_Zrel (Z : Set (Y × ℝ)) (x : Y) : {y | Zrel Z x y}.Finite := by
  by_cases h : {y' | (x, y') ∈ Z}.Finite
  · exact h.subset fun y hy => hy.1
  · have : {y | Zrel Z x y} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => h hy.2
    rw [this]; exact Set.finite_empty

theorem Fb_Zrel (Z : Set (Y × ℝ)) (x : Y) : Fb (Zrel Z) x = {y | Zrel Z x y} := by
  have hf := finite_Zrel Z x
  refine subset_antisymm ?_ (subset_frontier_of_finite hf)
  exact frontier_subset_closure.trans (hf.isClosed.closure_eq).le

theorem Fb_Zrel_finite (Z : Set (Y × ℝ)) (x : Y) : (Fb (Zrel Z) x).Finite := by
  rw [Fb_Zrel]; exact finite_Zrel Z x

/-- The space of a finite complex is compact. -/
theorem space_isCompact {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    IsCompact K.space := by
  haveI : Finite K.faces := hK.to_subtype
  have : K.space = ⋃ s : K.faces, convexHull ℝ (↑(s : Finset E) : Set E) := by
    ext p
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s, s.2, hp⟩⟩
  rw [this]
  exact isCompact_iUnion fun s => Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.1.finite_toSet

/-- The levels of the base: box levels and fibre points. -/
def xb (Z : Set (Y × ℝ)) (k : ℕ) (B : ℝ) (c : ℕ) (x : Y) : ℝ :=
  if c = 0 then -(B + 1) else if c ≤ k then fr (Zrel Z) (c - 1) x else B + 1

/-- The midpoint of a band of the base. -/
def midb (Z : Set (Y × ℝ)) (k : ℕ) (B : ℝ) (c : ℕ) (x : Y) : ℝ :=
  (xb Z k B (c - 1) x + xb Z k B c x) / 2

variable {K : Geometry.SimplicialComplex ℝ E}

theorem xiR_strict {F : E × ℝ → ℝ} {k : Finset E → ℕ} {rt : Finset E → ℕ → E → ℝ} {B : ℝ}
    (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {a b : ℕ} (hab : a < b)
    (hb : b ≤ k σ + 1) {x : E} (hx : x ∈ openSimplex σ) : xiR k rt B σ a x < xiR k rt B σ b x := by
  induction b, hab using Nat.le_induction with
  | base => exact xiR_lt hR hσ (by omega) hx
  | succ b hb' ih => exact (ih (by omega)).trans (xiR_lt hR hσ (by omega) hx)

/-- **The hypotheses of the cylindrical step.** -/
theorem cyl_hyps (hK : K.faces.Finite) {Ψ : E → Y} (hΨc : ContinuousOn Ψ K.space)
    {Z : Set (Y × ℝ)} (hZ : IsClosed Z) (hfib : ∀ p ∈ K.space, {y | (Ψ p, y) ∈ Z}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B) (hZB : ∀ w ∈ Z, |w.2| ≤ B) (kf : Finset E → ℕ)
    (hk : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, KEq (P := Zrel Z) (kf σ) (Ψ p))
    (hc : ∀ σ ∈ K.faces, ∀ j < kf σ, ContinuousOn (fun p => fr (Zrel Z) j (Ψ p)) (openSimplex σ))
    {S : Set (Y × ℝ)} {T : ι → Set (Y × ℝ)}
    (hSf : ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ S} ⊆ {y | (Ψ p, y) ∈ Z})
    (hTf : ∀ i, ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ T i} ⊆ {y | (Ψ p, y) ∈ Z})
    (hSg : ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ S ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ S))
    (hTg : ∀ i, ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ T i ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ T i))
    (hSm : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ S ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ S))
    (hTm : ∀ i, ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ T i ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ T i)) :
    ∃ F : E × ℝ → ℝ,
      RootsOn K F kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B ∧
      (∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ),
        Adp (grS Ψ (fun p => fr (Zrel Z) (c - 1) (Ψ p)) σ) S ∧
          ∀ i, Adp (grS Ψ (fun p => fr (Zrel Z) (c - 1) (Ψ p)) σ) (T i)) ∧
      (∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1),
        Adp (bdS Ψ (xiR kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B σ (c - 1))
          (xiR kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B σ c) σ) S ∧
        ∀ i, Adp (bdS Ψ (xiR kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B σ (c - 1))
          (xiR kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B σ c) σ) (T i)) := by
  classical
  have hfin := Fb_Zrel_finite Z
  set rt : Finset E → ℕ → E → ℝ := fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)
  have hsp : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, p ∈ K.space := fun σ hσ p hp =>
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨σ, hσ, openSimplex_subset_convexHull σ hp⟩
  -- the fibre points lie in `Z`
  have hfrZ : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, ∀ j < kf σ,
      (Ψ p, fr (Zrel Z) j (Ψ p)) ∈ Z := by
    intro σ hσ p hp j hj
    have h1 := Ab_subset j (Ψ p) (fr_mem hfin ((hk σ hσ p hp).2 j hj))
    rw [Fb_Zrel] at h1
    exact h1.1
  -- every point of `Z` over an open simplex is a fibre point
  have hZfr : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, ∀ y, (Ψ p, y) ∈ Z →
      ∃ j < kf σ, y = fr (Zrel Z) j (Ψ p) := by
    intro σ hσ p hp y hy
    have : y ∈ Fb (Zrel Z) (Ψ p) := by
      rw [Fb_Zrel]; exact ⟨hy, hfib p (hsp σ hσ p hp)⟩
    exact frontier_points hfin (hk σ hσ p hp) this
  -- the zero function
  set Z' : Set (E × ℝ) := {z | z.1 ∈ K.space ∧ (Ψ z.1, z.2) ∈ Z}
  have hZ' : IsClosed Z' := by
    have hc' : ContinuousOn (fun z : E × ℝ => (Ψ z.1, z.2)) (K.space ×ˢ univ) :=
      (hΨc.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk continuous_snd.continuousOn
    have := hc'.preimage_isClosed_of_isClosed ((space_isCompact hK).isClosed.prod isClosed_univ) hZ
    convert this using 1
    ext z; simp [Z']
  set F : E × ℝ → ℝ := fun z => if Z'.Nonempty then infDist z Z' else 1
  have hF0 : ∀ z, F z = 0 ↔ z ∈ Z' := by
    intro z
    by_cases hne : Z'.Nonempty
    · simp only [F, if_pos hne]; exact (hZ'.mem_iff_infDist_zero hne).symm
    · simp only [F, if_neg hne]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd ⟨z, h⟩ hne⟩
  have hFc : Continuous F := by
    by_cases hne : Z'.Nonempty
    · simp only [F, if_pos hne]; exact continuous_infDist_pt _
    · simp only [F, if_neg hne]; exact continuous_const
  have hR : RootsOn K F kf rt B := by
    refine ⟨hFc, fun b hb => ?_, fun σ hσ i hi => ?_, fun σ hσ i hi j hj hij x hx => ?_,
      fun σ hσ i hi x hx => ?_, fun σ hσ x hx y hy => ?_, fun σ hσ i hi x hx => ?_, hB0⟩
    · refine (hfib b hb).subset fun y hy => ?_
      exact ((hF0 _).1 hy).2
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      exact hc σ hσ (i - 1) (by omega)
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hj
      exact fr_strictMono hfin (hk σ hσ x hx) (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      exact (hF0 _).2 ⟨hsp σ hσ x hx, hfrZ σ hσ x hx (i - 1) (by omega)⟩
    · obtain ⟨-, hy'⟩ := (hF0 _).1 hy
      obtain ⟨j, hj, rfl⟩ := hZfr σ hσ x hx y hy'
      exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simp [rt]⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      exact hZB _ (hfrZ σ hσ x hx (i - 1) (by omega))
  -- the levels over an open simplex
  have hxi : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, ∀ c ≤ kf σ + 1,
      xiR kf rt B σ c p = xb Z (kf σ) B c (Ψ p) := by
    intro σ hσ p hp c hc
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp [xiR, xb]
    by_cases hck : c ≤ kf σ
    · rw [xiR_open hR hσ h0 hck hp]; simp [xb, rt, show c ≠ 0 by omega, hck]
    · simp [xiR, xb, show c ≠ 0 by omega, hck]
  -- vertical constancy in a band
  have hvert : ∀ (A : Set (Y × ℝ)), (∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ A} ⊆
      {y | (Ψ p, y) ∈ Z}) → ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ y, xiR kf rt B σ (c - 1) p < y → y < xiR kf rt B σ c p →
        ((Ψ p, y) ∈ A ↔ (Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ A) := by
    intro A hA σ hσ c hc p hp y hy1 hy2
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.1 hc
    have hlt := xiR_strict hR hσ (show c - 1 < c by omega) hc2 hp
    rw [hxi σ hσ p hp (c - 1) (by omega), hxi σ hσ p hp c hc2] at hlt
    rw [hxi σ hσ p hp (c - 1) (by omega)] at hy1
    rw [hxi σ hσ p hp c hc2] at hy2
    refine mem_iff_of_preconnected (S := {y | (Ψ p, y) ∈ A})
      (J := Ioo (xb Z (kf σ) B (c - 1) (Ψ p)) (xb Z (kf σ) B c (Ψ p))) isPreconnected_Ioo
      (fun z hz hzf => ?_) ⟨hy1, hy2⟩ ⟨by unfold midb; linarith, by unfold midb; linarith⟩
    obtain ⟨j, hj, rfl⟩ := hZfr σ hσ p hp z (hA p (hsp σ hσ p hp) hzf)
    have e : xiR kf rt B σ (j + 1) p = fr (Zrel Z) j (Ψ p) := by
      rw [xiR_open hR hσ (by omega) (by omega) hp]; simp [rt]
    rw [← e, ← hxi σ hσ p hp (c - 1) (by omega), ← hxi σ hσ p hp c hc2] at hz
    have hph := openSimplex_subset_convexHull σ hp
    rcases lt_or_ge (j + 1) c with h | h
    · have := xiR_mono hR hσ (show j + 1 ≤ c - 1 by omega) (by omega) hph
      linarith [hz.1]
    · have := xiR_mono hR hσ h (by omega) hph
      linarith [hz.2]
  refine ⟨F, hR, fun σ hσ c hc => ?_, fun σ hσ c hc => ?_⟩
  · -- graphs
    obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.1 hc
    have hgr : ∀ A : Set (Y × ℝ), (∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
        ((Ψ p, fr (Zrel Z) (c - 1) (Ψ p)) ∈ A ↔ (Ψ q, fr (Zrel Z) (c - 1) (Ψ q)) ∈ A)) →
        Adp (grS Ψ (fun p => fr (Zrel Z) (c - 1) (Ψ p)) σ) A := by
      intro A hA
      by_cases hex : ∃ p ∈ openSimplex σ, (Ψ p, fr (Zrel Z) (c - 1) (Ψ p)) ∈ A
      · obtain ⟨p, hp, hpA⟩ := hex
        left
        rintro _ ⟨q, hq, rfl⟩
        exact (hA p hp q hq).1 hpA
      · right
        rw [Set.disjoint_left]
        rintro _ ⟨q, hq, rfl⟩ hqA
        exact hex ⟨q, hq, hqA⟩
    exact ⟨hgr S (hSg σ hσ (c - 1) (by omega)), fun i => hgr (T i) (hTg i σ hσ (c - 1) (by omega))⟩
  · -- bands
    have hbd : ∀ A : Set (Y × ℝ), (∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ A} ⊆
        {y | (Ψ p, y) ∈ Z}) → (∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
        ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ A ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ A)) →
        Adp (bdS Ψ (xiR kf rt B σ (c - 1)) (xiR kf rt B σ c) σ) A := by
      intro A hAf hA
      by_cases hex : ∃ p ∈ openSimplex σ, (Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ A
      · obtain ⟨p, hp, hpA⟩ := hex
        left
        rintro w ⟨q, hq, hw1, hw2, hw3⟩
        have h1 := (hvert A hAf σ hσ c hc q hq w.2 hw2 hw3).2 ((hA p hp q hq).1 hpA)
        rwa [← hw1] at h1
      · right
        rw [Set.disjoint_left]
        rintro w ⟨q, hq, hw1, hw2, hw3⟩ hwA
        have h1 : (Ψ q, w.2) ∈ A := by rw [← hw1]; exact hwA
        exact hex ⟨q, hq, (hvert A hAf σ hσ c hc q hq w.2 hw2 hw3).1 h1⟩
    exact ⟨hbd S hSf (hSm σ hσ c hc), fun i => hbd (T i) (hTf i) (hTm i σ hσ c hc)⟩

/-- **The cylindrical step from the points of a closed set.** -/
theorem cyl_rtri_of_Z (hK : K.faces.Finite) {Ψ : E → Y} (hΨc : ContinuousOn Ψ K.space)
    (hΨi : InjOn Ψ K.space) {ℓ : E →L[ℝ] ℝ} {ρ : Y → ℝ} (hρ : ∀ x ∈ K.space, ρ (Ψ x) = ℓ x)
    {Z : Set (Y × ℝ)} (hZ : IsClosed Z) (hfib : ∀ p ∈ K.space, {y | (Ψ p, y) ∈ Z}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B) (hZB : ∀ w ∈ Z, |w.2| ≤ B) (kf : Finset E → ℕ)
    (hk : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, KEq (P := Zrel Z) (kf σ) (Ψ p))
    (hc : ∀ σ ∈ K.faces, ∀ j < kf σ, ContinuousOn (fun p => fr (Zrel Z) j (Ψ p)) (openSimplex σ))
    {S : Set (Y × ℝ)} (hS : IsClosed S) (hbox : ∀ w ∈ S, ∃ x ∈ K.space, w.1 = Ψ x ∧ |w.2| ≤ B)
    {T : ι → Set (Y × ℝ)}
    (hSf : ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ S} ⊆ {y | (Ψ p, y) ∈ Z})
    (hTf : ∀ i, ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ T i} ⊆ {y | (Ψ p, y) ∈ Z})
    (hSg : ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ S ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ S))
    (hTg : ∀ i, ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ T i ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ T i))
    (hSm : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ S ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ S))
    (hTm : ∀ i, ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ T i ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ T i)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ (E × ℝ)) (Θ : E × ℝ → Y × ℝ),
      RTri Q (ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (fun w => ρ w.1) S T Θ := by
  obtain ⟨F, hR, hG, hB⟩ := cyl_hyps hK hΨc hZ hfib hB0 hZB kf hk hc hSf hTf hSg hTg hSm hTm
  exact cyl_rtri hK hΨc hΨi hρ hR hS hbox hG hB

/-- `cyl_rtri_of_Z` with the triangulation exhibited. -/
theorem cyl_rtri_of_Z' (hK : K.faces.Finite) {Ψ : E → Y} (hΨc : ContinuousOn Ψ K.space)
    (hΨi : InjOn Ψ K.space) {ℓ : E →L[ℝ] ℝ} {ρ : Y → ℝ} (hρ : ∀ x ∈ K.space, ρ (Ψ x) = ℓ x)
    {Z : Set (Y × ℝ)} (hZ : IsClosed Z) (hfib : ∀ p ∈ K.space, {y | (Ψ p, y) ∈ Z}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B) (hZB : ∀ w ∈ Z, |w.2| ≤ B) (kf : Finset E → ℕ)
    (hk : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, KEq (P := Zrel Z) (kf σ) (Ψ p))
    (hc : ∀ σ ∈ K.faces, ∀ j < kf σ, ContinuousOn (fun p => fr (Zrel Z) j (Ψ p)) (openSimplex σ))
    {S : Set (Y × ℝ)} (hS : IsClosed S) (hbox : ∀ w ∈ S, ∃ x ∈ K.space, w.1 = Ψ x ∧ |w.2| ≤ B)
    {T : ι → Set (Y × ℝ)}
    (hSf : ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ S} ⊆ {y | (Ψ p, y) ∈ Z})
    (hTf : ∀ i, ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ T i} ⊆ {y | (Ψ p, y) ∈ Z})
    (hSg : ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ S ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ S))
    (hTg : ∀ i, ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ T i ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ T i))
    (hSm : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ S ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ S))
    (hTm : ∀ i, ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ T i ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ T i)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ (E × ℝ)), (∀ z ∈ Q.space, z.1 ∈ K.space) ∧
      RTri Q (ℓ.comp (ContinuousLinearMap.fst ℝ E ℝ)) (fun w => ρ w.1) S T
        (fun z => (Ψ z.1, cylV K kf (fun σ c p => fr (Zrel Z) (c - 1) (Ψ p)) B z.1 z.2)) := by
  obtain ⟨F, hR, hG, hB⟩ := cyl_hyps hK hΨc hZ hfib hB0 hZB kf hk hc hSf hTf hSg hTg hSm hTm
  exact cyl_rtri' hK hΨc hΨi hρ hR hS hbox hG hB

end SemialgMoments.Families.OMin
