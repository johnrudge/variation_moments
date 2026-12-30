module

public import SemialgMoments.Families.RootSys

/-!
# Root systems from roots over open simplices

Hardt over `(0, ε)`, stage H3. Preliminaries:
* `convex_openSimplex`, `convexHull_subset_closure_openSimplex`;
* **`const_index`**: on a preconnected set, a continuous function that at every point equals one
  of finitely many continuous, strictly ordered functions equals one of them throughout.

Main results:
* `RootsOn`: the roots of a continuous `F` over each open simplex are finitely many continuous,
  strictly ordered, bounded functions, and `F` has finite zero fibres over `|K|`.
* **`rootSys_of_roots`**: the roots extend continuously to the closed faces (`extend_root`).
  Box levels `∓(B + 1)` are added and the restriction indices are monotonised (`monoize`).
  The result is a root system.
* **`vert_homeo_roots`**: hence the vertical homeomorphism over the subdivided base.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Filter

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem convex_openSimplex (s : Finset E) : Convex ℝ (openSimplex s) := by
  rintro x ⟨w, hw0, hw1, rfl⟩ y ⟨w', hw0', hw1', rfl⟩ a b ha hb hab
  refine ⟨fun v => a * w v + b * w' v, fun v hv => ?_, ?_, ?_⟩
  · rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; simp [hw0' v hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hw0 v hv)) (mul_nonneg hb (hw0' v hv).le)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1', mul_one, mul_one,
      hab]
  · simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]

theorem convexHull_subset_closure_openSimplex {s : Finset E} (hs : s.Nonempty) :
    convexHull ℝ (↑s : Set E) ⊆ closure (openSimplex s) := by
  intro p hp
  have hb := bary_mem_openSimplex hs
  -- the segment from `p` towards the barycentre lies in the open simplex
  have hseg : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) • p + t • bary s ∈ openSimplex s := by
    intro t ht ht1
    obtain ⟨μ, hμ0, hμ1, hμx⟩ := Finset.mem_convexHull'.1 hp
    obtain ⟨w, hw0, hw1, hwx⟩ := hb
    refine ⟨fun v => (1 - t) * μ v + t * w v, fun v hv => add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (hμ0 v hv)) (mul_pos ht (hw0 v hv)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, hw1]; ring
    · simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hμx, hwx]
  have hlim : Tendsto (fun t : ℝ => (1 - t) • p + t • bary s) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous (fun t : ℝ => (1 - t) • p + t • bary s) := by fun_prop
    have h0 := this.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hseg t ht.1 ht.2

/-- **Constancy of the index** of a continuous selection among ordered continuous functions. -/
theorem const_index {X : Type*} [TopologicalSpace X] {J : Set X} (hJ : IsPreconnected J)
    {k : ℕ} {g : X → ℝ} (hg : ContinuousOn g J) {r : ℕ → X → ℝ}
    (hr : ∀ i ∈ Finset.Icc 1 k, ContinuousOn (r i) J)
    (hlt : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, i < j → ∀ x ∈ J, r i x < r j x)
    (hsel : ∀ x ∈ J, ∃ i ∈ Finset.Icc 1 k, g x = r i x) {x₀ : X} (hx₀ : x₀ ∈ J) :
    ∃ j ∈ Finset.Icc 1 k, ∀ x ∈ J, g x = r j x := by
  classical
  -- uniqueness of the index at a point
  have huniq : ∀ x ∈ J, ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, g x = r i x → g x = r j x →
      i = j := by
    intro x hx i hi j hj h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hlt i hi j hj h x hx; linarith
    · have := hlt j hj i hi h x hx; linarith
  -- near each point the index is the same
  have hloc : ∀ x ∈ J, ∀ j ∈ Finset.Icc 1 k, g x = r j x → ∀ᶠ x' in 𝓝[J] x, g x' = r j x' := by
    intro x hx j hj hgj
    have hev : ∀ᶠ x' in 𝓝[J] x, ∀ i ∈ (Finset.Icc 1 k).erase j, g x' ≠ r i x' := by
      rw [Filter.eventually_all_finset]
      intro i hi
      obtain ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
      have hne : g x - r i x ≠ 0 := fun h0 => hij (huniq x hx i hi' j hj (by linarith) hgj)
      have hc : ContinuousWithinAt (fun x' => g x' - r i x') J x := (hg x hx).sub (hr i hi' x hx)
      filter_upwards [hc.eventually_ne hne] with x' hx'
      exact fun h => hx' (by rw [h, sub_self])
    filter_upwards [hev, self_mem_nhdsWithin] with x' hx' hx'J
    obtain ⟨i, hi, hgi⟩ := hsel x' hx'J
    by_cases hij : i = j
    · rw [← hij]; exact hgi
    · exact absurd hgi (hx' i (Finset.mem_erase.2 ⟨hij, hi⟩))
  -- the index function is locally constant on `J`
  let D : X → ℕ := fun x => ((Finset.Icc 1 k).filter fun i => r i x < g x).card
  have hD : ContinuousOn D J := by
    intro x hx
    obtain ⟨j, hj, hgj⟩ := hsel x hx
    have hev : ∀ᶠ x' in 𝓝[J] x, D x' = D x := by
      have hsgn : ∀ᶠ x' in 𝓝[J] x, ∀ i ∈ (Finset.Icc 1 k).erase j,
          (r i x' < g x' ↔ r i x < g x) := by
        rw [Filter.eventually_all_finset]
        intro i hi
        obtain ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
        rcases lt_or_gt_of_ne hij with h | h
        · have h1 := hlt i hi' j hj h x hx
          have hc : ContinuousWithinAt (fun x' => g x' - r i x') J x :=
            (hg x hx).sub (hr i hi' x hx)
          filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < g x - r i x by linarith))]
            with x' hx'
          constructor <;> intro _ <;> linarith
        · have h1 := hlt j hj i hi' h x hx
          have hc : ContinuousWithinAt (fun x' => r i x' - g x') J x :=
            (hr i hi' x hx).sub (hg x hx)
          filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < r i x - g x by linarith))]
            with x' hx'
          constructor <;> intro h' <;> linarith
      filter_upwards [hsgn, hloc x hx j hj hgj] with x' hx' hgj'
      simp only [D]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      by_cases hij : i = j
      · subst hij; rw [hgj', hgj, lt_self_iff_false, lt_self_iff_false]
      · constructor
        · rintro ⟨hi, h⟩; exact ⟨hi, (hx' i (Finset.mem_erase.2 ⟨hij, hi⟩)).1 h⟩
        · rintro ⟨hi, h⟩; exact ⟨hi, (hx' i (Finset.mem_erase.2 ⟨hij, hi⟩)).2 h⟩
    exact tendsto_nhds_of_eventually_eq hev
  obtain ⟨j, hj, hgj⟩ := hsel x₀ hx₀
  refine ⟨j, hj, fun x hx => ?_⟩
  obtain ⟨i, hi, hgi⟩ := hsel x hx
  have hDe : D x = D x₀ := hJ.constant hD hx hx₀
  -- the count `D` determines the index
  have hcount : ∀ y ∈ J, ∀ l ∈ Finset.Icc 1 k, g y = r l y → D y = l - 1 := by
    intro y hy l hl hgl
    simp only [D]
    have : (Finset.Icc 1 k).filter (fun i => r i y < g y) = Finset.Ico 1 l := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      have hl' := Finset.mem_Icc.1 hl
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        by_contra hc
        push Not at hc
        rcases hc.eq_or_lt with h | h
        · subst h; linarith
        · have := hlt l hl i (Finset.mem_Icc.2 ⟨h1, h2⟩) h y hy; linarith
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, by omega⟩, ?_⟩
        rw [hgl]; exact hlt i (Finset.mem_Icc.2 ⟨h1, by omega⟩) l hl h2 y hy
    rw [this, Nat.card_Ico]
  have h1 := hcount x hx i hi hgi
  have h2 := hcount x₀ hx₀ j hj hgj
  have hij : i = j := by
    have := Finset.mem_Icc.1 hi; have := Finset.mem_Icc.1 hj; omega
  rw [hgi, hij]

/-- The monotone hull of an index map. -/
def monoize (f : ℕ → ℕ) (c : ℕ) : ℕ := (Finset.range (c + 1)).sup f

theorem monoize_mono (f : ℕ → ℕ) : Monotone (monoize f) := fun a b hab =>
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

theorem monoize_eq {f : ℕ → ℕ} (hf : Monotone f) (c : ℕ) : monoize f c = f c :=
  le_antisymm (Finset.sup_le fun c' hc' => hf (by have := Finset.mem_range.1 hc'; omega))
    (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self c)))

theorem monoize_le {f : ℕ → ℕ} {N : ℕ} (hf : ∀ c, f c ≤ N) (c : ℕ) : monoize f c ≤ N :=
  Finset.sup_le fun c' _ => hf c'

/-! ## Roots over the open simplices of a complex -/

section roots

variable {K : Geometry.SimplicialComplex ℝ E}

/-- Roots of `F` over the open simplices of `K`, numbered `1, …, k σ` in increasing order. -/
structure RootsOn (K : Geometry.SimplicialComplex ℝ E) (F : E × ℝ → ℝ)
    (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ) (B : ℝ) :
    Prop where
  contF : Continuous F
  fin : ∀ b ∈ K.space, {y | F (b, y) = 0}.Finite
  cont : ∀ σ ∈ K.faces, ∀ i ∈ Finset.Icc 1 (k σ), ContinuousOn (rt σ i) (openSimplex σ)
  lt : ∀ σ ∈ K.faces, ∀ i ∈ Finset.Icc 1 (k σ), ∀ j ∈ Finset.Icc 1 (k σ), i < j →
    ∀ x ∈ openSimplex σ, rt σ i x < rt σ j x
  zero : ∀ σ ∈ K.faces, ∀ i ∈ Finset.Icc 1 (k σ), ∀ x ∈ openSimplex σ, F (x, rt σ i x) = 0
  all : ∀ σ ∈ K.faces, ∀ x ∈ openSimplex σ, ∀ y, F (x, y) = 0 →
    ∃ i ∈ Finset.Icc 1 (k σ), y = rt σ i x
  bound : ∀ σ ∈ K.faces, ∀ i ∈ Finset.Icc 1 (k σ), ∀ x ∈ openSimplex σ, |rt σ i x| ≤ B
  bnn : 0 ≤ B

/-- The extended root functions with box levels `∓(B + 1)`. -/
def xiR (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ) (B : ℝ)
    (σ : Finset E) (c : ℕ) (x : E) : ℝ :=
  if c = 0 then -(B + 1) else if c ≤ k σ then extendFrom (openSimplex σ) (rt σ c) x else B + 1

variable {F : E × ℝ → ℝ} {k : Finset E → ℕ}
  {rt : Finset E → ℕ → E → ℝ} {B : ℝ}

theorem closure_openSimplex_sub (σ : Finset E) :
    closure (openSimplex σ) ⊆ convexHull ℝ (↑σ : Set E) :=
  closure_minimal (openSimplex_subset_convexHull σ)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.finite_toSet).isClosed

/-- The properties of an extended root on a closed face. -/
theorem ext_root (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (k σ)) :
    ContinuousOn (extendFrom (openSimplex σ) (rt σ i)) (convexHull ℝ (↑σ : Set E)) ∧
    (∀ x ∈ openSimplex σ, extendFrom (openSimplex σ) (rt σ i) x = rt σ i x) ∧
    (∀ b ∈ convexHull ℝ (↑σ : Set E), F (b, extendFrom (openSimplex σ) (rt σ i) b) = 0) ∧
    (∀ b ∈ convexHull ℝ (↑σ : Set E),
      Tendsto (rt σ i) (𝓝[openSimplex σ] b) (𝓝 (extendFrom (openSimplex σ) (rt σ i) b))) := by
  have hcl := convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hσ)
  obtain ⟨h1, h2, h3, h4⟩ := extend_root (convex_openSimplex σ) (hR.cont σ hσ i hi) hR.contF
    (hR.zero σ hσ i hi)
    (fun b hb => hR.fin b (Geometry.SimplicialComplex.mem_space_iff.2
      ⟨σ, hσ, closure_openSimplex_sub σ hb⟩)) (hR.bound σ hσ i hi)
  exact ⟨h1.mono hcl, h2, fun b hb => h3 b (hcl hb), fun b hb => h4 b (hcl hb)⟩

theorem ext_bound (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (k σ)) {b : E}
    (hb : b ∈ convexHull ℝ (↑σ : Set E)) :
    |extendFrom (openSimplex σ) (rt σ i) b| ≤ B := by
  have hcl := convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hσ)
  haveI : (𝓝[openSimplex σ] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hb)
  have ht := (ext_root hR hσ hi).2.2.2 b hb
  exact le_of_tendsto (continuous_abs.tendsto _ |>.comp ht)
    (eventually_nhdsWithin_of_forall fun x hx => hR.bound σ hσ i hi x hx)

theorem ext_le (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 (k σ)) (hj : j ∈ Finset.Icc 1 (k σ)) (hij : i ≤ j)
    {b : E} (hb : b ∈ convexHull ℝ (↑σ : Set E)) :
    extendFrom (openSimplex σ) (rt σ i) b ≤ extendFrom (openSimplex σ) (rt σ j) b := by
  have hcl := convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hσ)
  haveI : (𝓝[openSimplex σ] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hb)
  refine le_of_tendsto_of_tendsto ((ext_root hR hσ hi).2.2.2 b hb) ((ext_root hR hσ hj).2.2.2 b hb)
    (eventually_nhdsWithin_of_forall fun x hx => ?_)
  rcases hij.eq_or_lt with h | h
  · rw [h]
  · exact (hR.lt σ hσ i hi j hj h x hx).le

theorem xiR_cont (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) (c : ℕ) :
    ContinuousOn (xiR k rt B σ c) (convexHull ℝ (↑σ : Set E)) := by
  unfold xiR
  split_ifs with h0 h1
  · exact continuousOn_const
  · exact (ext_root hR hσ (Finset.mem_Icc.2 ⟨by omega, h1⟩)).1
  · exact continuousOn_const

theorem xiR_bounds (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : c ≤ k σ) {b : E} (hb : b ∈ convexHull ℝ (↑σ : Set E)) :
    -B ≤ xiR k rt B σ c b ∧ xiR k rt B σ c b ≤ B := by
  unfold xiR
  rw [if_neg (by omega), if_pos hc]
  exact abs_le.1 (ext_bound hR hσ (Finset.mem_Icc.2 ⟨hc1, hc⟩) hb)

theorem xiR_le (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {c : ℕ}
    (hc : c < k σ + 1) {b : E} (hb : b ∈ convexHull ℝ (↑σ : Set E)) :
    xiR k rt B σ c b ≤ xiR k rt B σ (c + 1) b := by
  have hB := hR.bnn
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    by_cases hk : 1 ≤ k σ
    · have := (xiR_bounds hR hσ le_rfl hk hb).1
      have h' : xiR k rt B σ 0 b = -(B + 1) := by simp [xiR]
      rw [h']; linarith
    · have h' : xiR k rt B σ 0 b = -(B + 1) := by simp [xiR]
      have h'' : xiR k rt B σ (0 + 1) b = B + 1 := by simp [xiR]; omega
      rw [h', h'']; linarith
  · by_cases hc' : c + 1 ≤ k σ
    · have e1 : xiR k rt B σ c b = extendFrom (openSimplex σ) (rt σ c) b := by
        unfold xiR; rw [if_neg (by omega), if_pos (by omega)]
      have e2 : xiR k rt B σ (c + 1) b = extendFrom (openSimplex σ) (rt σ (c + 1)) b := by
        unfold xiR; rw [if_neg (by omega), if_pos hc']
      rw [e1, e2]
      exact ext_le hR hσ (Finset.mem_Icc.2 ⟨h0, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, hc'⟩)
        (by omega) hb
    · have := (xiR_bounds hR hσ h0 (by omega) hb).2
      have e2 : xiR k rt B σ (c + 1) b = B + 1 := by
        unfold xiR; rw [if_neg (by omega), if_neg hc']
      rw [e2]; linarith

/-- On the open face, the extended roots are the roots and are strictly ordered. -/
theorem xiR_open (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : c ≤ k σ) {x : E} (hx : x ∈ openSimplex σ) :
    xiR k rt B σ c x = rt σ c x := by
  unfold xiR
  rw [if_neg (by omega), if_pos hc]
  exact (ext_root hR hσ (Finset.mem_Icc.2 ⟨hc1, hc⟩)).2.1 x hx

theorem xiR_lt (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {c : ℕ}
    (hc : c < k σ + 1) {x : E} (hx : x ∈ openSimplex σ) :
    xiR k rt B σ c x < xiR k rt B σ (c + 1) x := by
  have hb := openSimplex_subset_convexHull σ hx
  have hB := hR.bnn
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    by_cases hk : 1 ≤ k σ
    · have := (xiR_bounds hR hσ le_rfl hk hb).1
      have h' : xiR k rt B σ 0 x = -(B + 1) := by simp [xiR]
      rw [h']; linarith
    · have h' : xiR k rt B σ 0 x = -(B + 1) := by simp [xiR]
      have h'' : xiR k rt B σ (0 + 1) x = B + 1 := by simp [xiR]; omega
      rw [h', h'']; linarith
  · by_cases hc' : c + 1 ≤ k σ
    · rw [xiR_open hR hσ h0 (by omega) hx, xiR_open hR hσ (by omega) hc' hx]
      exact hR.lt σ hσ c (Finset.mem_Icc.2 ⟨h0, by omega⟩) (c + 1) (Finset.mem_Icc.2 ⟨by omega, hc'⟩)
        (by omega) x hx
    · have := (xiR_bounds hR hσ h0 (by omega) hb).2
      have e2 : xiR k rt B σ (c + 1) x = B + 1 := by
        unfold xiR; rw [if_neg (by omega), if_neg hc']
      rw [e2]; linarith

theorem xiR_mono (hR : RootsOn K F k rt B) {σ : Finset E} (hσ : σ ∈ K.faces) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ k σ + 1) {x : E}
    (hx : x ∈ convexHull ℝ (↑σ : Set E)) : xiR k rt B σ a x ≤ xiR k rt B σ b x := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (xiR_le hR hσ (by omega) hx)

open Classical in
/-- The index of the root over `τ` that the `c`-th extended root over `σ` restricts to. -/
def idxR (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ) (B : ℝ)
    (σ τ : Finset E) (c : ℕ) : ℕ :=
  if h : ∃ j ∈ Finset.Icc 1 (k τ), ∀ x ∈ openSimplex τ, xiR k rt B σ c x = rt τ j x then
    h.choose else 0

/-- The raw index map. -/
def rawR (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ) (B : ℝ)
    (σ τ : Finset E) (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c ≤ k σ then idxR k rt B σ τ c else k τ + 1

/-- The index maps of the root system. -/
def psiR (k : Finset E → ℕ) (rt : Finset E → ℕ → E → ℝ) (B : ℝ)
    (σ τ : Finset E) : ℕ → ℕ := monoize (rawR k rt B σ τ)

theorem idxR_le (σ τ : Finset E) (c : ℕ) : idxR k rt B σ τ c ≤ k τ := by
  unfold idxR
  split_ifs with h
  · exact (Finset.mem_Icc.1 h.choose_spec.1).2
  · exact Nat.zero_le _

theorem rawR_le (σ τ : Finset E) (c : ℕ) : rawR k rt B σ τ c ≤ k τ + 1 := by
  unfold rawR
  split_ifs
  · exact Nat.zero_le _
  · exact (idxR_le σ τ c).trans (Nat.le_succ _)
  · exact le_rfl

section face
variable (hR : RootsOn K F k rt B) {σ τ : Finset E} (hσ : σ ∈ K.faces)
  (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ)
include hR hσ hτ hτσ

theorem idxR_spec {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ k σ) :
    idxR k rt B σ τ c ∈ Finset.Icc 1 (k τ) ∧
      ∀ x ∈ openSimplex τ, xiR k rt B σ c x = rt τ (idxR k rt B σ τ c) x := by
  have hsub : openSimplex τ ⊆ convexHull ℝ (↑σ : Set E) := fun x hx =>
    convexHull_mono (Finset.coe_subset.2 hτσ) (openSimplex_subset_convexHull τ hx)
  have hex : ∃ j ∈ Finset.Icc 1 (k τ), ∀ x ∈ openSimplex τ, xiR k rt B σ c x = rt τ j x := by
    refine const_index ((convex_openSimplex τ).isPreconnected) ((xiR_cont hR hσ c).mono hsub)
      (hR.cont τ hτ) (hR.lt τ hτ) (fun x hx => ?_)
      (bary_mem_openSimplex (K.nonempty_of_mem_faces hτ))
    have hF : F (x, xiR k rt B σ c x) = 0 := by
      unfold xiR
      rw [if_neg (by omega), if_pos hc]
      exact (ext_root hR hσ (Finset.mem_Icc.2 ⟨hc1, hc⟩)).2.2.1 x (hsub hx)
    exact hR.all τ hτ x hx _ hF
  unfold idxR
  rw [dif_pos hex]
  exact hex.choose_spec

theorem xiR_restr {c : ℕ} (hc : c ≤ k σ + 1) {p : E}
    (hp : p ∈ convexHull ℝ (↑τ : Set E)) :
    xiR k rt B σ c p = xiR k rt B τ (rawR k rt B σ τ c) p := by
  have hsub : convexHull ℝ (↑τ : Set E) ⊆ convexHull ℝ (↑σ : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hτσ)
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp [xiR, rawR]
  by_cases hck : c ≤ k σ
  · obtain ⟨hj, hjx⟩ := idxR_spec hR hσ hτ hτσ h0 hck
    have hraw : rawR k rt B σ τ c = idxR k rt B σ τ c := by
      unfold rawR; rw [if_neg (by omega), if_pos hck]
    rw [hraw]
    have heq : EqOn (xiR k rt B σ c) (xiR k rt B τ (idxR k rt B σ τ c)) (openSimplex τ) :=
      fun x hx => by
        rw [hjx x hx, xiR_open hR hτ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 hx]
    exact heq.of_subset_closure ((xiR_cont hR hσ c).mono hsub) (xiR_cont hR hτ _)
      (openSimplex_subset_convexHull τ)
      (convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hτ)) hp
  · have hc' : c = k σ + 1 := by omega
    have hraw : rawR k rt B σ τ c = k τ + 1 := by
      unfold rawR; rw [if_neg (by omega), if_neg hck]
    rw [hraw]
    simp only [xiR, if_neg (show c ≠ 0 by omega), if_neg hck, show k τ + 1 ≠ 0 by omega,
      if_false, show ¬ (k τ + 1 ≤ k τ) by omega]

theorem rawR_mono : Monotone (rawR k rt B σ τ) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp [rawR]
  by_cases hbk : b ≤ k σ
  · obtain ⟨ha, hax⟩ := idxR_spec hR hσ hτ hτσ h0 (hab.trans hbk)
    obtain ⟨hb, hbx⟩ := idxR_spec hR hσ hτ hτσ (h0.trans_le hab) hbk
    unfold rawR
    rw [if_neg (by omega), if_pos (hab.trans hbk), if_neg (by omega), if_pos hbk]
    by_contra hlt
    push Not at hlt
    have hx₀ := bary_mem_openSimplex (K.nonempty_of_mem_faces hτ)
    have h1 := hR.lt τ hτ _ hb _ ha hlt _ hx₀
    have h2 := xiR_mono hR hσ hab (by omega) (convexHull_mono (Finset.coe_subset.2 hτσ)
      (openSimplex_subset_convexHull τ hx₀))
    rw [hax _ hx₀, hbx _ hx₀] at h2
    linarith
  · have : rawR k rt B σ τ b = k τ + 1 := by
      unfold rawR; rw [if_neg (by omega), if_neg hbk]
    rw [this]; exact rawR_le σ τ a

theorem psiR_eq : psiR k rt B σ τ = rawR k rt B σ τ :=
  funext fun c => monoize_eq (rawR_mono hR hσ hτ hτσ) c

end face

/-- **Roots over the open simplices give a root system.** -/
theorem rootSys_of_roots (hR : RootsOn K F k rt B) :
    RootSys K (fun σ => k σ + 1) (psiR k rt B) (xiR k rt B) := by
  refine ⟨fun σ hσ c _ => xiR_cont hR hσ c, fun σ hσ c hc p hp => xiR_le hR hσ hc hp,
    fun σ hσ c hc p hp => xiR_lt hR hσ hc hp, fun σ hσ τ hτ hτσ _ c hc p hp => ?_,
    fun σ τ => monoize_mono _, fun σ hσ τ hτ ρ hρ hρτ _ hτσ _ c => ?_,
    fun σ hσ τ hτ hτσ _ c => monoize_le (rawR_le σ τ) c, fun σ hσ τ hτ hτσ _ => ?_,
    fun σ hσ τ hτ hτσ _ => ?_⟩
  · rw [psiR_eq hR hσ hτ hτσ]; exact xiR_restr hR hσ hτ hτσ hc hp
  · rw [psiR_eq hR hσ hτ hτσ, psiR_eq hR hτ hρ hρτ, psiR_eq hR hσ hρ (hρτ.trans hτσ)]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp [rawR]
    by_cases hck : c ≤ k σ
    · obtain ⟨hj, hjx⟩ := idxR_spec hR hσ hτ hτσ h0 hck
      have hraw : rawR k rt B σ τ c = idxR k rt B σ τ c := by
        unfold rawR; rw [if_neg (by omega), if_pos hck]
      have hraw' : rawR k rt B σ ρ c = idxR k rt B σ ρ c := by
        unfold rawR; rw [if_neg (by omega), if_pos hck]
      rw [hraw, hraw']
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
      have hraw'' : rawR k rt B τ ρ (idxR k rt B σ τ c) = idxR k rt B τ ρ (idxR k rt B σ τ c) := by
        unfold rawR; rw [if_neg (by omega), if_pos hj2]
      rw [hraw'']
      obtain ⟨hi, hix⟩ := idxR_spec hR hτ hρ hρτ hj1 hj2
      obtain ⟨hi', hix'⟩ := idxR_spec hR hσ hρ (hρτ.trans hτσ) h0 hck
      have hx₀ := bary_mem_openSimplex (K.nonempty_of_mem_faces hρ)
      have hxτ : bary ρ ∈ convexHull ℝ (↑τ : Set E) :=
        convexHull_mono (Finset.coe_subset.2 hρτ) (openSimplex_subset_convexHull ρ hx₀)
      have e := xiR_restr hR hσ hτ hτσ (c := c) (by omega) hxτ
      rw [hraw, hix _ hx₀] at e
      rw [hix' _ hx₀] at e
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hR.lt ρ hρ _ hi _ hi' h _ hx₀; linarith
      · have := hR.lt ρ hρ _ hi' _ hi h _ hx₀; linarith
    · have hraw : rawR k rt B σ τ c = k τ + 1 := by
        unfold rawR; rw [if_neg (by omega), if_neg hck]
      have hraw' : rawR k rt B σ ρ c = k ρ + 1 := by
        unfold rawR; rw [if_neg (by omega), if_neg hck]
      rw [hraw, hraw']
      unfold rawR; rw [if_neg (by omega), if_neg (by omega)]
  · rw [psiR_eq hR hσ hτ hτσ]
    unfold rawR; rw [if_neg (by omega), if_neg (by omega)]
  · rw [psiR_eq hR hσ hτ hτσ]
    simp [rawR]

/-- **The vertical homeomorphism over a subdivided base, from roots over open simplices.** -/
theorem vert_homeo_roots (hK : K.faces.Finite) (hR : RootsOn K F k rt B)
    {h : ℕ → E → ℝ} (hh : ∀ v, StrictMono fun c => h c v) :
    let M := fun σ => k σ + 1
    IsCompact (Gen.region (subdiv K) h (mS K M)) ∧
      ContinuousOn (vmap (subdiv K) (rkS K) (phiS K M (psiR k rt B)) (XiS K (xiR k rt B)) h
        (mS K M)) (Gen.region (subdiv K) h (mS K M)) ∧
      InjOn (vmap (subdiv K) (rkS K) (phiS K M (psiR k rt B)) (XiS K (xiR k rt B)) h (mS K M))
        (Gen.region (subdiv K) h (mS K M)) ∧
      vmap (subdiv K) (rkS K) (phiS K M (psiR k rt B)) (XiS K (xiR k rt B)) h (mS K M) ''
        Gen.region (subdiv K) h (mS K M) =
        actRegion (subdiv K) (rkS K) (mS K M) (XiS K (xiR k rt B)) :=
  vert_homeo_rootSys hK (rootSys_of_roots hR) (fun σ => Nat.succ_pos _) hh

end roots

end SemialgMoments.Families.OMin
