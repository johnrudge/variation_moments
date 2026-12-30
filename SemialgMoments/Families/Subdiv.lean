module

public import SemialgMoments.Families.Bary

/-!
# Barycentric subdivision, part 2

Triangulation, stage T4b. Let `K` be a simplicial complex.

* `vw F c`: the vertex weights of the combination `∑ c σ • bary σ` of the barycentres of a flag.
  They strictly decrease along the flag (`vw_lt`), which recovers the flag from the point
  (`flag_unique`).
* **`subdiv K`**: the barycentric subdivision. Its faces are the barycentre sets of flags.
* **`subdiv_space`**: `|subdiv K| = |K|`.
* `subdiv_refines`: each open simplex of `subdiv K` lies in an open simplex of a face `τ` of `K`,
  and `bary τ` is one of its vertices.
* `subdiv_finite`: the subdivision of a finite complex is finite.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
variable {K : Geometry.SimplicialComplex ℝ E}

/-- Vertex weights. -/
def vw (F : Finset (Finset E)) (c : Finset E → ℝ) (v : E) : ℝ :=
  ∑ σ ∈ F, if v ∈ σ then c σ * (σ.card : ℝ)⁻¹ else 0

theorem IsFlag.term_pos {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc : ∀ σ ∈ F, 0 < c σ) {σ : Finset E} (hσ : σ ∈ F) : 0 < c σ * (σ.card : ℝ)⁻¹ :=
  mul_pos (hc σ hσ) (inv_pos.2 (by exact_mod_cast (K.nonempty_of_mem_faces (hF.2.1 σ hσ)).card_pos))

/-- Vertex weights strictly decrease along the flag. -/
theorem vw_lt {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc : ∀ σ ∈ F, 0 < c σ) {σ : Finset E} (hσ : σ ∈ F) {u v : E} (hv : v ∈ σ) (hu : u ∉ σ) :
    vw F c u < vw F c v := by
  refine Finset.sum_lt_sum (fun ρ hρ => ?_) ⟨σ, hσ, ?_⟩
  · by_cases huρ : u ∈ ρ
    · rcases hF.subset_or_subset hρ hσ with h | h
      · exact absurd (h huρ) hu
      · simp [huρ, h hv]
    · simp only [huρ, ite_false]
      split_ifs
      · exact (hF.term_pos hc hρ).le
      · exact le_rfl
  · simp only [hu, hv, ite_false, ite_true]
    exact hF.term_pos hc hσ

theorem vw_le_of_min {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc : ∀ σ ∈ F, 0 < c σ) {ρ : Finset E} {w v : E}
    (hmin : ∀ ρ' ∈ F, w ∈ ρ' → ρ ⊆ ρ') (hv : v ∈ ρ) : vw F c w ≤ vw F c v := by
  refine Finset.sum_le_sum fun ρ' hρ' => ?_
  by_cases hw : w ∈ ρ'
  · simp [hw, hmin ρ' hρ' hw hv]
  · simp only [hw, ite_false]
    split_ifs
    · exact (hF.term_pos hc hρ').le
    · exact le_rfl

theorem flag_eq_filter_of_min {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc : ∀ σ ∈ F, 0 < c σ) {τ : Finset E} (htop : ∀ σ ∈ F, σ ⊆ τ) {σ : Finset E} (hσ : σ ∈ F)
    {w : E} (hw : w ∈ σ) (hmin : ∀ v ∈ σ, vw F c w ≤ vw F c v) :
    σ = τ.filter fun v => vw F c w ≤ vw F c v := by
  ext v
  rw [Finset.mem_filter]
  refine ⟨fun hv => ⟨htop σ hσ hv, hmin v hv⟩, fun ⟨_, hv⟩ => ?_⟩
  by_contra hvσ
  exact absurd hv (not_le.2 (vw_lt hF hc hσ hw hvσ))

theorem exists_flag_eq_filter {F : Finset (Finset E)} (hF : IsFlag K F) {c : Finset E → ℝ}
    (hc : ∀ σ ∈ F, 0 < c σ) {τ : Finset E} (hτ : τ ∈ F) (htop : ∀ σ ∈ F, σ ⊆ τ) {w : E}
    (hw : w ∈ τ) : ∃ ρ ∈ F, ρ = τ.filter fun v => vw F c w ≤ vw F c v := by
  have hne : (F.filter fun ρ => w ∈ ρ).Nonempty := ⟨τ, Finset.mem_filter.2 ⟨hτ, hw⟩⟩
  obtain ⟨ρ, hρ, hρmin⟩ := (F.filter fun ρ => w ∈ ρ).exists_min_image Finset.card hne
  obtain ⟨hρF, hwρ⟩ := Finset.mem_filter.1 hρ
  have hmin : ∀ ρ' ∈ F, w ∈ ρ' → ρ ⊆ ρ' := fun ρ' hρ' hwρ' => by
    rcases hF.subset_or_subset hρF hρ' with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hρmin ρ' (Finset.mem_filter.2 ⟨hρ', hwρ'⟩))).symm ▸
        subset_rfl
  refine ⟨ρ, hρF, ?_⟩
  ext v
  rw [Finset.mem_filter]
  refine ⟨fun hv => ⟨htop ρ hρF hv, vw_le_of_min hF hc hmin hv⟩, fun ⟨_, hv⟩ => ?_⟩
  by_contra hvρ
  exact absurd hv (not_le.2 (vw_lt hF hc hρF hwρ hvρ))

theorem flag_subset_of_vw {F G : Finset (Finset E)} (hF : IsFlag K F) (hG : IsFlag K G)
    {τ : Finset E} (hτG : τ ∈ G) (htopF : ∀ σ ∈ F, σ ⊆ τ) (htopG : ∀ σ ∈ G, σ ⊆ τ)
    {c c' : Finset E → ℝ} (hc : ∀ σ ∈ F, 0 < c σ) (hc' : ∀ σ ∈ G, 0 < c' σ)
    (heq : ∀ v ∈ τ, vw F c v = vw G c' v) : F ⊆ G := by
  intro σ hσ
  obtain ⟨w, hwσ, hmin⟩ := σ.exists_min_image (vw F c) (K.nonempty_of_mem_faces (hF.2.1 σ hσ))
  have hwτ := htopF σ hσ hwσ
  obtain ⟨ρ, hρG, hρ⟩ := exists_flag_eq_filter hG hc' hτG htopG hwτ
  rw [flag_eq_filter_of_min hF hc htopF hσ hwσ hmin]
  rw [hρ] at hρG
  convert hρG using 1
  exact Finset.filter_congr fun v hv => by rw [heq w hwτ, heq v hv]

theorem IsFlag.injOn {F : Finset (Finset E)} (hF : IsFlag K F) :
    Set.InjOn bary (F : Set (Finset E)) :=
  bary_injOn.mono fun σ hσ => hF.2.1 σ hσ

/-- Barycentric coordinates in the top face. -/
theorem flag_coords {F : Finset (Finset E)} (hF : IsFlag K F) {τ : Finset E}
    (htop : ∀ σ ∈ F, σ ⊆ τ) {x : E} (hx : x ∈ openSimplex (F.image bary)) :
    ∃ c : Finset E → ℝ, (∀ σ ∈ F, 0 < c σ) ∧ ∑ v ∈ τ, vw F c v = 1 ∧
      ∑ v ∈ τ, vw F c v • v = x := by
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hne : ∀ σ ∈ F, σ.Nonempty := fun σ hσ => K.nonempty_of_mem_faces (hF.2.1 σ hσ)
  rw [Finset.sum_image hF.injOn] at hw1 hwx
  refine ⟨fun σ => w (bary σ), fun σ hσ => hw0 _ (Finset.mem_image_of_mem _ hσ), ?_, ?_⟩
  · exact (sum_coeff_eq htop hne _).trans hw1
  · exact (sum_bary_eq htop _).symm.trans hwx

/-- **A point of an open flag simplex determines the flag.** -/
theorem flag_unique {F G : Finset (Finset E)} (hF : IsFlag K F) (hG : IsFlag K G) {x : E}
    (hxF : x ∈ openSimplex (F.image bary)) (hxG : x ∈ openSimplex (G.image bary)) : F = G := by
  obtain ⟨τ, hτF, htopF⟩ := hF.exists_top
  obtain ⟨τ', hτG, htopG⟩ := hG.exists_top
  have hττ' : τ = τ' := SimplicialComplex.eq_of_mem_openSimplex (hF.2.1 τ hτF) (hG.2.1 τ' hτG)
    (openSimplex_flag_subset hF hτF htopF hxF) (openSimplex_flag_subset hG hτG htopG hxG)
  subst hττ'
  obtain ⟨c, hc, hc1, hcx⟩ := flag_coords hF htopF hxF
  obtain ⟨c', hc', hc1', hcx'⟩ := flag_coords hG htopG hxG
  have heq := (K.indep (hF.2.1 τ hτF)).eq_of_sum_eq_sum_subtype (w₁ := vw F c) (w₂ := vw G c')
    (hc1.trans hc1'.symm) (hcx.trans hcx'.symm)
  exact Finset.Subset.antisymm (flag_subset_of_vw hF hG hτG htopF htopG hc hc' heq)
    (flag_subset_of_vw hG hF hτF htopG htopF hc' hc fun v hv => (heq v hv).symm)

theorem image_filter_bary {F : Finset (Finset E)} {t : Finset E} (ht : t ⊆ F.image bary) :
    (F.filter fun σ => bary σ ∈ t).image bary = t := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨σ, ⟨_, hσ⟩, rfl⟩; exact hσ
  · intro hy
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (ht hy)
    exact ⟨σ, ⟨hσ, hy⟩, rfl⟩

theorem IsFlag.filter {F : Finset (Finset E)} (hF : IsFlag K F) {t : Finset E}
    (ht : t ⊆ F.image bary) (hne : t.Nonempty) : IsFlag K (F.filter fun σ => bary σ ∈ t) := by
  refine ⟨?_, fun σ hσ => hF.2.1 σ (Finset.mem_filter.1 hσ).1,
    hF.2.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (ht hy)
  exact ⟨σ, Finset.mem_filter.2 ⟨hσ, hy⟩⟩

theorem exists_flag_of_mem_convexHull {F : Finset (Finset E)} (hF : IsFlag K F) {x : E}
    (hx : x ∈ convexHull ℝ (↑(F.image bary) : Set E)) :
    ∃ F' ⊆ F, IsFlag K F' ∧ x ∈ openSimplex (F'.image bary) := by
  obtain ⟨t, ht, hne, hxt⟩ := exists_openSimplex_of_mem_convexHull hx
  refine ⟨_, Finset.filter_subset _ _, hF.filter ht hne, ?_⟩
  rwa [image_filter_bary ht]

/-- The faces of the barycentric subdivision. -/
def sdFaces (K : Geometry.SimplicialComplex ℝ E) : Set (Finset E) :=
  {s | ∃ F, IsFlag K F ∧ s = F.image bary}

/-- **The barycentric subdivision.** -/
def subdiv (K : Geometry.SimplicialComplex ℝ E) : Geometry.SimplicialComplex ℝ E where
  faces := sdFaces K
  isRelLowerSet_faces := by
    rintro t ⟨F, hF, rfl⟩
    refine ⟨hF.1.image _, fun u hut hu => ⟨_, hF.filter hut hu, (image_filter_bary hut).symm⟩⟩
  indep := by
    rintro s ⟨F, hF, rfl⟩
    exact flag_affineIndependent hF
  inter_subset_convexHull := by
    rintro s t ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩ x ⟨hxF, hxG⟩
    obtain ⟨F', hF'F, hF', hxF'⟩ := exists_flag_of_mem_convexHull hF hxF
    obtain ⟨G', hG'G, hG', hxG'⟩ := exists_flag_of_mem_convexHull hG hxG
    have hFG := flag_unique hF' hG' hxF' hxG'
    refine convexHull_mono ?_ (openSimplex_subset_convexHull _ hxF')
    intro y hy
    refine ⟨?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.image_subset_image hF'F (Finset.mem_coe.1 hy))
    · rw [hFG] at hy
      exact Finset.mem_coe.2 (Finset.image_subset_image hG'G (Finset.mem_coe.1 hy))

theorem subdiv_refines {s : Finset E} (hs : s ∈ (subdiv K).faces) :
    ∃ τ ∈ K.faces, openSimplex s ⊆ openSimplex τ ∧ bary τ ∈ s ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (τ : Set E) := by
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨τ, hτF, htop⟩ := hF.exists_top
  refine ⟨τ, hF.2.1 τ hτF, openSimplex_flag_subset hF hτF htop,
    Finset.mem_image_of_mem _ hτF, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  intro y hy
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact convexHull_mono (Finset.coe_subset.2 (htop σ hσ))
    (openSimplex_subset_convexHull σ (bary_mem_openSimplex (K.nonempty_of_mem_faces (hF.2.1 σ hσ))))

/-- Every point of a face of `K` lies in a simplex of the subdivision. -/
theorem mem_subdiv_of_convexHull :
    ∀ (k : ℕ) (τ : Finset E), τ ∈ K.faces → τ.card = k → ∀ x ∈ convexHull ℝ (τ : Set E),
      ∃ F, IsFlag K F ∧ (∀ σ ∈ F, σ ⊆ τ) ∧ x ∈ convexHull ℝ (↑(F.image bary) : Set E) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ hτ hk x hx
  obtain ⟨a, ha0, ha1, hax⟩ := Finset.mem_convexHull'.1 hx
  have hne := K.nonempty_of_mem_faces hτ
  obtain ⟨v₀, hv₀, hmin⟩ := τ.exists_min_image a hne
  set m := a v₀
  have hkk : (0 : ℝ) < τ.card := by exact_mod_cast hne.card_pos
  set kk : ℝ := (τ.card : ℝ)
  have hsum : ∑ v ∈ τ, (a v - m) = 1 - kk * m := by
    rw [Finset.sum_sub_distrib, ha1, Finset.sum_const, nsmul_eq_mul]
  have hs1 : kk * m ≤ 1 := by
    have : 0 ≤ ∑ v ∈ τ, (a v - m) := Finset.sum_nonneg fun v hv => sub_nonneg.2 (hmin v hv)
    linarith
  have hm0 : 0 ≤ m := ha0 v₀ hv₀
  have hbary : (kk * m) • bary τ = ∑ v ∈ τ, m • v := by
    rw [bary, smul_smul, mul_comm kk m, mul_assoc, mul_inv_cancel₀ hkk.ne', mul_one,
      Finset.smul_sum]
  have hflag1 : IsFlag K {τ} := ⟨singleton_nonempty τ, fun σ hσ => by
    rw [Finset.mem_singleton.1 hσ]; exact hτ, by rw [Finset.coe_singleton]; exact
    Set.subsingleton_singleton.isChain⟩
  by_cases hs : kk * m = 1
  · -- `x` is the barycentre
    refine ⟨{τ}, hflag1, fun σ hσ => (Finset.mem_singleton.1 hσ) ▸ subset_rfl,
      subset_convexHull ℝ _ ?_⟩
    have hall : ∀ v ∈ τ, a v - m = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
      sub_nonneg.2 (hmin v hv)).1 (by rw [hsum, hs, sub_self])
    have : x = bary τ := by
      rw [← one_smul ℝ (bary τ), ← hs, hbary, ← hax]
      exact Finset.sum_congr rfl fun v hv => by rw [sub_eq_zero.1 (hall v hv)]
    rw [this]; simp
  · have hs' : kk * m < 1 := lt_of_le_of_ne hs1 hs
    have h1s : (1 - kk * m) ≠ 0 := by linarith
    set b : E → ℝ := fun v => (a v - m) / (1 - kk * m)
    set y : E := ∑ v ∈ τ, b v • v
    have hb0 : ∀ v ∈ τ, 0 ≤ b v := fun v hv =>
      div_nonneg (sub_nonneg.2 (hmin v hv)) (by linarith)
    have hb1 : ∑ v ∈ τ, b v = 1 := by
      simp only [b]; rw [← Finset.sum_div, hsum, div_self h1s]
    have hbv₀ : b v₀ = 0 := by simp [b, m]
    set τ' := τ.erase v₀
    have hb1' : ∑ v ∈ τ', b v = 1 := by rw [Finset.sum_erase _ hbv₀]; exact hb1
    have hy' : ∑ v ∈ τ', b v • v = y := by
      rw [Finset.sum_erase _ (by rw [hbv₀, zero_smul])]
    have hne' : τ'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hb1'
      exact zero_ne_one hb1'
    have hτ' : τ' ∈ K.faces := K.down_closed hτ (Finset.erase_subset _ _) hne'
    have hcard : τ'.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hv₀
    have hyτ' : y ∈ convexHull ℝ (τ' : Set E) :=
      Finset.mem_convexHull'.2 ⟨b, fun v hv => hb0 v (Finset.mem_of_mem_erase hv), hb1', hy'⟩
    obtain ⟨F', hF', hF'τ', hyF'⟩ := ih _ hcard τ' hτ' rfl y hyτ'
    have hF'τ : ∀ σ ∈ F', σ ⊆ τ := fun σ hσ => (hF'τ' σ hσ).trans (Finset.erase_subset _ _)
    have hflag : IsFlag K (insert τ F') := by
      refine ⟨Finset.insert_nonempty _ _, fun σ hσ => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hσ with rfl | h
        · exact hτ
        · exact hF'.2.1 σ h
      · rw [Finset.coe_insert]
        exact hF'.2.2.insert fun σ hσ _ => Or.inr (hF'τ σ hσ)
    refine ⟨insert τ F', hflag, fun σ hσ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hσ with rfl | h
      · exact subset_rfl
      · exact hF'τ σ h
    · have hb : bary τ ∈ convexHull ℝ (↑((insert τ F').image bary) : Set E) :=
        subset_convexHull ℝ _ (by simp)
      have hy : y ∈ convexHull ℝ (↑((insert τ F').image bary) : Set E) :=
        convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image
          (Finset.subset_insert _ _))) hyF'
      have hxeq : (kk * m) • bary τ + (1 - kk * m) • y = x := by
        have : (1 - kk * m) • y = ∑ v ∈ τ, (a v - m) • v := by
          simp only [y, b, Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun v _ => by rw [mul_div_cancel₀ _ h1s]
        rw [hbary, this, ← Finset.sum_add_distrib, ← hax]
        exact Finset.sum_congr rfl fun v _ => by rw [← add_smul, add_sub_cancel]
      rw [← hxeq]
      exact convex_convexHull ℝ _ hb hy (by positivity) (by linarith) (by ring)

/-- **The subdivision has the same space.** -/
theorem subdiv_space : (subdiv K).space = K.space := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨τ, hτ, -, -, hsub⟩ := subdiv_refines hs
    exact ⟨τ, hτ, hsub hx⟩
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨F, hF, -, hxF⟩ := mem_subdiv_of_convexHull _ τ hτ rfl x hx
    exact ⟨_, ⟨F, hF, rfl⟩, hxF⟩

theorem subdiv_finite (hK : K.faces.Finite) : (subdiv K).faces.Finite := by
  refine ((hK.toFinset.powerset).image fun F => F.image bary).finite_toSet.subset ?_
  rintro s ⟨F, hF, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨F, Finset.mem_powerset.2 fun σ hσ => hK.mem_toFinset.2 (hF.2.1 σ hσ), rfl⟩

end SemialgMoments.Families.OMin
