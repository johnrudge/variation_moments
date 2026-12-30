module

public import SemialgMoments.Families.OAITriang

/-!
# PL triviality over an interval free of vertices

Hardt over `(0, ε)`, stage H1. Let `K` be a simplicial complex and `r` a continuous linear form
with no vertex value in `(a, b)`. In a closed simplex `s`, a point `p` of the slab
`a < r < b` splits as `p = (1 - λ) qL + λ qH`, with `qL` on the low face (`r ≤ a`) and `qH` on
the high face (`r ≥ b`). Moving `λ` so that the level becomes `t` gives `slide s t p`.

* `slide_level`: `r (slide s t p) = t`;
* `slide_mem`: `slide s t p` stays in the closed simplex;
* `slide_slide`: `slide s t' (slide s t p) = slide s t' p` (so slides are mutually inverse);
* `slide_sub`: slides agree on faces.
* **`pl_trivial`**: the global slide `gslide` is a jointly continuous family of fibre maps.
  They are mutually inverse between levels and preserve every closed face, so a finite complex
  is PL-trivial over any interval free of vertex values of `r`.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable (r : E →L[ℝ] ℝ) (a : ℝ)

/-- Weight of the high vertices. -/
def hiW (s : Finset E) (p : E) : ℝ := ∑ v ∈ s.filter (fun v => ¬ r v ≤ a), bc s p v

/-- Weighted sum of the low vertices. -/
def loSum (s : Finset E) (p : E) : E := ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v • v

/-- Weighted sum of the high vertices. -/
def hiSum (s : Finset E) (p : E) : E := ∑ v ∈ s.filter (fun v => ¬ r v ≤ a), bc s p v • v

/-- The low end of the slide segment. -/
def qL (s : Finset E) (p : E) : E := (1 - hiW r a s p)⁻¹ • loSum r a s p

/-- The high end of the slide segment. -/
def qH (s : Finset E) (p : E) : E := (hiW r a s p)⁻¹ • hiSum r a s p

/-- The parameter of the point at level `t` on the slide segment. -/
def lamT (s : Finset E) (t : ℝ) (p : E) : ℝ :=
  (t - r (qL r a s p)) / (r (qH r a s p) - r (qL r a s p))

/-- The slide of `p` to level `t`. -/
def slide (s : Finset E) (t : ℝ) (p : E) : E :=
  (1 - lamT r a s t p) • qL r a s p + lamT r a s t p • qH r a s p

variable {r a}

theorem loSum_add_hiSum (s : Finset E) (p : E) (hp : p ∈ convexHull ℝ (↑s : Set E)) :
    loSum r a s p + hiSum r a s p = p := by
  unfold loSum hiSum
  rw [Finset.sum_filter_add_sum_filter_not]
  exact (bc_spec hp).2.2

theorem loW_add_hiW (s : Finset E) (p : E) (hp : p ∈ convexHull ℝ (↑s : Set E)) :
    ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v + hiW r a s p = 1 := by
  unfold hiW
  rw [Finset.sum_filter_add_sum_filter_not]
  exact (bc_spec hp).2.1

theorem r_loSum_le (s : Finset E) {p : E} (hp : p ∈ convexHull ℝ (↑s : Set E)) :
    r (loSum r a s p) ≤ a * (1 - hiW r a s p) := by
  have h1 := loW_add_hiW (r := r) (a := a) s p hp
  unfold loSum
  rw [map_sum, show 1 - hiW r a s p = ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v by linarith,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [map_smul, smul_eq_mul, mul_comm a]
  exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hv).2
    ((bc_spec hp).1 v (Finset.mem_filter.1 hv).1)

theorem r_hiSum_ge {b : ℝ} (s : Finset E) (hgap : ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) {p : E}
    (hp : p ∈ convexHull ℝ (↑s : Set E)) : b * hiW r a s p ≤ r (hiSum r a s p) := by
  unfold hiSum hiW
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨hvs, hv'⟩ := Finset.mem_filter.1 hv
  rw [map_smul, smul_eq_mul, mul_comm b]
  exact mul_le_mul_of_nonneg_left ((hgap v hvs).resolve_left hv') ((bc_spec hp).1 v hvs)

section slab
variable {b : ℝ} {s : Finset E} (hgap : ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) {p : E}
  (hp : p ∈ convexHull ℝ (↑s : Set E)) (hpa : a < r p) (hpb : r p < b)
include hgap hp hpa hpb

theorem hiW_mem : 0 < hiW r a s p ∧ hiW r a s p < 1 := by
  have h1 := loW_add_hiW (r := r) (a := a) s p hp
  have h2 := loSum_add_hiSum (r := r) (a := a) s p hp
  have hL := r_loSum_le (r := r) (a := a) s hp
  have hH := r_hiSum_ge s hgap hp
  have hrp : r p = r (loSum r a s p) + r (hiSum r a s p) := by rw [← map_add, h2]
  have hW0 : 0 ≤ hiW r a s p :=
    Finset.sum_nonneg fun v hv => (bc_spec hp).1 v (Finset.mem_filter.1 hv).1
  have hL0 : 0 ≤ ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v :=
    Finset.sum_nonneg fun v hv => (bc_spec hp).1 v (Finset.mem_filter.1 hv).1
  constructor
  · rcases eq_or_lt_of_le hW0 with h0 | h0
    · -- no high weight: the high sum vanishes
      exfalso
      have hz : ∀ v ∈ s.filter (fun v => ¬ r v ≤ a), bc s p v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
          (bc_spec hp).1 v (Finset.mem_filter.1 hv).1).1 h0.symm
      have hHs : hiSum r a s p = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
      rw [hHs, map_zero, add_zero] at hrp
      rw [← h0, sub_zero, mul_one] at hL
      linarith
    · exact h0
  · by_contra hcon
    push Not at hcon
    have hW1 : hiW r a s p = 1 := le_antisymm (by linarith) hcon
    have hz : ∀ v ∈ s.filter (fun v => r v ≤ a), bc s p v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        (bc_spec hp).1 v (Finset.mem_filter.1 hv).1).1 (by linarith)
    have hLs : loSum r a s p = 0 := Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
    rw [hLs, map_zero, zero_add] at hrp
    rw [hW1, mul_one] at hH
    linarith

/-- The endpoints of the slide segment straddle the slab. -/
theorem slide_ends : r (qL r a s p) ≤ a ∧ b ≤ r (qH r a s p) := by
  obtain ⟨h0, h1⟩ := hiW_mem hgap hp hpa hpb
  have hL := r_loSum_le (r := r) (a := a) s hp
  have hH := r_hiSum_ge s hgap hp
  unfold qL qH
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · rw [inv_mul_le_iff₀ (by linarith)]; linarith
  · rw [le_inv_mul_iff₀ h0]; linarith

theorem slide_level (t : ℝ) : r (slide r a s t p) = t := by
  obtain ⟨e1, e2⟩ := slide_ends hgap hp hpa hpb
  have hab : a < b := hpa.trans hpb
  unfold slide lamT
  generalize qL r a s p = x at e1 ⊢
  generalize qH r a s p = y at e2 ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hden : r y - r x ≠ 0 := by linarith
  field_simp
  ring

theorem lamT_mem (t : ℝ) (ht : a < t) (ht' : t < b) :
    0 < lamT r a s t p ∧ lamT r a s t p < 1 := by
  obtain ⟨e1, e2⟩ := slide_ends hgap hp hpa hpb
  have hden : 0 < r (qH r a s p) - r (qL r a s p) := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩

theorem lamT_self : lamT r a s (r p) p = hiW r a s p := by
  obtain ⟨e1, e2⟩ := slide_ends hgap hp hpa hpb
  obtain ⟨h0, h1⟩ := hiW_mem hgap hp hpa hpb
  have hden : r (qH r a s p) - r (qL r a s p) ≠ 0 := by linarith
  have hp' : r p = (1 - hiW r a s p) * r (qL r a s p) + hiW r a s p * r (qH r a s p) := by
    unfold qL qH
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (by linarith), mul_inv_cancel₀ h0.ne', one_mul, one_mul, ← map_add,
      loSum_add_hiSum s p hp]
  unfold lamT
  rw [div_eq_iff hden, hp']
  ring

/-- Sliding to the own level is the identity. -/
theorem slide_self : slide r a s (r p) p = p := by
  obtain ⟨h0, h1⟩ := hiW_mem hgap hp hpa hpb
  unfold slide
  rw [lamT_self hgap hp hpa hpb]
  unfold qL qH
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (by linarith), mul_inv_cancel₀ h0.ne', one_smul,
    one_smul, loSum_add_hiSum s p hp]

/-- **The barycentric coordinates of a slid point.** -/
theorem slide_coords (hs : AffineIndependent ℝ ((↑) : s → E)) (t : ℝ) (ht : a < t) (ht' : t < b) :
    ∀ v ∈ s, bc s (slide r a s t p) v = if r v ≤ a then
      (1 - lamT r a s t p) * ((1 - hiW r a s p)⁻¹ * bc s p v)
    else lamT r a s t p * ((hiW r a s p)⁻¹ * bc s p v) := by
  obtain ⟨hW0, hW1⟩ := hiW_mem hgap hp hpa hpb
  obtain ⟨hl0, hl1⟩ := lamT_mem hgap hp hpa hpb t ht ht'
  have hLW := loW_add_hiW (r := r) (a := a) s p hp
  have hμ0 := (bc_spec hp).1
  refine bc_unique hs ⟨fun v hv => ?_, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.2 (by linarith)) (hμ0 v hv))
    · exact mul_nonneg hl0.le (mul_nonneg (inv_nonneg.2 hW0.le) (hμ0 v hv))
  · rw [Finset.sum_ite, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    change (1 - lamT r a s t p) * ((1 - hiW r a s p)⁻¹ *
      ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v) + lamT r a s t p * ((hiW r a s p)⁻¹ *
        hiW r a s p) = 1
    rw [show ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v = 1 - hiW r a s p by linarith,
      inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ hW0.ne']
    ring
  · simp only [ite_smul]
    rw [Finset.sum_ite]
    simp only [← smul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    rfl

/-- **Slides are mutually inverse.** -/
theorem slide_slide (hs : AffineIndependent ℝ ((↑) : s → E)) (t : ℝ) (ht : a < t) (ht' : t < b)
    (t' : ℝ) : slide r a s t' (slide r a s t p) = slide r a s t' p := by
  obtain ⟨hW0, hW1⟩ := hiW_mem hgap hp hpa hpb
  obtain ⟨hl0, hl1⟩ := lamT_mem hgap hp hpa hpb t ht ht'
  have hc := slide_coords hgap hp hpa hpb hs t ht ht'
  have hW' : hiW r a s (slide r a s t p) = lamT r a s t p := by
    unfold hiW
    rw [Finset.sum_congr rfl fun v hv => by
      rw [hc v (Finset.mem_filter.1 hv).1, if_neg (Finset.mem_filter.1 hv).2],
      ← Finset.mul_sum, ← Finset.mul_sum]
    change lamT r a s t p * ((hiW r a s p)⁻¹ * hiW r a s p) = _
    rw [inv_mul_cancel₀ hW0.ne', mul_one]
  have hL' : loSum r a s (slide r a s t p) =
      ((1 - lamT r a s t p) * (1 - hiW r a s p)⁻¹) • loSum r a s p := by
    unfold loSum
    rw [Finset.sum_congr rfl fun v hv => by
      rw [hc v (Finset.mem_filter.1 hv).1, if_pos (Finset.mem_filter.1 hv).2], Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_assoc]
  have hH' : hiSum r a s (slide r a s t p) =
      (lamT r a s t p * (hiW r a s p)⁻¹) • hiSum r a s p := by
    unfold hiSum
    rw [Finset.sum_congr rfl fun v hv => by
      rw [hc v (Finset.mem_filter.1 hv).1, if_neg (Finset.mem_filter.1 hv).2], Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_assoc]
  have hqL : qL r a s (slide r a s t p) = qL r a s p := by
    unfold qL; rw [hW', hL', smul_smul, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  have hqH : qH r a s (slide r a s t p) = qH r a s p := by
    unfold qH; rw [hW', hH', smul_smul, ← mul_assoc, inv_mul_cancel₀ hl0.ne', one_mul]
  conv_lhs => rw [slide, lamT, hqL, hqH]
  rfl

theorem qL_mem : qL r a s p ∈ convexHull ℝ (↑s : Set E) := by
  obtain ⟨hW0, hW1⟩ := hiW_mem hgap hp hpa hpb
  have hLW := loW_add_hiW (r := r) (a := a) s p hp
  have hμ0 := (bc_spec hp).1
  refine Finset.mem_convexHull'.2 ⟨fun v => if r v ≤ a then (1 - hiW r a s p)⁻¹ * bc s p v else 0,
    fun v hv => ?_, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact mul_nonneg (inv_nonneg.2 (by linarith)) (hμ0 v hv)
    · exact le_rfl
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
      show ∑ v ∈ s.filter (fun v => r v ≤ a), bc s p v = 1 - hiW r a s p by linarith,
      inv_mul_cancel₀ (by linarith)]
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [← smul_smul]
    rw [← Finset.smul_sum]; rfl

theorem qH_mem : qH r a s p ∈ convexHull ℝ (↑s : Set E) := by
  obtain ⟨hW0, hW1⟩ := hiW_mem hgap hp hpa hpb
  have hμ0 := (bc_spec hp).1
  refine Finset.mem_convexHull'.2 ⟨fun v => if r v ≤ a then 0 else (hiW r a s p)⁻¹ * bc s p v,
    fun v hv => ?_, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 hW0.le) (hμ0 v hv)
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hW0.ne'
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    simp only [← smul_smul]
    rw [← Finset.smul_sum]; rfl

theorem slide_mem (t : ℝ) (ht : a < t) (ht' : t < b) :
    slide r a s t p ∈ convexHull ℝ (↑s : Set E) := by
  obtain ⟨hl0, hl1⟩ := lamT_mem hgap hp hpa hpb t ht ht'
  exact (convex_convexHull ℝ _) (qL_mem hgap hp hpa hpb) (qH_mem hgap hp hpa hpb)
    (by linarith) hl0.le (by ring)

end slab

theorem sum_filter_sub {s w : Finset E} (hw : w ⊆ s) (P : E → Prop) [DecidablePred P]
    {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ v ∈ s.filter P, (if v ∈ w then f v else 0) = ∑ v ∈ w.filter P, f v := by
  rw [Finset.sum_ite_mem]
  congr 1
  ext v
  simp only [Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨⟨hw h1, h2⟩, h1⟩⟩

/-- **Slides agree on faces.** -/
theorem slide_sub {s w : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (hw : w ⊆ s) {p : E}
    (hp : p ∈ convexHull ℝ (↑w : Set E)) (t : ℝ) : slide r a s t p = slide r a w t p := by
  have hb : ∀ v ∈ s, bc s p v = if v ∈ w then bc w p v else 0 := fun v hv => bc_sub hs hw hp hv
  have h1 : hiW r a s p = hiW r a w p := by
    unfold hiW
    rw [Finset.sum_congr rfl fun v hv => hb v (Finset.mem_filter.1 hv).1]
    exact sum_filter_sub hw _ _
  have h2 : loSum r a s p = loSum r a w p := by
    unfold loSum
    rw [Finset.sum_congr rfl fun v hv => by rw [hb v (Finset.mem_filter.1 hv).1, ite_smul,
      zero_smul]]
    exact sum_filter_sub hw _ _
  have h3 : hiSum r a s p = hiSum r a w p := by
    unfold hiSum
    rw [Finset.sum_congr rfl fun v hv => by rw [hb v (Finset.mem_filter.1 hv).1, ite_smul,
      zero_smul]]
    exact sum_filter_sub hw _ _
  simp only [slide, lamT, qL, qH, h1, h2, h3]

/-! ## Continuity -/

/-- The slab domain over one simplex. -/
def slab (r : E →L[ℝ] ℝ) (a b : ℝ) (S : Set E) : Set (ℝ × E) :=
  {z | a < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ a < r z.2 ∧ r z.2 < b}

theorem continuousOn_slide {b : ℝ} {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hgap : ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) :
    ContinuousOn (fun z : ℝ × E => slide r a s z.1 z.2) (slab r a b (convexHull ℝ (↑s : Set E))) := by
  have hsub : slab r a b (convexHull ℝ (↑s : Set E)) ⊆ Prod.snd ⁻¹' convexHull ℝ (↑s : Set E) :=
    fun z hz => hz.2.2.1
  have hbc : ∀ v, ContinuousOn (fun z : ℝ × E => bc s z.2 v) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    fun v => (continuousOn_bc hs v).comp continuous_snd.continuousOn hsub
  have hW : ContinuousOn (fun z : ℝ × E => hiW r a s z.2) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    continuousOn_finset_sum _ fun v _ => hbc v
  have hL : ContinuousOn (fun z : ℝ × E => loSum r a s z.2) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    continuousOn_finset_sum _ fun v _ => (hbc v).smul continuousOn_const
  have hH : ContinuousOn (fun z : ℝ × E => hiSum r a s z.2) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    continuousOn_finset_sum _ fun v _ => (hbc v).smul continuousOn_const
  have hqL : ContinuousOn (fun z : ℝ × E => qL r a s z.2) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    ((continuousOn_const.sub hW).inv₀ fun z hz => by
      have := (hiW_mem hgap hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).2
      exact sub_ne_zero.2 (ne_of_gt this)).smul hL
  have hqH : ContinuousOn (fun z : ℝ × E => qH r a s z.2) (slab r a b (convexHull ℝ (↑s : Set E))) :=
    (hW.inv₀ fun z hz => (hiW_mem hgap hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).1.ne').smul hH
  have hlam : ContinuousOn (fun z : ℝ × E => lamT r a s z.1 z.2)
      (slab r a b (convexHull ℝ (↑s : Set E))) := by
    refine (continuous_fst.continuousOn.sub (r.continuous.comp_continuousOn hqL)).div
      ((r.continuous.comp_continuousOn hqH).sub (r.continuous.comp_continuousOn hqL)) fun z hz => ?_
    obtain ⟨e1, e2⟩ := slide_ends hgap hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
    have : a < b := hz.1.trans hz.2.1
    linarith
  exact ((continuousOn_const.sub hlam).smul hqL).add (hlam.smul hqH)

/-- The slide on the whole complex. -/
def gslide (K : Geometry.SimplicialComplex ℝ E) (r : E →L[ℝ] ℝ) (a t : ℝ) (p : E) : E :=
  slide r a (carrier K p) t p

variable {K : Geometry.SimplicialComplex ℝ E}

theorem gslide_eq {s : Finset E} (hs : s ∈ K.faces) {p : E} (hp : p ∈ convexHull ℝ (↑s : Set E))
    (t : ℝ) : gslide K r a t p = slide r a s t p := by
  obtain ⟨h1, -, h3⟩ := carrier_sub hs hp
  exact (slide_sub (K.indep hs) h1 (openSimplex_subset_convexHull _ h3) t).symm

/-- **Joint continuity of the global slide.** -/
theorem continuousOn_gslide (hK : K.faces.Finite) {b : ℝ}
    (hgap : ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) :
    ContinuousOn (fun z : ℝ × E => gslide K r a z.1 z.2) (slab r a b K.space) := by
  haveI : Finite K.faces := hK.to_subtype
  have hsp : slab r a b K.space = ⋃ s : K.faces, slab r a b (convexHull ℝ (↑(s : Finset E) : Set E)) := by
    ext z
    simp only [slab, mem_setOf_eq, mem_iUnion, Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨h1, h2, ⟨s, hs, hp⟩, h4, h5⟩; exact ⟨⟨s, hs⟩, h1, h2, hp, h4, h5⟩
    · rintro ⟨s, h1, h2, hp, h4, h5⟩; exact ⟨h1, h2, ⟨s, s.2, hp⟩, h4, h5⟩
  rw [hsp]
  intro z hz
  rw [ContinuousWithinAt, nhdsWithin_iUnion]
  refine Filter.tendsto_iSup.2 fun s => ?_
  have hcl : IsClosed (Prod.snd ⁻¹' convexHull ℝ (↑(s : Finset E) : Set E) : Set (ℝ × E)) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s : Finset E).finite_toSet).isClosed.preimage
      continuous_snd
  by_cases hzs : z.2 ∈ convexHull ℝ (↑(s : Finset E) : Set E)
  · have hzs' : z ∈ slab r a b (convexHull ℝ (↑(s : Finset E) : Set E)) := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact ⟨hi.1, hi.2.1, hzs, hi.2.2.2⟩
    have hc := continuousOn_slide (K.indep s.2) (hgap s s.2) z hzs'
    have heq : EqOn (fun z : ℝ × E => gslide K r a z.1 z.2) (fun z => slide r a s z.1 z.2)
        (slab r a b (convexHull ℝ (↑(s : Finset E) : Set E))) :=
      fun w hw => gslide_eq s.2 hw.2.2.1 w.1
    exact (hc.congr heq (heq hzs')).tendsto
  · have : z ∉ closure (slab r a b (convexHull ℝ (↑(s : Finset E) : Set E))) := fun h =>
      hzs (closure_minimal (fun w hw => hw.2.2.1) hcl h)
    exact continuousWithinAt_of_notMem_closure this

section global
variable {b : ℝ} (hgap : ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) {p : E} (hp : p ∈ K.space)
  (hpa : a < r p) (hpb : r p < b)
include hgap hp hpa hpb

theorem gslide_level (t : ℝ) : r (gslide K r a t p) = t := by
  obtain ⟨hc, hpc⟩ := carrier_spec hp
  exact slide_level (hgap _ hc) (openSimplex_subset_convexHull _ hpc) hpa hpb t

theorem gslide_self : gslide K r a (r p) p = p := by
  obtain ⟨hc, hpc⟩ := carrier_spec hp
  exact slide_self (hgap _ hc) (openSimplex_subset_convexHull _ hpc) hpa hpb

/-- The slide stays in every closed face containing the point. -/
theorem gslide_mem {w : Finset E} (hw : w ∈ K.faces) (hpw : p ∈ convexHull ℝ (↑w : Set E))
    {t : ℝ} (ht : a < t) (ht' : t < b) : gslide K r a t p ∈ convexHull ℝ (↑w : Set E) := by
  rw [gslide_eq hw hpw]
  exact slide_mem (hgap w hw) hpw hpa hpb t ht ht'

theorem gslide_space {t : ℝ} (ht : a < t) (ht' : t < b) : gslide K r a t p ∈ K.space := by
  obtain ⟨hc, hpc⟩ := carrier_spec hp
  exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, hc,
    gslide_mem hgap hp hpa hpb hc (openSimplex_subset_convexHull _ hpc) ht ht'⟩

/-- **Slides compose.** -/
theorem gslide_gslide {t : ℝ} (ht : a < t) (ht' : t < b) (t' : ℝ) :
    gslide K r a t' (gslide K r a t p) = gslide K r a t' p := by
  obtain ⟨hc, hpc⟩ := carrier_spec hp
  have hpc' := openSimplex_subset_convexHull _ hpc
  have hm := gslide_mem hgap hp hpa hpb hc hpc' ht ht'
  rw [gslide_eq hc hm, gslide_eq hc hpc']
  exact slide_slide (hgap _ hc) hpc' hpa hpb (K.indep hc) t ht ht' t'

end global

/-- **PL triviality over an interval free of vertex values.** Let `K` be a finite simplicial
complex and `r` a continuous linear form with no vertex value in `(a, b)`. Fix `t₀ ∈ (a, b)`.
The slides `h t := gslide K r a t` satisfy:
* `h` is jointly continuous on the slab;
* `h t` maps the fibre `|K| ∩ {r = t₀}` into `|K| ∩ {r = t}`, with inverse `h t₀`;
* `h t₀` is the identity on the fibre over `t₀`;
* `h t` preserves every closed face, and hence every subcomplex. -/
theorem pl_trivial (hK : K.faces.Finite) {b : ℝ}
    (hgap : ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ a ∨ b ≤ r v) {t₀ : ℝ} (ht₀ : a < t₀) (ht₀' : t₀ < b) :
    ContinuousOn (fun z : ℝ × E => gslide K r a z.1 z.2) (slab r a b K.space) ∧
    (∀ p ∈ K.space, r p = t₀ → gslide K r a t₀ p = p) ∧
    ∀ t, a < t → t < b →
      (∀ p ∈ K.space, r p = t₀ →
        gslide K r a t p ∈ K.space ∧ r (gslide K r a t p) = t ∧
          gslide K r a t₀ (gslide K r a t p) = p) ∧
      (∀ q ∈ K.space, r q = t →
        gslide K r a t₀ q ∈ K.space ∧ r (gslide K r a t₀ q) = t₀ ∧
          gslide K r a t (gslide K r a t₀ q) = q) ∧
      (∀ w ∈ K.faces, ∀ p ∈ convexHull ℝ (↑w : Set E), a < r p → r p < b →
        gslide K r a t p ∈ convexHull ℝ (↑w : Set E)) := by
  refine ⟨continuousOn_gslide hK hgap, fun p hp hpt => ?_, fun t ht ht' => ⟨?_, ?_, ?_⟩⟩
  · subst hpt; exact gslide_self hgap hp ht₀ ht₀'
  · rintro p hp rfl
    refine ⟨gslide_space hgap hp ht₀ ht₀' ht ht', gslide_level hgap hp ht₀ ht₀' t, ?_⟩
    rw [gslide_gslide hgap hp ht₀ ht₀' ht ht', gslide_self hgap hp ht₀ ht₀']
  · rintro q hq rfl
    refine ⟨gslide_space hgap hq ht ht' ht₀ ht₀', gslide_level hgap hq ht ht' t₀, ?_⟩
    rw [gslide_gslide hgap hq ht ht' ht₀ ht₀', gslide_self hgap hq ht ht']
  · intro w hw p hpw hpa hpb
    exact gslide_mem hgap (Geometry.SimplicialComplex.mem_space_iff.2 ⟨w, hw, hpw⟩) hpa hpb hw hpw
      ht ht'

end SemialgMoments.Families.OMin
