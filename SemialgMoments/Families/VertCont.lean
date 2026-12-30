module

public import SemialgMoments.Families.VertMap

/-!
# Continuity of the vertical map

Triangulation, stage T5q.

* `Yb_bump_sub`: the two PL heights of a stair differ by `bc s x w * (h (l w + 1) w - h (l w) w)`.
* `continuousOn_vf`: the interpolation is continuous on its closed stair simplex, including
  where the stair degenerates.
* `stepPrism_finite`: the step-order staircase complex is finite.
* **`continuousOn_V`**: `z ↦ (z.1, V z.1 z.2)` is continuous on the step-order staircase complex.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology Filter

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {rk : E → ℕ} {φ : E → E → ℕ → ℕ} {Ξ : E → ℕ → E → ℝ} {h : ℕ → E → ℝ} {m : E → ℕ}
variable {L : Geometry.SimplicialComplex ℝ E}

theorem Yb_bump_sub {s : Finset E} {w : E} (hw : w ∈ s) (l : E → ℕ) (x : E) :
    Yb h s (bump l w) x - Yb h s l x = bc s x w * (h (l w + 1) w - h (l w) w) := by
  unfold Yb
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
  · rw [bump_self]; ring
  · intro v _ hvw; rw [bump_of_ne _ hvw, sub_self]
  · intro hw'; exact absurd hw hw'

theorem continuousOn_vf (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0)
    {s : Finset E} (hs : s ∈ L.faces) {l : E → ℕ} {w : E} (hw : w ∈ s)
    (hl : IsState φ rk m s l) (hlb : IsState φ rk m s (bump l w)) :
    ContinuousOn (fun z : E × ℝ => vf rk φ Ξ h s l w z.1 z.2)
      (convexHull ℝ (↑(stair h s l w) : Set (E × ℝ))) := by
  have hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v := fun ℓ v => (hh v).monotone (Nat.le_succ ℓ)
  have hindep := L.indep hs
  set S := convexHull ℝ (↑(stair h s l w) : Set (E × ℝ))
  have hsub := hull_stair_sub hmono hindep hw (l := l)
  have hfst : MapsTo Prod.fst S (convexHull ℝ (↑s : Set E)) := fun z hz => (hsub hz).1
  have cf : ∀ f : E → ℝ, ContinuousOn f (convexHull ℝ (↑s : Set E)) →
      ContinuousOn (fun z : E × ℝ => f z.1) S :=
    fun f hf => hf.comp continuous_fst.continuousOn hfst
  have ca := cf _ (Ah_inv hR hh _ s hs rfl l hl).1
  have cb := cf _ (Ah_inv hR hh _ s hs rfl _ hlb).1
  have cYl := cf _ (continuousOn_Yb hindep h l)
  have cYu := cf _ (continuousOn_Yb hindep h (bump l w))
  have hδ : 0 < h (l w + 1) w - h (l w) w := sub_pos.2 ((hh w) (Nat.lt_succ_self _))
  -- the heights of the two states agree where the stair degenerates
  have hD : ∀ x ∈ convexHull ℝ (↑s : Set E), bc s x w = 0 →
      Ah rk φ Ξ h s (bump l w) x = Ah rk φ Ξ h s l x := by
    intro x hx h0
    have hxe := (bc_eq_zero_iff hindep hw hx).1 h0
    have hne : (s.erase w).Nonempty := by
      by_contra hc; rw [Finset.not_nonempty_iff_eq_empty.1 hc] at hxe; simp at hxe
    have hse := Finset.erase_subset w s
    rw [Ah_face hR hh hφ0 _ s hs rfl _ hlb _ hse hne x hxe,
      Ah_face hR hh hφ0 _ s hs rfl _ hl _ hse hne x hxe,
      Ah_congr _ _ rfl _ _ (bump_eq_on (Finset.notMem_erase w s) l)]
  intro z hz
  obtain ⟨hx, hy1, hy2⟩ := hsub hz
  by_cases hd : Yb h s (bump l w) z.1 - Yb h s l z.1 = 0
  · -- degenerate point: squeeze
    have h0 : bc s z.1 w = 0 := by
      rw [Yb_bump_sub hw] at hd
      exact (mul_eq_zero.1 hd).resolve_right hδ.ne'
    have hval : vf rk φ Ξ h s l w z.1 z.2 = Ah rk φ Ξ h s l z.1 := by
      unfold vf; rw [hd, div_zero, zero_mul, add_zero]
    show Tendsto _ _ (𝓝 (vf rk φ Ξ h s l w z.1 z.2))
    rw [hval]
    have hlim : Tendsto (fun z : E × ℝ => Ah rk φ Ξ h s (bump l w) z.1 - Ah rk φ Ξ h s l z.1)
        (𝓝[S] z) (𝓝 0) := by
      have := Filter.Tendsto.sub (cb z hz) (ca z hz)
      simp only [] at this
      rwa [hD z.1 hx h0, sub_self] at this
    have herr : Tendsto (fun z : E × ℝ => vf rk φ Ξ h s l w z.1 z.2 - Ah rk φ Ξ h s l z.1)
        (𝓝[S] z) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hlim.norm)
      filter_upwards [self_mem_nhdsWithin] with z' hz'
      obtain ⟨-, k1, k2⟩ := hsub hz'
      unfold vf
      rw [add_sub_cancel_left, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rcases eq_or_lt_of_le (sub_nonneg.2 (k1.trans k2)) with he | hlt
      · rw [← he, div_zero, abs_zero]; exact zero_le_one
      · rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 k1) hlt.le)]
        exact (div_le_one hlt).2 (by linarith)
    have := Filter.Tendsto.add (ca z hz) herr
    simp only [add_zero, add_sub_cancel] at this
    exact this
  · exact (ca z hz).add (((continuous_snd.continuousWithinAt.sub (cYl z hz)).div
      ((cYu z hz).sub (cYl z hz)) hd).mul ((cb z hz).sub (ca z hz)))

/-- **The step-order staircase complex is finite.** -/
theorem stepPrism_finite (hK : L.faces.Finite) (hfd : ∀ u ∈ L.faces, FlagData φ rk u)
    (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) : (Gen.stepPrism L hfd h m hmono).faces.Finite := by
  classical
  set Vs : Finset E := hK.toFinset.biUnion id
  set M := Vs.sup m
  set Hs : Finset ℝ := (Vs ×ˢ Finset.range (M + 1)).image fun p => h p.2 p.1
  set Q : Finset (E × ℝ) := Vs ×ˢ Hs
  refine (Q.powerset.finite_toSet).subset ?_
  intro A hA
  obtain ⟨-, s, hs, l, w, hw, hl, hlb, hr, hAs⟩ := hA
  rw [Finset.mem_coe, Finset.mem_powerset]
  refine hAs.trans ?_
  have hvs : ∀ v ∈ s, v ∈ Vs := fun v hv => Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩
  have hmM : ∀ v ∈ s, m v ≤ M := fun v hv => Finset.le_sup (f := m) (hvs v hv)
  intro z hz
  rw [stair, Finset.mem_insert] at hz
  rcases hz with rfl | hz
  · have h1 := hr w hw
    rw [bump_self] at h1
    have h2 := hmM w hw
    exact Finset.mem_product.2 ⟨hvs w hw, Finset.mem_image.2 ⟨(w, l w + 1),
      Finset.mem_product.2 ⟨hvs w hw, Finset.mem_range.2 (by omega)⟩, rfl⟩⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    have h1 := hl.1 v hv
    have h2 := hmM v hv
    exact Finset.mem_product.2 ⟨hvs v hv, Finset.mem_image.2 ⟨(v, l v),
      Finset.mem_product.2 ⟨hvs v hv, Finset.mem_range.2 (by omega)⟩, rfl⟩⟩

/-- **The vertical map is continuous on the staircase complex.** -/
theorem continuousOn_V (hR : RootData L rk m φ Ξ) (hh : ∀ v, StrictMono fun c => h c v)
    (hφ0 : ∀ u ∈ L.faces, ∀ v ∈ u, φ (top rk u) v 0 = 0) (hm : ∀ v, 0 < m v)
    (hK : L.faces.Finite) (hmono : ∀ ℓ v, h ℓ v ≤ h (ℓ + 1) v) :
    ContinuousOn (fun z : E × ℝ => (z.1, V L rk φ Ξ h m z.1 z.2))
      (Gen.stepPrism L hR.fd h m hmono).space := by
  set P := Gen.stepPrism L hR.fd h m hmono
  haveI : Finite P.faces := (stepPrism_finite hK hR.fd hmono).to_subtype
  have hsp : P.space = ⋃ A : P.faces, convexHull ℝ (↑(A : Finset (E × ℝ)) : Set (E × ℝ)) := by
    ext p
    rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s, s.2, hp⟩⟩
  rw [hsp]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun A => (Set.Finite.isCompact_convexHull (𝕜 := ℝ) A.1.finite_toSet).isClosed) fun A => ?_
  obtain ⟨-, s, hs, l, w, hw, hl, hlb, -, hAs⟩ := A.2
  have hsub : convexHull ℝ (↑(A : Finset (E × ℝ)) : Set (E × ℝ)) ⊆
      convexHull ℝ (↑(stair h s l w) : Set (E × ℝ)) := convexHull_mono (by exact_mod_cast hAs)
  have hc : ContinuousOn (fun z : E × ℝ => (z.1, vf rk φ Ξ h s l w z.1 z.2))
      (convexHull ℝ (↑(stair h s l w) : Set (E × ℝ))) :=
    continuous_fst.continuousOn.prodMk (continuousOn_vf hR hh hφ0 hs hw hl hlb)
  refine (hc.mono hsub).congr fun z hz => ?_
  simp only [V_eq_vf hR hh hφ0 hm hs hw hl hlb (hsub hz)]

end SemialgMoments.Families.OMin
