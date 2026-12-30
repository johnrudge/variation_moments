module

public import SemialgMoments.Families.Proper

/-!
# Continuous extension of root functions

**`tendsto_root`**: let `f` be continuous on `A`, bounded, with `F(x, f x) = 0` on `A`, where `F` is
continuous and the fibre `{y | F(b, y) = 0}` at a point `b ∈ closure A` is finite. If `A` is
locally connected at `b` (all `A ∩ B(b, δ)` preconnected, e.g. `A` convex), then `f` has a limit
at `b` within `A`.

The cluster values of `f` at `b` are zeros of `F(b, ·)`. Two distinct ones would force, by the
intermediate value theorem on the connected sets `A ∩ B(b, δ)`, every value in between to be a
cluster value too. That contradicts finiteness.

In a good direction (`Proper.lean`) this applies to the roots of `g(x + t v)`. So they extend
continuously to closures of convex regions, which is the input for lifting triangulations and
trivialisations along cylinders.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.Families.OMin

variable {X : Type*} [MetricSpace X]

theorem clusterPt_zero {A : Set X} {b : X} {f : X → ℝ} {F : X × ℝ → ℝ} (hF : Continuous F)
    (hzero : ∀ x ∈ A, F (x, f x) = 0) {y : ℝ} (hy : MapClusterPt y (𝓝[A] b) f) :
    F (b, y) = 0 := by
  by_contra hne
  have hopen : IsOpen {p : X × ℝ | F p ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds (show (b, y) ∈ _ from hne))
  have h1 : ∀ᶠ x in 𝓝[A] b, x ∈ U ∧ x ∈ A :=
    (eventually_nhdsWithin_of_eventually_nhds (show ∀ᶠ x in 𝓝 b, x ∈ U from hU)).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[A] b, x ∈ A)
  have h2 := (mapClusterPt_iff_frequently.1 hy) V hV
  obtain ⟨x, hxV, hxU, hxA⟩ := (h2.and_eventually h1).exists
  exact hUV (mk_mem_prod hxU hxV) (hzero x hxA)

/-- **Root functions extend continuously.** -/
theorem tendsto_root {A : Set X} {b : X} (hb : b ∈ closure A) {f : X → ℝ}
    (hf : ContinuousOn f A) {F : X × ℝ → ℝ} (hF : Continuous F)
    (hzero : ∀ x ∈ A, F (x, f x) = 0) (hZ : {y | F (b, y) = 0}.Finite)
    {B : ℝ} (hB : ∀ x ∈ A, |f x| ≤ B) (hconn : ∀ δ > 0, IsPreconnected (A ∩ ball b δ)) :
    ∃ L, Tendsto f (𝓝[A] b) (𝓝 L) := by
  haveI : (𝓝[A] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
  have hK : IsCompact (Icc (-B) B) := isCompact_Icc
  have hmem : ∀ᶠ x in 𝓝[A] b, f x ∈ Icc (-B) B :=
    eventually_nhdsWithin_of_forall fun x hx => abs_le.1 (hB x hx)
  obtain ⟨y₀, -, hy₀⟩ := hK.exists_mapClusterPt (f := 𝓝[A] b) (u := f) (tendsto_principal.2 hmem)
  refine ⟨y₀, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun y _ hy => ?_⟩
  -- uniqueness of cluster values
  by_contra hne
  -- two cluster values `y₁ < y₂`
  obtain ⟨y₁, y₂, hlt, h₁, h₂⟩ : ∃ y₁ y₂, y₁ < y₂ ∧ MapClusterPt y₁ (𝓝[A] b) f ∧
      MapClusterPt y₂ (𝓝[A] b) f := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, y₀, h, hy, hy₀⟩
    · exact ⟨y₀, y, h, hy₀, hy⟩
  -- a non-root value in between
  obtain ⟨c, ⟨hc1, hc2⟩, hcZ⟩ : ∃ c ∈ Ioo y₁ y₂, c ∉ {y | F (b, y) = 0} :=
    ((Ioo_infinite hlt).sdiff hZ).nonempty.imp fun c hc => ⟨hc.1, hc.2⟩
  apply hcZ
  refine clusterPt_zero hF hzero (mapClusterPt_iff_frequently.2 fun s _ => ?_)
  rw [Filter.Frequently]
  intro hev
  obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW b hWs.1
  -- points with values below and above `c` in `A ∩ B(b, δ)`
  have hloc : ∀ᶠ x in 𝓝[A] b, x ∈ A ∩ ball b δ :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[A] b, x ∈ A)
      (eventually_nhdsWithin_of_eventually_nhds
        (show ∀ᶠ x in 𝓝 b, x ∈ ball b δ from ball_mem_nhds b hδ))
  obtain ⟨x₁, hfx₁, hx₁⟩ := ((mapClusterPt_iff_frequently.1 h₁ (Iio c)
    (Iio_mem_nhds hc1)).and_eventually hloc).exists
  obtain ⟨x₂, hfx₂, hx₂⟩ := ((mapClusterPt_iff_frequently.1 h₂ (Ioi c)
    (Ioi_mem_nhds hc2)).and_eventually hloc).exists
  have himg : IsPreconnected (f '' (A ∩ ball b δ)) :=
    (hconn δ hδ).image f (hf.mono inter_subset_left)
  obtain ⟨x, hx, hfx⟩ := himg.Icc_subset (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂)
    ⟨le_of_lt (show f x₁ < c from hfx₁), le_of_lt (show c < f x₂ from hfx₂)⟩
  exact absurd (show f x ∈ s by rw [hfx]; exact mem_of_mem_nhds ‹s ∈ 𝓝 c›) (by
    have := hWs.2 ⟨hball hx.2, hx.1⟩
    simpa using this)

end SemialgMoments.Families.OMin
