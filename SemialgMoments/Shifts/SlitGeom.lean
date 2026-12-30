module

public import SemialgMoments.Shifts.StarGlobal

/-!
# Slits from a base point

For a finite set `T ⊂ ℂ` and a base point `t₁` in general position (`Generic`: not on a line
through two points of `T`), the slit `ray t₁ s` is the closed half line from `s ∈ T` pointing away
from `t₁`. The slits are pairwise disjoint (`ray_disjoint`), each meets `T` only in its own point
(`ray_inter`), and their complement `Dom T t₁` is open, dense and star-shaped with respect to `t₁`
(`isOpen_dom`, `dense_dom`, `starConvex_dom`). If `t₁` is close to `p₀ ∈ T`, the other slits stay
away from `p₀` (`ray_far`).
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology

namespace SemialgMoments.Shifts

/-- The slit from `s`, pointing away from `t₁`. -/
def ray (t₁ s : ℂ) : Set ℂ := {z | ((z - s) / (s - t₁)).im = 0 ∧ 0 ≤ ((z - s) / (s - t₁)).re}

theorem mem_ray_iff {t₁ s z : ℂ} (hs : s ≠ t₁) :
    z ∈ ray t₁ s ↔ ∃ l : ℝ, 0 ≤ l ∧ z = s + l * (s - t₁) := by
  have hst : s - t₁ ≠ 0 := sub_ne_zero.2 hs
  constructor
  · rintro ⟨him, hre⟩
    refine ⟨((z - s) / (s - t₁)).re, hre, ?_⟩
    have : ((((z - s) / (s - t₁)).re : ℝ) : ℂ) = (z - s) / (s - t₁) := by
      apply Complex.ext <;> simp [him]
    rw [this]; field_simp; ring
  · rintro ⟨l, hl, rfl⟩
    have : (s + l * (s - t₁) - s) / (s - t₁) = (l : ℂ) := by field_simp; ring
    show ((s + l * (s - t₁) - s) / (s - t₁)).im = 0 ∧ 0 ≤ ((s + l * (s - t₁) - s) / (s - t₁)).re
    rw [this]
    exact ⟨by simp, by simpa using hl⟩

theorem self_mem_ray (t₁ s : ℂ) : s ∈ ray t₁ s := by simp [ray]

theorem isClosed_ray (t₁ s : ℂ) : IsClosed (ray t₁ s) :=
  (isClosed_eq (Complex.continuous_im.comp ((continuous_id.sub continuous_const).div_const _))
    continuous_const).inter (isClosed_le continuous_const
      (Complex.continuous_re.comp ((continuous_id.sub continuous_const).div_const _)))

/-- General position of the base point. -/
def Generic (T : Set ℂ) (t₁ : ℂ) : Prop :=
  t₁ ∉ T ∧ ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → ∀ μ : ℝ, t₁ ≠ s + μ * (s' - s)

variable {T : Set ℂ} {t₁ : ℂ}

theorem Generic.ne {hg : Generic T t₁} {s : ℂ} (hs : s ∈ T) : s ≠ t₁ :=
  fun h => hg.1 (h ▸ hs)

theorem ray_disjoint (hg : Generic T t₁) {s s' : ℂ} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s') :
    Disjoint (ray t₁ s) (ray t₁ s') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨l, hl, rfl⟩ := (mem_ray_iff (Generic.ne (hg := hg) hs)).1 hz
  obtain ⟨l', hl', he⟩ := (mem_ray_iff (Generic.ne (hg := hg) hs')).1 hz'
  have key : (1 + l : ℂ) * (s - t₁) = (1 + l') * (s' - t₁) := by linear_combination he
  by_cases hll : l = l'
  · subst hll
    have h1 : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (show (1 + l : ℝ) ≠ 0 by linarith)
    exact hne (by have := mul_left_cancel₀ h1 key; linear_combination this)
  · apply hg.2 s hs s' hs' hne (-(1 + l') / (l - l'))
    have hd : (l : ℂ) - l' ≠ 0 := by exact_mod_cast sub_ne_zero.2 hll
    have hμ : ((l : ℂ) - l') * ((-(1 + l') / (l - l') : ℝ) : ℂ) = -(1 + l') := by
      push_cast; field_simp
    apply mul_left_cancel₀ hd
    linear_combination -key - (s' - s) * hμ

theorem ray_inter (hg : Generic T t₁) {s s' : ℂ} (hs : s ∈ T) (hs' : s' ∈ T)
    (h : s' ∈ ray t₁ s) : s' = s := by
  by_contra hne
  obtain ⟨l, hl, he⟩ := (mem_ray_iff (Generic.ne (hg := hg) hs)).1 h
  have hl0 : l ≠ 0 := by rintro rfl; apply hne; simpa using he
  apply hg.2 s hs s' hs' (Ne.symm hne) (-1 / l)
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl0
  have hμ : (l : ℂ) * ((-1 / l : ℝ) : ℂ) = -1 := by push_cast; field_simp
  apply mul_left_cancel₀ hl'
  linear_combination he - (s' - s) * hμ

theorem not_mem_ray (hg : Generic T t₁) {s : ℂ} (hs : s ∈ T) : t₁ ∉ ray t₁ s := by
  intro h
  obtain ⟨l, hl, he⟩ := (mem_ray_iff (Generic.ne (hg := hg) hs)).1 h
  have h1 : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (show (1 + l : ℝ) ≠ 0 by linarith)
  exact Generic.ne (hg := hg) hs (by
    have : (1 + l : ℂ) * (s - t₁) = 0 := by linear_combination -he
    have := (mul_eq_zero.1 this).resolve_left h1
    linear_combination this)

/-- The complement of the slits. -/
def Dom (T : Set ℂ) (t₁ : ℂ) : Set ℂ := (⋃ s ∈ T, ray t₁ s)ᶜ

theorem isOpen_dom (hT : T.Finite) : IsOpen (Dom T t₁) :=
  (hT.isClosed_biUnion fun s _ => isClosed_ray t₁ s).isOpen_compl

theorem mem_dom_self (hg : Generic T t₁) : t₁ ∈ Dom T t₁ := by
  rw [Dom, mem_compl_iff, mem_iUnion₂]
  rintro ⟨s, hs, h⟩
  exact not_mem_ray hg hs h

theorem not_mem_of_mem_dom {z : ℂ} (hz : z ∈ Dom T t₁) : z ∉ T := fun h =>
  hz (mem_iUnion₂.2 ⟨z, h, self_mem_ray t₁ z⟩)

theorem starConvex_dom (hg : Generic T t₁) : StarConvex ℝ t₁ (Dom T t₁) := by
  intro z hz a b ha hb hab
  rw [Dom, mem_compl_iff, mem_iUnion₂] at hz ⊢
  rintro ⟨s, hs, hmem⟩
  obtain ⟨l, hl, he⟩ := (mem_ray_iff (Generic.ne (hg := hg) hs)).1 hmem
  have ha' : a = 1 - b := by linarith
  subst ha'
  simp only [Complex.real_smul] at he
  have key : (b : ℂ) * (z - t₁) = (1 + l) * (s - t₁) := by push_cast at he; linear_combination he
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h1 : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (show (1 + l : ℝ) ≠ 0 by linarith)
    simp only [ofReal_zero, zero_mul] at key
    exact Generic.ne (hg := hg) hs (by
      have := (mul_eq_zero.1 key.symm).resolve_left h1
      linear_combination this)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  apply hz ⟨s, hs, ?_⟩
  rw [mem_ray_iff (Generic.ne (hg := hg) hs)]
  refine ⟨(1 + l) / b - 1, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hbpos]; nlinarith
  · have : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
    push_cast
    field_simp
    linear_combination key

theorem isPreconnected_dom (hg : Generic T t₁) : IsPreconnected (Dom T t₁) :=
  ((starConvex_dom hg).isPathConnected (mem_dom_self hg)).isConnected.isPreconnected

/-- A line has empty interior. -/
theorem interior_line (s u : ℂ) (hu : u ≠ 0) : interior {z : ℂ | ((z - s) / u).im = 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  set z' : ℂ := z + (ε / 2 / ‖u‖ : ℝ) * (I * u)
  have hz' : z' ∈ ball z ε := by
    rw [mem_ball, dist_eq, show z' - z = (ε / 2 / ‖u‖ : ℝ) * (I * u) by simp [z']]
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
    linarith
  have h1 := interior_subset (hball hz')
  have h0 := interior_subset hz
  simp only [Set.mem_ofPred_eq] at h0 h1
  have : (z' - s) / u = (z - s) / u + (ε / 2 / ‖u‖ : ℝ) * I := by
    simp only [z']; field_simp; ring
  rw [this] at h1
  simp only [add_im, h0, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero] at h1
  have : (0 : ℝ) < ε / 2 / ‖u‖ := by positivity
  linarith

theorem dense_dom (hg : Generic T t₁) (hT : T.Finite) : Dense (Dom T t₁) := by
  rw [Dom, ← interior_eq_empty_iff_dense_compl]
  -- each slit lies in a line
  have hline : ∀ s ∈ T, ray t₁ s ⊆ {z : ℂ | ((z - s) / (s - t₁)).im = 0} := fun s _ z hz => hz.1
  suffices H : ∀ U : Finset ℂ, (↑U ⊆ T) → interior (⋃ s ∈ U, ray t₁ s) = ∅ by
    have := H hT.toFinset (by simp)
    simpa using this
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    intro hU
    have haT : a ∈ T := hU (by simp)
    have hray : interior (ray t₁ a) = ∅ := subset_empty_iff.1 ((interior_mono (hline a haT)).trans
        (interior_line a _ (sub_ne_zero.2 (Generic.ne (hg := hg) haT))).subset)
    rw [Finset.set_biUnion_insert, union_comm, interior_union_isClosed_of_interior_empty
      (isClosed_biUnion_finset fun x _ => isClosed_ray t₁ x) hray]
    exact ih (fun x hx => hU (by simp [hx]))

/-- If the base point is close to `p₀`, the other slits stay away from `p₀`. -/
theorem ray_far {p₀ s : ℂ} {m : ℝ} (hs : m ≤ ‖s - p₀‖) (ht : ‖t₁ - p₀‖ < m / 4) (hst : s ≠ t₁)
    {z : ℂ} (hz : z ∈ ray t₁ s) : m / 2 ≤ ‖z - p₀‖ := by
  obtain ⟨l, hl, rfl⟩ := (mem_ray_iff hst).1 hz
  have e : s + l * (s - t₁) - p₀ = (1 + l : ℝ) * (s - t₁) + (t₁ - p₀) := by push_cast; ring
  rw [e]
  have h1 : ‖((1 + l : ℝ) : ℂ) * (s - t₁)‖ = (1 + l) * ‖s - t₁‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2 : ‖s - p₀‖ ≤ ‖s - t₁‖ + ‖t₁ - p₀‖ := by
    calc ‖s - p₀‖ = ‖(s - t₁) + (t₁ - p₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h3 := norm_sub_norm_le (((1 + l : ℝ) : ℂ) * (s - t₁)) (-(t₁ - p₀))
  rw [sub_neg_eq_add, norm_neg, h1] at h3
  have h4 : ‖s - t₁‖ ≤ (1 + l) * ‖s - t₁‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  linarith [norm_nonneg (t₁ - p₀)]

end SemialgMoments.Shifts

end
