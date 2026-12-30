module

public import SemialgMoments.Families.LevelStep

/-!
# Local triviality off a finite set of levels

Hardt H16. For a compact semialgebraic `S ⊆ ℝⁿ⁺¹`, the family of level sets `S ∩ {x₀ = t}` is
trivial on both sides of every `t₀` (`hardt_two_sided`). It is locally trivial off a finite
set of levels (**`hardt_loc_triv`**), compatibly with finitely many semialgebraic `T i`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {n : ℕ} {ι : Type*}

/-- A trivialisation of the level sets of `S` over `(a, b)`, preserving the `T i`. -/
structure TrivOn (S : Set (Fin (n + 1) → ℝ)) (T : ι → Set (Fin (n + 1) → ℝ)) (a b : ℝ)
    (H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) : Prop where
  cont : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) => H z.1 z.2)
    {z | a < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ a < z.2 0 ∧ z.2 0 < b}
  self : ∀ y ∈ S, a < y 0 → y 0 < b → H (y 0) y = y
  mem : ∀ y ∈ S, a < y 0 → y 0 < b → ∀ t, a < t → t < b → H t y ∈ S
  lev : ∀ y ∈ S, a < y 0 → y 0 < b → ∀ t, a < t → t < b → H t y 0 = t
  inv : ∀ y ∈ S, a < y 0 → y 0 < b → ∀ t, a < t → t < b → H (y 0) (H t y) = y
  pres : ∀ y ∈ S, a < y 0 → y 0 < b → ∀ t, a < t → t < b → ∀ i, (H t y ∈ T i ↔ y ∈ T i)

variable {S : Set (Fin (n + 1) → ℝ)} {T : ι → Set (Fin (n + 1) → ℝ)}

theorem TrivOn.mono {a b a' b' : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (h : TrivOn S T a b H) (ha : a ≤ a') (hb : b' ≤ b) : TrivOn S T a' b' H where
  cont := h.cont.mono fun z hz => ⟨ha.trans_lt hz.1, hz.2.1.trans_le hb, hz.2.2.1,
    ha.trans_lt hz.2.2.2.1, hz.2.2.2.2.trans_le hb⟩
  self y hy h1 h2 := h.self y hy (ha.trans_lt h1) (h2.trans_le hb)
  mem y hy h1 h2 t ht1 ht2 := h.mem y hy (ha.trans_lt h1) (h2.trans_le hb) t (ha.trans_lt ht1)
    (ht2.trans_le hb)
  lev y hy h1 h2 t ht1 ht2 := h.lev y hy (ha.trans_lt h1) (h2.trans_le hb) t (ha.trans_lt ht1)
    (ht2.trans_le hb)
  inv y hy h1 h2 t ht1 ht2 := h.inv y hy (ha.trans_lt h1) (h2.trans_le hb) t (ha.trans_lt ht1)
    (ht2.trans_le hb)
  pres y hy h1 h2 t ht1 ht2 := h.pres y hy (ha.trans_lt h1) (h2.trans_le hb) t (ha.trans_lt ht1)
    (ht2.trans_le hb)

/-- Over an interval containing no level of `S` the identity is a trivialisation. -/
theorem trivOn_of_empty {a b : ℝ} (h : ∀ y ∈ S, ¬ (a < y 0 ∧ y 0 < b)) :
    TrivOn S T a b fun _ y => y where
  cont := continuous_snd.continuousOn
  self y hy h1 h2 := absurd ⟨h1, h2⟩ (h y hy)
  mem y hy h1 h2 := absurd ⟨h1, h2⟩ (h y hy)
  lev y hy h1 h2 := absurd ⟨h1, h2⟩ (h y hy)
  inv y hy h1 h2 := absurd ⟨h1, h2⟩ (h y hy)
  pres y hy h1 h2 := absurd ⟨h1, h2⟩ (h y hy)

/-! ## Shift and reflection of the level -/

/-- Shift of the level by `c`. -/
def Sh (c : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cons (c + x 0) (Fin.tail x)

/-- Reflection of the level. -/
def Rf (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cons (-x 0) (Fin.tail x)

@[simp] theorem Sh_zero_apply (c : ℝ) (x : Fin (n + 1) → ℝ) : Sh c x 0 = c + x 0 := rfl
@[simp] theorem Rf_zero_apply (x : Fin (n + 1) → ℝ) : Rf x 0 = -x 0 := rfl

theorem Sh_Sh (c d : ℝ) (x : Fin (n + 1) → ℝ) : Sh c (Sh d x) = Sh (c + d) x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Sh, add_assoc]
  | succ i => simp [Sh, Fin.tail]

theorem Sh_zero (x : Fin (n + 1) → ℝ) : Sh 0 x = x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Sh]
  | succ i => simp [Sh, Fin.tail]

theorem Sh_neg (c : ℝ) (x : Fin (n + 1) → ℝ) : Sh c (Sh (-c) x) = x := by
  rw [Sh_Sh, add_neg_cancel, Sh_zero]

theorem Sh_neg' (c : ℝ) (x : Fin (n + 1) → ℝ) : Sh (-c) (Sh c x) = x := by
  rw [Sh_Sh, neg_add_cancel, Sh_zero]

theorem Rf_Rf (x : Fin (n + 1) → ℝ) : Rf (Rf x) = x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Rf]
  | succ i => simp [Rf, Fin.tail]

theorem continuous_Sh (c : ℝ) : Continuous (Sh (n := n) c) := by
  unfold Sh Fin.tail
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ i => simp only [Fin.cons_succ]; fun_prop

theorem continuous_Rf : Continuous (Rf (n := n)) := by
  unfold Rf Fin.tail
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ i => simp only [Fin.cons_succ]; fun_prop

theorem sa_Sh (c : ℝ) : SA U (Sh (n := n) c) := by unfold Sh Fin.tail; sadef
theorem sa_Rf : SA U (Rf (n := n)) := by unfold Rf Fin.tail; sadef

/-- Transport of a trivialisation along a shift of the level. -/
theorem TrivOn.shift {a b c : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (h : TrivOn (Sh c ⁻¹' S) (fun i => Sh c ⁻¹' T i) a b H) :
    TrivOn S T (c + a) (c + b) fun t y => Sh c (H (t - c) (Sh (-c) y)) := by
  have hy0 : ∀ y : Fin (n + 1) → ℝ, Sh (-c) y 0 = y 0 - c := fun y => by
    simp only [Sh_zero_apply]; ring
  have hS : ∀ y ∈ S, Sh (-c) y ∈ Sh c ⁻¹' S := fun y hy => by
    show Sh c (Sh (-c) y) ∈ S; rw [Sh_neg]; exact hy
  refine ⟨?_, fun y hy h1 h2 => ?_, fun y hy h1 h2 t ht1 ht2 => ?_,
    fun y hy h1 h2 t ht1 ht2 => ?_, fun y hy h1 h2 t ht1 ht2 => ?_,
    fun y hy h1 h2 t ht1 ht2 i => ?_⟩
  · refine (continuous_Sh c).comp_continuousOn (h.cont.comp
      ((continuous_fst.sub continuous_const).prodMk
        ((continuous_Sh (-c)).comp continuous_snd)).continuousOn ?_)
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    refine ⟨show a < z.1 - c by linarith, show z.1 - c < b by linarith, hS _ h3,
      show a < Sh (-c) z.2 0 by rw [hy0]; linarith, show Sh (-c) z.2 0 < b by rw [hy0]; linarith⟩
  · have := h.self _ (hS y hy) (by rw [hy0]; linarith) (by rw [hy0]; linarith)
    rw [hy0] at this
    show Sh c (H (y 0 - c) (Sh (-c) y)) = y
    rw [this, Sh_neg]
  · have := h.mem _ (hS y hy) (by rw [hy0]; linarith) (by rw [hy0]; linarith) (t - c)
      (by linarith) (by linarith)
    exact this
  · have := h.lev _ (hS y hy) (by rw [hy0]; linarith) (by rw [hy0]; linarith) (t - c)
      (by linarith) (by linarith)
    show Sh c (H (t - c) (Sh (-c) y)) 0 = t
    rw [Sh_zero_apply, this]; ring
  · have := h.inv _ (hS y hy) (by rw [hy0]; linarith) (by rw [hy0]; linarith) (t - c)
      (by linarith) (by linarith)
    rw [hy0] at this
    show Sh c (H (y 0 - c) (Sh (-c) (Sh c (H (t - c) (Sh (-c) y))))) = y
    rw [Sh_neg', this, Sh_neg]
  · have := h.pres _ (hS y hy) (by rw [hy0]; linarith) (by rw [hy0]; linarith) (t - c)
      (by linarith) (by linarith) i
    simp only [mem_preimage, Sh_neg] at this
    exact this

/-- Transport of a trivialisation along the reflection of the level. -/
theorem TrivOn.refl {a b : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (h : TrivOn (Rf ⁻¹' S) (fun i => Rf ⁻¹' T i) a b H) :
    TrivOn S T (-b) (-a) fun t y => Rf (H (-t) (Rf y)) := by
  have hS : ∀ y ∈ S, Rf y ∈ Rf ⁻¹' S := fun y hy => by
    show Rf (Rf y) ∈ S; rw [Rf_Rf]; exact hy
  refine ⟨?_, fun y hy h1 h2 => ?_, fun y hy h1 h2 t ht1 ht2 => ?_,
    fun y hy h1 h2 t ht1 ht2 => ?_, fun y hy h1 h2 t ht1 ht2 => ?_,
    fun y hy h1 h2 t ht1 ht2 i => ?_⟩
  · refine continuous_Rf.comp_continuousOn (h.cont.comp
      (continuous_fst.neg.prodMk (continuous_Rf.comp continuous_snd)).continuousOn ?_)
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    refine ⟨show a < -z.1 by linarith, show -z.1 < b by linarith, hS _ h3,
      show a < Rf z.2 0 by rw [Rf_zero_apply]; linarith,
      show Rf z.2 0 < b by rw [Rf_zero_apply]; linarith⟩
  · have := h.self _ (hS y hy) (by rw [Rf_zero_apply]; linarith) (by rw [Rf_zero_apply]; linarith)
    rw [Rf_zero_apply] at this
    show Rf (H (-y 0) (Rf y)) = y
    rw [this, Rf_Rf]
  · exact h.mem _ (hS y hy) (by rw [Rf_zero_apply]; linarith) (by rw [Rf_zero_apply]; linarith)
      (-t) (by linarith) (by linarith)
  · have := h.lev _ (hS y hy) (by rw [Rf_zero_apply]; linarith) (by rw [Rf_zero_apply]; linarith)
      (-t) (by linarith) (by linarith)
    show Rf (H (-t) (Rf y)) 0 = t
    rw [Rf_zero_apply, this, neg_neg]
  · have := h.inv _ (hS y hy) (by rw [Rf_zero_apply]; linarith) (by rw [Rf_zero_apply]; linarith)
      (-t) (by linarith) (by linarith)
    rw [Rf_zero_apply] at this
    show Rf (H (-y 0) (Rf (Rf (H (-t) (Rf y))))) = y
    rw [Rf_Rf, this, Rf_Rf]
  · have := h.pres _ (hS y hy) (by rw [Rf_zero_apply]; linarith) (by rw [Rf_zero_apply]; linarith)
      (-t) (by linarith) (by linarith) i
    simp only [mem_preimage, Rf_Rf] at this
    exact this

theorem preimage_Sh_eq (c : ℝ) (S : Set (Fin (n + 1) → ℝ)) : Sh c ⁻¹' S = Sh (-c) '' S := by
  ext x
  exact ⟨fun h => ⟨Sh c x, h, Sh_neg' c x⟩, fun ⟨y, hy, he⟩ => by
    show Sh c x ∈ S; rw [← he, Sh_neg]; exact hy⟩

theorem preimage_Rf_eq (S : Set (Fin (n + 1) → ℝ)) : Rf ⁻¹' S = Rf '' S := by
  ext x
  exact ⟨fun h => ⟨Rf x, h, Rf_Rf x⟩, fun ⟨y, hy, he⟩ => by
    show Rf x ∈ S; rw [← he, Rf_Rf]; exact hy⟩

theorem trivOn_of_hardt {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) : ∃ b > 0, ∃ H, TrivOn S T 0 b H := by
  obtain ⟨b, hb, H, hc, hH⟩ := hardt hS hSsa hT
  exact ⟨b, hb, H, hc, fun y hy h1 h2 => (hH y hy h1 h2).1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.2.1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.2.2⟩

/-- **Two-sided Hardt triviality** at every level `t₀`. -/
theorem hardt_two_sided {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) (t₀ : ℝ) :
    ∃ b > 0, (∃ H, TrivOn S T t₀ (t₀ + b) H) ∧ ∃ H, TrivOn S T (t₀ - b) t₀ H := by
  have hSh := sa_Sh (n := n) t₀
  have hRf := sa_Rf (n := n)
  have hc1 : IsCompact (Sh t₀ ⁻¹' S) := by
    rw [preimage_Sh_eq]; exact hS.image (continuous_Sh _)
  have hc2 : IsCompact (Rf ⁻¹' (Sh t₀ ⁻¹' S)) := by
    rw [preimage_Rf_eq]; exact hc1.image continuous_Rf
  have hs1 : SA U fun x => x ∈ Sh t₀ ⁻¹' S := by
    show SA U fun x => Sh t₀ x ∈ S; sadef
  have hs2 : SA U fun x => x ∈ Rf ⁻¹' (Sh t₀ ⁻¹' S) := by
    show SA U fun x => Sh t₀ (Rf x) ∈ S; sadef
  have ht1 : ∀ i, SA U fun x => x ∈ Sh t₀ ⁻¹' T i := fun i => by
    have := hT i; show SA U fun x => Sh t₀ x ∈ T i; sadef
  have ht2 : ∀ i, SA U fun x => x ∈ Rf ⁻¹' (Sh t₀ ⁻¹' T i) := fun i => by
    have := hT i; show SA U fun x => Sh t₀ (Rf x) ∈ T i; sadef
  obtain ⟨b₁, hb₁, H₁, h₁⟩ := trivOn_of_hardt hc1 hs1 ht1
  obtain ⟨b₂, hb₂, H₂, h₂⟩ := trivOn_of_hardt hc2 hs2 ht2
  have k1 := h₁.shift
  rw [add_zero] at k1
  have k2 := (TrivOn.refl (T := fun i => Sh t₀ ⁻¹' T i) h₂).shift
  rw [neg_zero, add_zero] at k2
  exact ⟨min b₁ b₂, lt_min hb₁ hb₂, ⟨_, k1.mono le_rfl (by linarith [min_le_left b₁ b₂])⟩,
    ⟨_, k2.mono (by linarith [min_le_right b₁ b₂]) le_rfl⟩⟩

/-- **Hardt: local triviality off a finite set of levels.** -/
theorem hardt_loc_triv {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) :
    ∃ E : Finset ℝ, ∀ t ∉ E, ∃ a b, a < t ∧ t < b ∧ ∃ H, TrivOn S T a b H := by
  classical
  choose b hb hR hL using hardt_two_sided hS hSsa hT
  set P := (fun y : Fin (n + 1) → ℝ => y 0) '' S
  have hP : IsCompact P := hS.image (continuous_apply 0)
  obtain ⟨F, hF⟩ := hP.elim_finite_subcover (fun t : ℝ => Ioo (t - b t) (t + b t))
    (fun t => isOpen_Ioo) (fun x _ => mem_iUnion.2 ⟨x, by
      have := hb x; constructor <;> linarith⟩)
  refine ⟨F, fun t ht => ?_⟩
  by_cases htP : t ∈ ⋃ c ∈ F, Ioo (c - b c) (c + b c)
  · obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 htP
    have hne : t ≠ c := fun h => ht (h ▸ hc)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨H, hH⟩ := hL c; exact ⟨c - b c, c, htc.1, hlt, H, hH⟩
    · obtain ⟨H, hH⟩ := hR c; exact ⟨c, c + b c, hgt, htc.2, H, hH⟩
  · have htP' : t ∉ P := fun h => htP (hF h)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl t htP'
    refine ⟨t - δ, t + δ, by linarith, by linarith, _, trivOn_of_empty fun y hy hy' => ?_⟩
    have : y 0 ∈ Metric.ball t δ := by rw [Real.ball_eq_Ioo]; exact hy'
    exact hball this ⟨y, hy, rfl⟩

end SemialgMoments.Families.OMin
