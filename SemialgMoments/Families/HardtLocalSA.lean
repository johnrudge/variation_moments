module

public import SemialgMoments.Families.LTPSA
public import SemialgMoments.Families.HardtLocal

/-!
# Semialgebraic local triviality

Stage S9. `TrivOnSA`: a trivialisation over `(a, b)` that is semialgebraic jointly in `(t, y)`.
**`hardt_two_sided_sa`**, **`hardt_loc_triv_sa`**: as `hardt_two_sided` and `hardt_loc_triv`, with
semialgebraic trivialisations.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {n : ℕ} {ι : Type*}

/-- The domain of a trivialisation over `(a, b)`. -/
def dTr (S : Set (Fin (n + 1) → ℝ)) (a b : ℝ) : Set (ℝ × (Fin (n + 1) → ℝ)) :=
  {z | a < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ a < z.2 0 ∧ z.2 0 < b}

/-- A semialgebraic trivialisation over `(a, b)`. -/
def TrivOnSA (S : Set (Fin (n + 1) → ℝ)) (T : ι → Set (Fin (n + 1) → ℝ)) (a b : ℝ)
    (H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) : Prop :=
  TrivOn S T a b H ∧ SAOn (dTr S a b) fun z => H z.1 z.2

variable {S : Set (Fin (n + 1) → ℝ)} {T : ι → Set (Fin (n + 1) → ℝ)}

theorem sa_dTr (hS : SA U fun x => x ∈ S) (a b : ℝ) : SA U fun z => z ∈ dTr S a b := by
  unfold dTr; sadef

theorem TrivOnSA.mono {a b a' b' : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hS : SA U fun x => x ∈ S) (h : TrivOnSA S T a b H) (ha : a ≤ a') (hb : b' ≤ b) :
    TrivOnSA S T a' b' H :=
  ⟨h.1.mono ha hb, h.2.mono (sa_dTr hS a' b') fun z hz => ⟨ha.trans_lt hz.1,
    hz.2.1.trans_le hb, hz.2.2.1, ha.trans_lt hz.2.2.2.1, hz.2.2.2.2.trans_le hb⟩⟩

theorem TrivOnSA.shift {a b c : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hS : SA U fun x => x ∈ S) (h : TrivOnSA (Sh c ⁻¹' S) (fun i => Sh c ⁻¹' T i) a b H) :
    TrivOnSA S T (c + a) (c + b) fun t y => Sh c (H (t - c) (Sh (-c) y)) := by
  refine ⟨h.1.shift, ?_⟩
  have hSh := sa_Sh (n := n) (-c)
  have hSh' := sa_Sh (n := n) c
  have hm : SAOn (dTr S (c + a) (c + b))
      fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1 - c, Sh (-c) z.2) :=
    SA.saOn (by sadef) (sa_dTr hS _ _)
  have hmaps : MapsTo (fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1 - c, Sh (-c) z.2))
      (dTr S (c + a) (c + b)) (dTr (Sh c ⁻¹' S) a b) := fun z hz => by
    have h0 : Sh (-c) z.2 0 = z.2 0 - c := by simp only [Sh_zero_apply]; ring
    refine ⟨by simp only; linarith [hz.1], by simp only; linarith [hz.2.1], ?_, ?_, ?_⟩
    · show Sh c (Sh (-c) z.2) ∈ S; rw [Sh_neg]; exact hz.2.2.1
    · simp only; rw [h0]; linarith [hz.2.2.2.1]
    · simp only; rw [h0]; linarith [hz.2.2.2.2]
  exact (hm.comp h.2 hmaps).comp (SA.saOn hSh' (by sadef)) (mapsTo_univ _ _)

theorem TrivOnSA.refl {a b : ℝ} {H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hS : SA U fun x => x ∈ S) (h : TrivOnSA (Rf ⁻¹' S) (fun i => Rf ⁻¹' T i) a b H) :
    TrivOnSA S T (-b) (-a) fun t y => Rf (H (-t) (Rf y)) := by
  refine ⟨h.1.refl, ?_⟩
  have hRf := sa_Rf (n := n)
  have hm : SAOn (dTr S (-b) (-a)) fun z : ℝ × (Fin (n + 1) → ℝ) => (-z.1, Rf z.2) :=
    SA.saOn (by sadef) (sa_dTr hS _ _)
  have hmaps : MapsTo (fun z : ℝ × (Fin (n + 1) → ℝ) => (-z.1, Rf z.2))
      (dTr S (-b) (-a)) (dTr (Rf ⁻¹' S) a b) := fun z hz => by
    have h0 : Rf z.2 0 = -z.2 0 := by simp [Rf]
    refine ⟨by simp only; linarith [hz.2.1], by simp only; linarith [hz.1], ?_, ?_, ?_⟩
    · show Rf (Rf z.2) ∈ S; rw [Rf_Rf]; exact hz.2.2.1
    · simp only; rw [h0]; linarith [hz.2.2.2.2]
    · simp only; rw [h0]; linarith [hz.2.2.2.1]
  exact (hm.comp h.2 hmaps).comp (SA.saOn hRf (by sadef)) (mapsTo_univ _ _)

theorem trivOnSA_of_hardt {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) : ∃ b > 0, ∃ H, TrivOnSA S T 0 b H := by
  obtain ⟨b, hb, H, hsa, hc, hH⟩ := hardt_sa hS hSsa hT
  exact ⟨b, hb, H, ⟨hc, fun y hy h1 h2 => (hH y hy h1 h2).1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.2.1,
    fun y hy h1 h2 t ht1 ht2 => ((hH y hy h1 h2).2 t ht1 ht2).2.2.2⟩, hsa⟩

/-- **Two-sided semialgebraic Hardt triviality** at every level `t₀`. -/
theorem hardt_two_sided_sa {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) (t₀ : ℝ) :
    ∃ b > 0, (∃ H, TrivOnSA S T t₀ (t₀ + b) H) ∧ ∃ H, TrivOnSA S T (t₀ - b) t₀ H := by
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
  obtain ⟨b₁, hb₁, H₁, h₁⟩ := trivOnSA_of_hardt hc1 hs1 ht1
  obtain ⟨b₂, hb₂, H₂, h₂⟩ := trivOnSA_of_hardt hc2 hs2 ht2
  have k1 := h₁.shift hSsa
  rw [add_zero] at k1
  have k2 := (TrivOnSA.refl (T := fun i => Sh t₀ ⁻¹' T i) hs1 h₂).shift hSsa
  rw [neg_zero, add_zero] at k2
  exact ⟨min b₁ b₂, lt_min hb₁ hb₂,
    ⟨_, k1.mono hSsa le_rfl (by linarith [min_le_left b₁ b₂])⟩,
    ⟨_, k2.mono hSsa (by linarith [min_le_right b₁ b₂]) le_rfl⟩⟩

/-- **Semialgebraic Hardt: local triviality off a finite set of levels.** -/
theorem hardt_loc_triv_sa {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) :
    ∃ E : Finset ℝ, ∀ t ∉ E, ∃ a b, a < t ∧ t < b ∧ ∃ H, TrivOnSA S T a b H := by
  classical
  choose b hb hR hL using hardt_two_sided_sa hS hSsa hT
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
    refine ⟨t - δ, t + δ, by linarith, by linarith, _, trivOn_of_empty fun y hy hy' => ?_,
      SA.saOn (by sadef) (sa_dTr hSsa _ _)⟩
    have : y 0 ∈ Metric.ball t δ := by rw [Real.ball_eq_Ioo]; exact hy'
    exact hball this ⟨y, hy, rfl⟩

end SemialgMoments.Families.OMin
