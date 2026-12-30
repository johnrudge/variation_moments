module

public import SemialgMoments.Families.Box

/-!
# Cells over an interval are trivial

`IsCellR I k e C`: `C ⊆ ℝ × ℝᵏ` is a cylindrical cell over the open interval `I` of the first
coordinate, with fibre dimension `e`.

**`IsCellR.triv`**: such a cell is semialgebraically homeomorphic to `I × (0,1)ᵉ`, by a
homeomorphism preserving the first coordinate. This is the cell-wise case of Hardt triviality over
an interval.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- The open interval with optional endpoints. -/
def fibR (lo hi : Option ℝ) : Set ℝ := {t | (∀ a ∈ lo, a < t) ∧ (∀ b ∈ hi, t < b)}

/-- Cylindrical cells over the interval `I` of the first coordinate. -/
inductive IsCellR (I : Set ℝ) : (k : ℕ) → ℕ → Set (Fin (k + 1) → ℝ) → Prop
  | base (lo hi : Option ℝ) : I = fibR lo hi → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      IsCellR I 0 0 {z | z 0 ∈ I}
  | graph {k e : ℕ} {C : Set (Fin (k + 1) → ℝ)} (h : (Fin (k + 1) → ℝ) → ℝ) :
      IsCellR I k e C → SA U h → ContinuousOn h C → IsCellR I (k + 1) e (graphSet C h)
  | band {k e : ℕ} {C : Set (Fin (k + 1) → ℝ)} (lo hi : Option ((Fin (k + 1) → ℝ) → ℝ)) :
      IsCellR I k e C → Bd C lo → Bd C hi → (∀ l ∈ lo, ∀ h ∈ hi, ∀ x ∈ C, l x < h x) →
      IsCellR I (k + 1) (e + 1) (bandSet C lo hi)

/-- The model `I × (0,1)ᵉ`. -/
def prodT (I : Set ℝ) (e : ℕ) : Set (Fin (e + 1) → ℝ) :=
  {w | w 0 ∈ I ∧ ∀ i : Fin e, w i.succ ∈ Ioo (0 : ℝ) 1}

theorem mem_prodT_succ {I : Set ℝ} {e : ℕ} (w : Fin (e + 2) → ℝ) :
    w ∈ prodT I (e + 1) ↔ Fin.init w ∈ prodT I e ∧ w (Fin.last (e + 1)) ∈ Ioo (0 : ℝ) 1 := by
  simp only [prodT, mem_ofPred_eq, Fin.init]
  constructor
  · rintro ⟨h0, hi⟩
    refine ⟨⟨by simpa using h0, fun i => ?_⟩, ?_⟩
    · have := hi i.castSucc; rwa [Fin.succ_castSucc] at this
    · have := hi (Fin.last e); rwa [Fin.succ_last] at this
  · rintro ⟨⟨h0, hi⟩, hl⟩
    refine ⟨by simpa using h0, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last]; exact hl
    | cast i => have := hi i; rwa [Fin.succ_castSucc]

/-- **A cell over an interval is trivial over it.** -/
theorem IsCellR.triv {I : Set ℝ} {k e : ℕ} {C : Set (Fin (k + 1) → ℝ)} (hC : IsCellR I k e C) :
    ∃ (φ : (Fin (k + 1) → ℝ) → (Fin (e + 1) → ℝ)) (ψ : (Fin (e + 1) → ℝ) → (Fin (k + 1) → ℝ)),
      SA U φ ∧ SA U ψ ∧ ContinuousOn φ C ∧ ContinuousOn ψ (prodT I e) ∧
      MapsTo φ C (prodT I e) ∧ MapsTo ψ (prodT I e) C ∧
      (∀ x ∈ C, ψ (φ x) = x) ∧ (∀ w ∈ prodT I e, φ (ψ w) = w) ∧
      (∀ z, φ z 0 = z 0) ∧ (∀ w, ψ w 0 = w 0) := by
  induction hC with
  | base lo hi _ _ =>
    refine ⟨id, id, SA.self, SA.self, continuousOn_id, continuousOn_id, fun z hz => ⟨hz, ?_⟩,
      fun w hw => hw.1, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro i; exact Fin.elim0 i
  | @graph k e C h hC hs hc ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hφm, hψm, hψφ, hφψ, hφ0, hψ0⟩ := ih
    refine ⟨φ ∘ Fin.init, fun w => Fin.snoc (ψ w) (h (ψ w)), hφ.comp (by sadef),
      sa_snoc hψ (hs.comp hψ), hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1,
      hψc.finSnoc (X := fun _ => ℝ) (hc.comp hψc hψm), fun z hz => hφm hz.1,
      fun w hw => ⟨by simpa using hψm hw, by simp⟩, fun z hz => ?_,
      fun w hw => by simp [hφψ w hw], fun z => ?_, fun w => ?_⟩
    · simp only [Function.comp_apply, hψφ _ hz.1]
      rw [← hz.2]; exact Fin.snoc_init_self z
    · simp only [Function.comp_apply, hφ0, Fin.init]; rfl
    · have := Fin.snoc_castSucc (α := fun _ => ℝ) (p := ψ w) (x := h (ψ w)) (i := 0)
      rw [Fin.castSucc_zero] at this
      show Fin.snoc (α := fun _ => ℝ) (ψ w) (h (ψ w)) 0 = w 0
      rw [this, hψ0]
  | @band k e C lo hi hC hlo hhi hlt ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hφm, hψm, hψφ, hφψ, hφ0, hψ0⟩ := ih
    have hlt' : ∀ x ∈ C, ∀ l ∈ lo, ∀ h ∈ hi, l x < h x := fun x hx l hl h hh => hlt l hl h hh x hx
    set φ' : (Fin (k + 2) → ℝ) → (Fin (e + 2) → ℝ) :=
      fun z => Fin.snoc (φ (Fin.init z)) (str lo hi (Fin.init z) (z (Fin.last (k + 1))))
    set ψ' : (Fin (e + 2) → ℝ) → (Fin (k + 2) → ℝ) :=
      fun w => Fin.snoc (ψ (Fin.init w)) (unstr lo hi (ψ (Fin.init w)) (w (Fin.last (e + 1))))
    have hloc : ∀ l ∈ lo, ContinuousOn l C := fun l hl => (hlo l hl).2
    have hhic : ∀ h ∈ hi, ContinuousOn h C := fun h hh => (hhi h hh).2
    refine ⟨φ', ψ', sa_snoc (hφ.comp (by sadef)) ((sa_str (fun l hl => (hlo l hl).1)
      (fun h hh => (hhi h hh).1)).comp (SA.prod_mk (by sadef) (by sadef))),
      sa_snoc (hψ.comp (by sadef)) ((sa_unstr (fun l hl => (hlo l hl).1)
      (fun h hh => (hhi h hh).1)).comp (SA.prod_mk (hψ.comp (by sadef)) (by sadef))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1).finSnoc
        (X := fun _ => ℝ) ?_
      have hpair : ContinuousOn (fun z : Fin (k + 2) → ℝ => (Fin.init z, z (Fin.last (k + 1))))
          (bandSet C lo hi) := (continuous_id.finInit.prodMk (continuous_apply _)).continuousOn
      exact (continuousOn_str hloc hhic hlt).comp hpair fun z hz => ⟨hz.1, hz.2⟩
    · refine (hψc.comp continuous_id.finInit.continuousOn fun w hw =>
        ((mem_prodT_succ w).1 hw).1).finSnoc (X := fun _ => ℝ) ?_
      exact (continuousOn_unstr hloc hhic).comp
        ((hψc.comp continuous_id.finInit.continuousOn fun w hw =>
          ((mem_prodT_succ w).1 hw).1).prodMk (continuous_apply _).continuousOn)
        fun w hw => ⟨hψm ((mem_prodT_succ w).1 hw).1, ((mem_prodT_succ w).1 hw).2⟩
    · intro z hz
      rw [mem_prodT_succ]
      simp only [φ', Fin.init_snoc, Fin.snoc_last]
      exact ⟨hφm hz.1, ((str_props (hlt' _ hz.1)).1 _ hz.2).1⟩
    · intro w hw
      obtain ⟨h1, h2⟩ := (mem_prodT_succ w).1 hw
      refine ⟨by simpa [ψ'] using hψm h1, ?_⟩
      simp only [ψ', Fin.init_snoc, Fin.snoc_last]
      exact ((str_props (hlt' _ (hψm h1))).2 _ h2).1
    · intro z hz
      simp only [φ', ψ', Fin.init_snoc, Fin.snoc_last, hψφ _ hz.1,
        ((str_props (hlt' _ hz.1)).1 _ hz.2).2]
      exact Fin.snoc_init_self z
    · intro w hw
      obtain ⟨h1, h2⟩ := (mem_prodT_succ w).1 hw
      simp only [φ', ψ', Fin.init_snoc, Fin.snoc_last, hφψ _ h1,
        ((str_props (hlt' _ (hψm h1))).2 _ h2).2]
      exact Fin.snoc_init_self w
    · intro z
      have := Fin.snoc_castSucc (α := fun _ => ℝ) (p := φ (Fin.init z))
        (x := str lo hi (Fin.init z) (z (Fin.last (k + 1)))) (i := 0)
      rw [Fin.castSucc_zero] at this
      simp only [φ']; rw [this, hφ0]; rfl
    · intro w
      have := Fin.snoc_castSucc (α := fun _ => ℝ) (p := ψ (Fin.init w))
        (x := unstr lo hi (ψ (Fin.init w)) (w (Fin.last (e + 1)))) (i := 0)
      rw [Fin.castSucc_zero] at this
      simp only [ψ']; rw [this, hψ0]; rfl

end SemialgMoments.Families.OMin
