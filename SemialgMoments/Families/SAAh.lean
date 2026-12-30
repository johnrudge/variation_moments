module

public import SemialgMoments.Families.SARoots

/-!
# The recursive heights and the vertical interpolation are semialgebraic

Stage S5, in `ℝᵐ`: `sa_Yb`, `sa_thet`, `sa_rad`, `sa_fill`, **`sa_Ah`**, **`sa_vf`**.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {m : ℕ}

local notation "Em" => Fin m → ℝ

section
variable {u : Finset (Fin m → ℝ)} (hu : AffineIndependent ℝ ((↑) : u → (Fin m → ℝ)))
include hu

theorem sa_Yb (h : ℕ → Em → ℝ) (l : Em → ℕ) : SA U (Yb h u l) := by
  have hb : ∀ v, SA U fun p => bc u p v := sa_bc hu
  unfold Yb
  sadef

theorem sa_thet (h : ℕ → Em → ℝ) (φ : Em → Em → ℕ → ℕ) (t : Em) (l : Em → ℕ) :
    SA U (thet h φ u t l) := by
  have h1 := sa_Yb hu h l
  have h2 := sa_Yb hu h (br φ t (l t - 1))
  have h3 := sa_Yb hu h (br φ t (l t))
  unfold thet; sadef

theorem sa_rad (t : Em) : SA U (rad u t) := by
  have hb := sa_bc hu t
  unfold rad; sadef

end

theorem sa_fill {s : Em → ℝ} {r : Em → Em} {lo hi B θ : Em → ℝ} (hs : SA U s) (hr : SA U r)
    (hlo : SA U lo) (hhi : SA U hi) (hB : SA U B) (hθ : SA U θ) : SA U (fill s r lo hi B θ) := by
  unfold fill; sadef

theorem affInd_erase {u : Finset Em} (hu : AffineIndependent ℝ ((↑) : u → Em)) (t : Em) :
    AffineIndependent ℝ ((↑) : u.erase t → Em) :=
  hu.mono (s := ((u.erase t : Finset Em) : Set Em)) (t := (u : Set Em))
    (by exact_mod_cast Finset.erase_subset _ _)

/-- **The recursive heights are semialgebraic.** -/
theorem sa_Ah (rk : Em → ℕ) (φ : Em → Em → ℕ → ℕ) {Ξ : Em → ℕ → Em → ℝ} (h : ℕ → Em → ℝ) :
    ∀ (n : ℕ) (u : Finset Em), u.card = n → AffineIndependent ℝ ((↑) : u → Em) →
      (∀ v ∈ u, ∀ c, SA U (Ξ v c)) → ∀ l, SA U (Ah rk φ Ξ h u l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu hΞ l
    by_cases hne : u.Nonempty
    · by_cases h0 : l (top rk u) = 0
      · have : Ah rk φ Ξ h u l = Ξ (top rk u) 0 := funext fun p => Ah_zero hne h0 p
        rw [this]; exact hΞ _ (top_mem hne) _
      · rw [Ah_succ hne h0]
        have hlt : (u.erase (top rk u)).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem (top_mem hne)
        exact sa_fill (sa_bc hu _) (sa_rad hu _) (hΞ _ (top_mem hne) _) (hΞ _ (top_mem hne) _)
          (ih _ hlt _ rfl (affInd_erase hu _) (fun v hv => hΞ v (Finset.mem_of_mem_erase hv)) l)
          (sa_thet hu h φ _ l)
    · have : Ah rk φ Ξ h u l = fun _ => 0 := funext fun p => by rw [Ah, dite_eq_right hne]
      rw [this]; sadef

/-- **The vertical interpolation is semialgebraic.** -/
theorem sa_vf (rk : Em → ℕ) (φ : Em → Em → ℕ → ℕ) {Ξ : Em → ℕ → Em → ℝ} (h : ℕ → Em → ℝ)
    {u : Finset Em} (hu : AffineIndependent ℝ ((↑) : u → Em)) (hΞ : ∀ v ∈ u, ∀ c, SA U (Ξ v c))
    (l : Em → ℕ) (w : Em) : SA U fun z : Em × ℝ => vf rk φ Ξ h u l w z.1 z.2 := by
  have h1 := sa_Ah rk φ h _ u rfl hu hΞ l
  have h2 := sa_Ah rk φ h _ u rfl hu hΞ (bump l w)
  have h3 : SA U (Yb h u l) := sa_Yb hu h l
  have h4 : SA U (Yb h u (bump l w)) := sa_Yb hu h (bump l w)
  have e : (fun z : Em × ℝ => vf rk φ Ξ h u l w z.1 z.2) = fun z =>
      Ah rk φ Ξ h u l z.1 + (z.2 - Yb h u l z.1) / (Yb h u (bump l w) z.1 - Yb h u l z.1) *
        (Ah rk φ Ξ h u (bump l w) z.1 - Ah rk φ Ξ h u l z.1) := rfl
  rw [e]
  sadef

end SemialgMoments.Families.OMin
