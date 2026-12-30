module

public import SemialgMoments.Families.PL

/-!
# Hardt triviality over `(0, ε)` for families of subsets of `ℝ`

**`hardt_line`**: for a semialgebraic family `S_t = {y | P t y} ⊆ ℝ` there is `ε > 0` such that,
for every `t₀ ∈ (0, ε)`, there are homeomorphisms `Φ_t : ℝ → ℝ`, `t ∈ (0, ε)`, with:
* `Φ_t` and its inverse `Ψ_t` jointly continuous in `(t, y)`;
* `Φ_{t₀} = id`;
* `Φ_t (S_{t₀}) = S_t`.

By `cell2`, over `(0, ε)` the frontier points `fr P j t` of the fibres are continuous, strictly
increasing in `j`, and the membership pattern is constant. `Φ_t` is the piecewise linear map
taking the frontier points at `t₀` to those at `t`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem sincr_of_succ {m : ℕ} {p : ℕ → ℝ} (h : ∀ j, j + 1 < m → p j < p (j + 1)) : SIncr m p := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
    · exact (ih h' (by omega)).trans (h j hj)
    · exact h i hj

/-- Strict location of a point among increasing points. -/
theorem locate_strict {m : ℕ} (hm : m ≠ 0) {p : ℕ → ℝ} (hp : SIncr m p) (y : ℝ) :
    y < p 0 ∨ p (m - 1) < y ∨ (∃ j < m, y = p j) ∨
      ∃ j, j + 1 < m ∧ p j < y ∧ y < p (j + 1) := by
  rcases locate_pl hm hp y with h | h | ⟨j, hj, h1, h2⟩
  · rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, h⟩))
  · rcases h.lt_or_eq with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨m - 1, by omega, h.symm⟩))
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨j, hj, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨j + 1, hj, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, h1.symm⟩))

/-- Joint continuity of `pl` in continuously varying data. -/
theorem continuousOn_pl {m : ℕ} {T : Set ℝ} {p q : ℕ → ℝ → ℝ}
    (hpc : ∀ j < m, ContinuousOn (p j) T) (hqc : ∀ j < m, ContinuousOn (q j) T)
    (hp : ∀ t ∈ T, SIncr m fun j => p j t) :
    ContinuousOn (fun z : ℝ × ℝ => pl m (fun j => p j z.1) (fun j => q j z.1) z.2) (T ×ˢ univ) := by
  by_cases hm : m = 0
  · simp only [pl, hm, ite_true]; exact continuousOn_snd
  simp only [pl, ite_eq_right hm]
  have hP : ∀ j < m, ContinuousOn (fun z : ℝ × ℝ => p j z.1) (T ×ˢ univ) := fun j hj =>
    (hpc j hj).comp continuousOn_fst fun z hz => hz.1
  have hQ : ∀ j < m, ContinuousOn (fun z : ℝ × ℝ => q j z.1) (T ×ˢ univ) := fun j hj =>
    (hqc j hj).comp continuousOn_fst fun z hz => hz.1
  refine (((hQ 0 (by omega)).add (ContinuousOn.inf (continuousOn_snd.sub (hP 0 (by omega)))
    continuousOn_const)).add (continuousOn_finsetSum _ fun i hi => ?_)).add
    (ContinuousOn.sup (continuousOn_snd.sub (hP (m - 1) (by omega))) continuousOn_const)
  rw [Finset.mem_range] at hi
  refine ((hQ (i + 1) (by omega)).sub (hQ i (by omega))).div ((hP (i + 1) (by omega)).sub
    (hP i (by omega))) (fun z hz => sub_ne_zero.2 (hp z.1 hz.1 i (i + 1) (by omega) (by omega)).ne')
    |>.mul ?_
  simp only [clampd]
  exact (ContinuousOn.inf (ContinuousOn.sup continuousOn_snd (hP i (by omega)))
    (hP (i + 1) (by omega))).sub (hP i (by omega))

/-- **Hardt triviality over `(0, ε)` for families of subsets of the line.** -/
theorem hardt_line {P : ℝ → ℝ → Prop} (hP : SA U fun p : ℝ × ℝ => P p.1 p.2) :
    ∃ ε > 0, ∀ t₀ ∈ Ioo 0 ε, ∃ Φ Ψ : ℝ → ℝ → ℝ,
      ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Ioo 0 ε ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × ℝ => Ψ z.1 z.2) (Ioo 0 ε ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 ε, ∀ y, Ψ t (Φ t y) = y ∧ Φ t (Ψ t y) = y) ∧
      (∀ y, Φ t₀ y = y) ∧
      ∀ t ∈ Ioo 0 ε, ∀ y, (P t₀ y ↔ P t (Φ t y)) := by
  obtain ⟨E, hEf, hE⟩ := cell2 hP
  obtain ⟨ε, hε, hεE⟩ := exists_Ioo_disjoint_of_finite hEf 0
  simp only [zero_add] at hεE
  refine ⟨ε, hε, fun t₀ ht₀ => ?_⟩
  obtain ⟨k, hcont, hlt, hgr, hbd, hbot, htop, hk0⟩ := hE 0 ε hεE
  have hinc : ∀ t ∈ Ioo 0 ε, SIncr k fun j => fr P j t := fun t ht =>
    sincr_of_succ fun j hj => hlt t ht j hj
  set p : ℕ → ℝ := fun j => fr P j t₀
  set Φ : ℝ → ℝ → ℝ := fun t y => pl k p (fun j => fr P j t) y
  set Ψ : ℝ → ℝ → ℝ := fun t y => pl k (fun j => fr P j t) p y
  refine ⟨Φ, Ψ, ?_, ?_, fun t ht y => ⟨pl_pl (hinc t₀ ht₀) (hinc t ht) y,
    pl_pl (hinc t ht) (hinc t₀ ht₀) y⟩, fun y => ?_, fun t ht y => ?_⟩
  · exact continuousOn_pl (p := fun j _ => fr P j t₀) (q := fun j => fr P j)
      (fun j _ => continuousOn_const) hcont fun _ _ => hinc t₀ ht₀
  · exact continuousOn_pl (p := fun j => fr P j) (q := fun j _ => fr P j t₀)
      hcont (fun j _ => continuousOn_const) hinc
  · -- `Φ_{t₀}` is the identity
    by_cases hk : k = 0
    · simp [Φ, pl, hk]
    rcases locate_pl hk (hinc t₀ ht₀) y with h | h | ⟨j, hj, h1, h2⟩
    · simp only [Φ]; rw [pl_le hk (hinc t₀ ht₀) h]; ring
    · simp only [Φ]; rw [pl_ge hk (hinc t₀ ht₀) h]; ring
    · simp only [Φ]; rw [pl_affine (hinc t₀ ht₀) hj h1 h2]
      have hd : fr P (j + 1) t₀ - fr P j t₀ ≠ 0 :=
        sub_ne_zero.2 (hinc t₀ ht₀ j (j + 1) (by omega) hj).ne'
      show fr P j t₀ + (fr P (j + 1) t₀ - fr P j t₀) / (fr P (j + 1) t₀ - fr P j t₀) * (y - fr P j t₀) = y
      rw [div_self hd]; ring
  · -- membership is transported
    by_cases hk : k = 0
    · have : Φ t y = y := by simp [Φ, pl, hk]
      rw [this]; exact hk0 hk t₀ ht₀ t ht y y
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hmono := pl_strictMono (hinc t₀ ht₀) (hinc t ht)
    have hat : ∀ j < k, Φ t (p j) = fr P j t := fun j hj => pl_at (hinc t₀ ht₀) hj
    rcases locate_strict hk (hinc t₀ ht₀) y with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, h1, h2⟩
    · have h' : Φ t y < fr P 0 t := by rw [← hat 0 hk']; exact hmono h
      exact hbot hk' t₀ ht₀ t ht y (Φ t y) h h'
    · have h' : fr P (k - 1) t < Φ t y := by rw [← hat (k - 1) (by omega)]; exact hmono h
      exact htop hk' t₀ ht₀ t ht y (Φ t y) h h'
    · rw [hat j hj]; exact hgr j hj t₀ ht₀ t ht
    · have h1' : fr P j t < Φ t y := by rw [← hat j (by omega)]; exact hmono h1
      have h2' : Φ t y < fr P (j + 1) t := by rw [← hat (j + 1) hj]; exact hmono h2
      exact hbd j hj t₀ ht₀ t ht y (Φ t y) h1 h2 h1' h2'

end SemialgMoments.Families.OMin
