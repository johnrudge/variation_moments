module

public import SemialgMoments.New.OneVarClaim

/-!
# The Wronskian input as a statement about the curves alone

`WronskHyp` of `New/OneVarClaim.lean` asks for an operator over `ℚ̄[t]` cutting out the span `U`
of the branch differences of `Z = Y + 2πi Σ q_i A_i`.  Here it is derived from a statement that
does not mention the series:

`WronskGen S p hreg` — every subspace `U` of germs at `t₀` that is stable under continuation
along loops avoiding `S` and spanned by rational combinations of the acquired terms `A_i` is the
kernel, on `span {A_i}`, of an operator with coefficients in `ℚ̄[t]`.

* `isInv_diffSpace_of_perm`, `diffSpace_eq_span_rat` — the span of the branch differences of
  `Z` is loop-invariant and spanned by rational combinations of the `A_i`;
* `wronskHyp_of_gen` — `WronskGen` implies `WronskHyp` for every `q`;
* `claimFor_of_arcDecompQ_gen` — the conditional theorem with `WronskGen` in place of
  `WronskHyp`.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim Submodule

section Abstract

variable {S : Set ℂ} {t₀ : ℂ} {ι : Type} [Fintype ι]

/-- The branches of `Z = Y + c Σ q_i A_i`. -/
theorem cont_avg {Y : GermAt t₀} (A : ι → GermAt t₀) (c : ℂ)
    (hbr : ∀ γ : Loop S t₀, ∃ (π : Equiv.Perm ι) (n : ι → ℤ),
      Cont γ.1 Y (Y + c • ∑ i, (n i : ℂ) • A i) ∧ ∀ i, Cont γ.1 (A i) (A (π i)))
    (q : ι → ℚ) (γ : Loop S t₀) :
    ∃ x : ι → ℚ, Cont γ.1 (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i)
      ((Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i) + c • ∑ i, ((x i : ℚ) : ℂ) • A i) := by
  obtain ⟨π, n, hYc, hAc⟩ := hbr γ
  refine ⟨fun i => (n i : ℚ) + q (π.symm i) - q i, ?_⟩
  have h1 : Cont γ.1 (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i)
      ((Y + c • ∑ i, (n i : ℂ) • A i) + c • ∑ i, ((q i : ℚ) : ℂ) • A (π i)) :=
    hYc.add ((Cont.finsetSum _ fun i _ => (hAc i).smul _).smul c)
  have h3 : ∑ i, ((q i : ℚ) : ℂ) • A (π i) = ∑ i, ((q (π.symm i) : ℚ) : ℂ) • A i := by
    rw [← Equiv.sum_comp π fun i => ((q (π.symm i) : ℚ) : ℂ) • A i]
    simp
  have e : (Y + c • ∑ i, (n i : ℂ) • A i) + c • ∑ i, ((q i : ℚ) : ℂ) • A (π i) =
      (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i) +
        c • ∑ i, (((n i : ℚ) + q (π.symm i) - q i : ℚ) : ℂ) • A i := by
    rw [h3]
    have : ∑ i, (((n i : ℚ) + q (π.symm i) - q i : ℚ) : ℂ) • A i =
        ∑ i, (n i : ℂ) • A i + ∑ i, ((q (π.symm i) : ℚ) : ℂ) • A i -
          ∑ i, ((q i : ℚ) : ℂ) • A i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [sub_smul, add_smul]
    rw [this, smul_sub, smul_add]
    abel
  rw [← e]
  exact h1

/-- The span of the branch differences of `Z` is spanned by rational combinations of the
`A_i`. -/
theorem diffSpace_eq_span_rat {Y : GermAt t₀} (A : ι → GermAt t₀) {c : ℂ} (hc : c ≠ 0)
    (hbr : ∀ γ : Loop S t₀, ∃ (π : Equiv.Perm ι) (n : ι → ℤ),
      Cont γ.1 Y (Y + c • ∑ i, (n i : ℂ) • A i) ∧ ∀ i, Cont γ.1 (A i) (A (π i)))
    (q : ι → ℚ) :
    ∃ T : Set (ι → ℚ), diffSpace S t₀ (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i) =
      span ℂ ((fun x : ι → ℚ => ∑ i, ((x i : ℚ) : ℂ) • A i) '' T) := by
  set Z := Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i with hZ
  refine ⟨{x | ∃ h ∈ branches S t₀ Z, c • ∑ i, ((x i : ℚ) : ℂ) • A i = h - Z}, ?_⟩
  apply le_antisymm
  · rw [diffSpace, span_le]
    rintro _ ⟨h, ⟨γ, hγ⟩, rfl⟩
    obtain ⟨x, hx⟩ := cont_avg A c hbr q γ
    have hh : h - Z = c • ∑ i, ((x i : ℚ) : ℂ) • A i := by
      rw [hγ.unique hx, add_sub_cancel_left]
    rw [hh]
    exact smul_mem _ _ (subset_span ⟨x, ⟨h, ⟨γ, hγ⟩, hh.symm⟩, rfl⟩)
  · rw [span_le]
    rintro _ ⟨x, ⟨h, hh, hx⟩, rfl⟩
    have h1 : c • ∑ i, ((x i : ℚ) : ℂ) • A i ∈ diffSpace S t₀ Z := subset_span ⟨h, hh, hx⟩
    have h2 := (diffSpace S t₀ Z).smul_mem c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

/-- The span of the branch differences of `Z` is stable under continuation along loops. -/
theorem isInv_diffSpace_of_perm {Y : GermAt t₀} (A : ι → GermAt t₀) (c : ℂ)
    (hbr : ∀ γ : Loop S t₀, ∃ (π : Equiv.Perm ι) (n : ι → ℤ),
      Cont γ.1 Y (Y + c • ∑ i, (n i : ℂ) • A i) ∧ ∀ i, Cont γ.1 (A i) (A (π i)))
    (q : ι → ℚ) : IsInv S t₀ (diffSpace S t₀ (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i)) := by
  set Z := Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i with hZ
  have hle : diffSpace S t₀ Z ≤ span ℂ (Set.range A) := by
    rw [diffSpace, span_le]
    rintro _ ⟨h, ⟨γ, hγ⟩, rfl⟩
    obtain ⟨x, hx⟩ := cont_avg A c hbr q γ
    rw [hγ.unique hx, add_sub_cancel_left]
    exact smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
  intro δ g k hg
  have hex : ∀ g ∈ span ℂ (Set.range A), ∃ k, Cont δ.1 g k := by
    intro g hg
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg
    obtain ⟨π, n, -, hAc⟩ := hbr δ
    exact ⟨_, Cont.finsetSum _ fun i _ => (hAc i).smul _⟩
  have hg' := hg
  rw [diffSpace] at hg'
  revert k
  induction hg' using Submodule.span_induction with
  | mem d hd =>
    intro k hk
    obtain ⟨h, ⟨γ, hγ⟩, rfl⟩ := hd
    obtain ⟨x, hx⟩ := cont_avg A c hbr q (γ.trans δ)
    obtain ⟨h₁, H1, H2⟩ := Cont.split hx
    rw [H1.unique hγ] at H2
    obtain ⟨y, hy⟩ := cont_avg A c hbr q δ
    have h3 := (H2.sub hy).unique hk
    rw [← h3]
    have e : (Z + c • ∑ i, ((x i : ℚ) : ℂ) • A i) - (Z + c • ∑ i, ((y i : ℚ) : ℂ) • A i) =
        ((Z + c • ∑ i, ((x i : ℚ) : ℂ) • A i) - Z) - ((Z + c • ∑ i, ((y i : ℚ) : ℂ) • A i) - Z) := by
      abel
    rw [e]
    exact sub_mem (subset_span ⟨_, ⟨γ.trans δ, hx⟩, rfl⟩) (subset_span ⟨_, ⟨δ, hy⟩, rfl⟩)
  | zero =>
    intro k hk
    rw [hk.unique (Cont.zero _)]
    exact zero_mem _
  | add u v hu hv ihu ihv =>
    intro k hk
    have hu' : u ∈ diffSpace S t₀ Z := hu
    have hv' : v ∈ diffSpace S t₀ Z := hv
    obtain ⟨ku, hku⟩ := hex u (hle hu')
    obtain ⟨kv, hkv⟩ := hex v (hle hv')
    rw [hk.unique (hku.add hkv)]
    exact add_mem (ihu hu' ku hku) (ihv hv' kv hkv)
  | smul a u hu ihu =>
    intro k hk
    have hu' : u ∈ diffSpace S t₀ Z := hu
    obtain ⟨ku, hku⟩ := hex u (hle hu')
    rw [hk.unique (hku.smul a)]
    exact smul_mem _ _ (ihu hu' ku hku)

end Abstract

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- **Input 1, as a statement about the curves alone.**  Every loop-invariant space spanned by
rational combinations of the acquired terms is the kernel, on the span of the acquired terms, of
an operator with coefficients in `ℚ̄[t]`. -/
def WronskGen (S : Set ℂ) (p : Fin K → ℂ[X][X]) {t₀ : ℂ} (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) :
    Prop :=
  ∀ U : Submodule ℂ (GermAt t₀), IsInv S t₀ U →
    (∃ T : Set (Sheet p → ℚ),
      U = span ℂ ((fun x : Sheet p → ℚ => ∑ i, ((x i : ℚ) : ℂ) • acqGerm p hreg i) '' T)) →
    ∃ D : DiffOp, D.IsAlg ∧
      ∀ v ∈ span ℂ (Set.range (acqGerm p hreg)), (D.appGerm v = 0 ↔ v ∈ U)

/-- `WronskGen` implies `WronskHyp` for every rational average. -/
theorem ArcDecomp.wronskHyp_of_gen (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℝ}
    (ht₀ : ‖(t₀ : ℂ)‖ < r) (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k))
    (H : WronskGen (ArcDecomp.singSet φ a b p S₀) p hreg) (q : Sheet p → ℚ) :
    WronskHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q := by
  have hbr := fun γ => D.exists_perm ht₀ hreg γ
  have h1 := isInv_diffSpace_of_perm (acqGerm p hreg) twoPiI hbr q
  have h2 := diffSpace_eq_span_rat (acqGerm p hreg) twoPiI_ne_zero hbr q
  obtain ⟨Dop, hD, hker⟩ := H _ h1 h2
  refine ⟨Dop, hD, fun v hv => ?_⟩
  rw [germ_avgFun]
  exact hker v hv

/-- **The branch space claim for an arc decomposition over `ℚ̄`, from `WronskGen`, `RegHyp`,
`QbarHyp`.** -/
theorem claimFor_of_arcDecompQ_gen (D : ArcDecompQ M r φ ρ a b p R S₀)
    (hM : ∀ m, M m ∈ KZ.Qbar) (hne : ∃ m, M m ≠ 0)
    (H : ∀ t₀ : ℝ, 0 < t₀ → t₀ < r →
      (∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀) →
      ∀ hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k),
        WronskGen (ArcDecomp.singSet φ a b p S₀) p hreg ∧
        ∀ q : Sheet p → ℚ, RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q ∧ QbarHyp p hreg q) :
    ClaimFor M :=
  claimFor_of_arcDecompQ_hyps D hM hne fun t₀ h1 h2 h3 hreg q =>
    ⟨D.decomp.wronskHyp_of_gen (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]; exact h2) hreg
      (H t₀ h1 h2 h3 hreg).1 q, (H t₀ h1 h2 h3 hreg).2 q⟩

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.claimFor_of_arcDecompQ_gen
