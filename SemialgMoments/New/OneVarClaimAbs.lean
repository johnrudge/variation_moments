module

public import SemialgMoments.New.PolyOneVarLocal
public import SemialgMoments.New.BranchArith

/-!
# Claim 11.4 from permuted acquired terms and rigidity of rational averages

Abstract part of milestones B3–B7 (one-variable pairs with algebraic acquired terms).

* `trivialCosocle_of_finite_rigid` — representation level.  Let the monoid `G` act on `V`, let
  `P : G →* H` be a homomorphism to a finite group such that the action of `g` on
  `W = span {γY - Y}` depends only on `P g`, and suppose that for every finite average
  `Z = |s|⁻¹ Σ_{g ∈ s} gY` the differences of `Y` lie in the span of the differences of `Z`
  (*rigidity*).  Then every simple quotient of `V` is trivial.
  The proof is steps 2–3 of `notes/var_proof.md` §3: for a maximal invariant `M` not containing
  `W`, the average over representatives of the image of `P` lies in `M`.
* `claimAt_of_perm_rigid` — the same for germs and actual continuations: if along every loop
  `Y` continues to `Y + c Σ_i n_i A_i` (`n_i ∈ ℤ`) and the finitely many germs `A_i` are permuted,
  and if for every `q : ι → ℚ` the branch differences of `Y` lie in the span of the branch
  differences of `Y + c Σ_i q_i A_i`, then `ClaimAt` holds.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval

namespace SemialgMoments.OneVar

open Monodromy Submodule BranchSpace BranchArith BranchClaim

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Monoid G]

/-- **Finite quotient and rigidity give the trivial cosocle.** -/
theorem trivialCosocle_of_finite_rigid {H : Type*} [Group H] [Finite H]
    (ρ : G →* Module.End ℂ V) (Y : V) (P : G →* H)
    (hP : ∀ g g', P g = P g' → ∀ d ∈ branchDiff ρ Y, ρ g d = ρ g' d)
    (hrig : ∀ s : Finset G, s.Nonempty →
      branchDiff ρ Y ≤ branchDiff ρ (combo ρ Y s fun _ => (s.card : ℂ)⁻¹)) :
    TrivialCosocle ρ Y := by
  classical
  intro M hM hMt hmax
  rcases hmax (M ⊔ branchDiff ρ Y) (IsInvariant.sup ρ hM (branchDiff_invariant ρ Y))
    le_sup_left with h1 | h1
  · exact sup_eq_left.1 h1
  have hYm : Y ∈ M ⊔ branchDiff ρ Y := h1 ▸ mem_top
  obtain ⟨m, hm, w, hw, e⟩ := mem_sup.1 hYm
  have : Fintype H := Fintype.ofFinite H
  let R : Finset H := Finset.univ.filter fun y => ∃ g, P g = y
  have hR : ∀ y, y ∈ R ↔ ∃ g, P g = y := fun y => by simp [R]
  let f : H → G := fun y => if h : ∃ g, P g = y then h.choose else 1
  have hf : ∀ y ∈ R, P (f y) = y := fun y hy => by
    have h := (hR y).1 hy
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  have hfinj : Set.InjOn f R := fun a ha b hb hab => by
    rw [← hf a ha, ← hf b hb, hab]
  set s : Finset G := R.image f with hs
  have hsne : s.Nonempty :=
    ⟨f 1, Finset.mem_image.2 ⟨1, (hR 1).2 ⟨1, map_one P⟩, rfl⟩⟩
  have key : ∀ h : G, ∑ g ∈ s, ρ (h * g) w = ∑ g ∈ s, ρ g w := by
    intro h
    rw [hs, Finset.sum_image hfinj, Finset.sum_image hfinj]
    have hmem : ∀ y ∈ R, P h * y ∈ R := fun y hy =>
      (hR _).2 ⟨h * f y, by rw [map_mul, hf y hy]⟩
    have h2 : ∀ y ∈ R, ρ (h * f y) w = ρ (f (P h * y)) w := fun y hy =>
      hP _ _ (by rw [map_mul, hf y hy, hf _ (hmem y hy)]) w hw
    rw [Finset.sum_congr rfl h2]
    have himg : R.image (fun y => P h * y) = R :=
      Finset.eq_of_subset_of_card_le
        (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
          exact hmem y hy)
        (by rw [Finset.card_image_of_injective _ (mul_right_injective (P h))])
    conv_rhs => rw [← himg]
    rw [Finset.sum_image fun a _ b _ hab => mul_right_injective (P h) hab]
  set Z := combo ρ Y s fun _ => (s.card : ℂ)⁻¹ with hZdef
  have hZinv : Z ∈ invMod ρ M := by
    intro h
    have h3 : ρ h Z - Z = (s.card : ℂ)⁻¹ • ∑ g ∈ s, (ρ (h * g) m - ρ g m) := by
      have h4 : ∀ g ∈ s, ρ h (ρ g Y) - ρ g Y = (ρ (h * g) m - ρ g m) + (ρ (h * g) w - ρ g w) := by
        intro g _
        rw [← e]
        simp only [map_add, map_mul, Module.End.mul_apply]
        abel
      rw [hZdef, combo, ← Finset.smul_sum, map_smul, map_sum, ← smul_sub,
        ← Finset.sum_sub_distrib, Finset.sum_congr rfl h4, Finset.sum_add_distrib,
        Finset.sum_sub_distrib (f := fun g => ρ (h * g) w), key h, sub_self, add_zero]
    rw [h3]
    exact M.smul_mem _ (sum_mem fun g _ => sub_mem (hM _ m hm) (hM _ m hm))
  have hMle : M ≤ invMod ρ M := fun v hv h => sub_mem (hM h v hv) hv
  rcases hmax _ (invMod_invariant ρ M) hMle with h | h
  · have hZM : Z ∈ M := h ▸ hZinv
    have h2 : branchDiff ρ Z ≤ M := by
      rw [branchDiff, span_le]
      rintro _ ⟨g, rfl⟩
      exact sub_mem (hM g Z hZM) hZM
    exact (hrig s hsne).trans h2
  · have hY : Y ∈ invMod ρ M := h ▸ mem_top
    rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    exact hY g

end Abstract

section Germs

variable {S : Set ℂ} {t₀ : ℂ}

/-- **Claim 11.4 from permuted acquired terms and rigidity.**  See the file header. -/
theorem claimAt_of_perm_rigid (h0 : t₀ ∉ S) {Y : GermAt t₀} (hY : Y ≠ 0) {ι : Type} [Fintype ι]
    (A : ι → GermAt t₀) (c : ℂ)
    (hbr : ∀ γ : Loop S t₀, ∃ (π : Equiv.Perm ι) (n : ι → ℤ),
      Cont γ.1 Y (Y + c • ∑ i, (n i : ℂ) • A i) ∧ ∀ i, Cont γ.1 (A i) (A (π i)))
    (hrig : ∀ q : ι → ℚ,
      diffSpace S t₀ Y ≤ diffSpace S t₀ (Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i)) :
    ClaimAt S t₀ Y := by
  classical
  choose π n hYc hAc using hbr
  have hc : Continuable S t₀ Y := fun γ => ⟨_, hYc γ⟩
  have hdiff : diffSpace S t₀ Y ≤ span ℂ (Set.range A) := by
    rw [diffSpace, span_le]
    rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
    rw [hγ.unique (hYc γ), add_sub_cancel_left]
    exact smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
  have hle : branchSpace S t₀ Y ≤ span ℂ (insert Y (Set.range A)) := by
    rw [branchSpace, span_le]
    rintro b ⟨γ, hγ⟩
    rw [hγ.unique (hYc γ)]
    exact add_mem (subset_span (Set.mem_insert _ _)) (smul_mem _ _ (sum_mem fun i _ =>
      smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
  have : FiniteDimensional ℂ (span ℂ (insert Y (Set.range A))) :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert _)
  have hfin : Module.Finite ℂ (branchSpace S t₀ Y) := Submodule.finiteDimensional_of_le hle
  let P : FreeMonoid (Loop S t₀) →* Equiv.Perm ι := FreeMonoid.lift π
  -- the action on combinations of the acquired terms
  have L1 : ∀ (w : FreeMonoid (Loop S t₀)) (x : ι → ℂ) (v : branchSpace S t₀ Y),
      (v : GermAt t₀) = ∑ i, x i • A i →
      (loopRep hc w v : GermAt t₀) = ∑ i, x i • A (P w i) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => intro x v hv; simpa using hv
    | of_mul δ w ih =>
      intro x v hv
      rw [map_mul, loopRep_of, Module.End.mul_apply]
      have h1 := ih x v hv
      have h2 : Cont δ.1 (loopRep hc w v : GermAt t₀) (∑ i, x i • A (π δ (P w i))) := by
        rw [h1]
        exact Cont.finsetSum _ fun i _ => (hAc δ _).smul _
      rw [loopAct_eq hc δ _ h2]
      simp [P, Equiv.Perm.mul_apply]
  -- the orbit of `Y`
  have L2 : ∀ w : FreeMonoid (Loop S t₀), ∃ k : ι → ℤ,
      (loopRep hc w (baseVec h0 hc) : GermAt t₀) = Y + c • ∑ i, (k i : ℂ) • A i := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => exact ⟨0, by simp [baseVec]⟩
    | of_mul δ w ih =>
      obtain ⟨k, hk⟩ := ih
      rw [map_mul, loopRep_of, Module.End.mul_apply]
      have h2 : Cont δ.1 (loopRep hc w (baseVec h0 hc) : GermAt t₀)
          ((Y + c • ∑ i, (n δ i : ℂ) • A i) + c • ∑ i, (k i : ℂ) • A (π δ i)) := by
        rw [hk]
        exact (hYc δ).add ((Cont.finsetSum _ fun i _ => (hAc δ i).smul _).smul c)
      rw [loopAct_eq hc δ _ h2]
      refine ⟨fun i => n δ i + k ((π δ).symm i), ?_⟩
      have h3 : ∑ i, (k i : ℂ) • A (π δ i) = ∑ i, (k ((π δ).symm i) : ℂ) • A i := by
        rw [← Equiv.sum_comp (π δ) fun i => (k ((π δ).symm i) : ℂ) • A i]
        simp
      rw [h3, add_assoc, ← smul_add, ← Finset.sum_add_distrib]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  have hmapW := map_branchDiff_loopRep h0 hc
  refine claimAt_of_trivialCosocle h0 hc hY
    (trivialCosocle_of_finite_rigid (loopRep hc) (baseVec h0 hc) P ?_ ?_)
  · intro g g' hgg' d hd
    have hd' : (d : GermAt t₀) ∈ span ℂ (Set.range A) :=
      hdiff (hmapW ▸ Submodule.mem_map_of_mem hd)
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hd'
    apply Subtype.ext
    rw [L1 g x d hx.symm, L1 g' x d hx.symm, hgg']
  · intro s hs
    set Z := combo (loopRep hc) (baseVec h0 hc) s fun _ => (s.card : ℂ)⁻¹ with hZ
    choose k hk using L2
    have hcard : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
    let q : ι → ℚ := fun i => (∑ g ∈ s, (k g i : ℚ)) / s.card
    have hZg : (Z : GermAt t₀) = Y + c • ∑ i, ((q i : ℚ) : ℂ) • A i := by
      have h1 : (Z : GermAt t₀) = (s.card : ℂ)⁻¹ • ∑ g ∈ s, (Y + c • ∑ i, (k g i : ℂ) • A i) := by
        rw [hZ, combo, ← Finset.smul_sum]
        simp only [Submodule.coe_smul, Submodule.coe_sum]
        congr 1
        exact Finset.sum_congr rfl fun g _ => hk g
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_add, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hcard, one_smul, ← Finset.smul_sum, smul_comm,
        Finset.sum_comm, Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, smul_smul]
      congr 1
      simp only [q]
      push_cast
      field_simp
    have h2 : diffSpace S t₀ (Z : GermAt t₀) ≤
        (branchDiff (loopRep hc) Z).map (branchSpace S t₀ Y).subtype := by
      rw [diffSpace, span_le]
      rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
      refine ⟨loopRep hc (FreeMonoid.of γ) Z - Z, sub_mem_branchDiff _ _ _, ?_⟩
      rw [loopRep_of]
      simp [loopAct_eq hc γ Z hγ]
    have h3 := (hrig q).trans (hZg ▸ h2)
    rw [← hmapW] at h3
    exact (Submodule.map_le_map_iff_of_injective (branchSpace S t₀ Y).injective_subtype _ _).1 h3

end Germs

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.trivialCosocle_of_finite_rigid
#print axioms SemialgMoments.OneVar.claimAt_of_perm_rigid
