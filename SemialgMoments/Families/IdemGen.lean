module

public import SemialgMoments.Families.Idem

/-!
# Lemma idempotent for every presented sequence

`idempotent` assumed that the augmentation of `ℚΓ` is defined on the rational span `N` of the
orbit. As in the manuscript (`Λ = ℤ ⊕ …`, `ε` the first projection), the representation on
`ℚ × N`, trivial on the first factor, makes this automatic: `idempotent_gen` needs only
`dim_ℚ N < ∞` (Lemma lattice).
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace SemialgMoments.DiffWr

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable (hk : ∀ (g : Γ) (c : k), g • algebraMap k F c = algebraMap k F c)
include hk

/-- **Lemma idempotent** without the augmentation hypothesis: the representation on `ℚ × N`
(the extra coordinate carries the augmentation, as `Λ = ℤ ⊕ …` in the manuscript). -/
theorem idempotent_gen (y₀ : F)
    (hN : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun g : Γ => g • y₀))) :
    ∃ a : MonoidAlgebra ℚ Γ, aug Γ a = 1 ∧ ∀ γ : Γ,
      γ • act F Γ a y₀ - act F Γ a y₀ ∈
        rad (Γ := Γ) (Submodule.span k (Set.range fun g : Γ => g • y₀)) := by
  set N := Submodule.span ℚ (Set.range fun g : Γ => g • y₀) with hNdef
  have hNinv := inv_span_q (Γ := Γ) y₀
  have hy₀N : y₀ ∈ N := Submodule.subset_span ⟨1, one_smul _ _⟩
  -- the action on `N`
  let gHomN : Γ →* Module.End ℚ N :=
    { toFun := fun g => (gLin g).restrict (fun y hy => hNinv g y hy)
      map_one' := LinearMap.ext fun y => Subtype.ext (one_smul Γ (y : F))
      map_mul' := fun g h => LinearMap.ext fun y => Subtype.ext (mul_smul g h (y : F)) }
  let actN : MonoidAlgebra ℚ Γ →ₐ[ℚ] Module.End ℚ N := MonoidAlgebra.lift ℚ (Module.End ℚ N) Γ gHomN
  have actN_apply : ∀ x (n : N), (actN x n : F) = act F Γ x n := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      intro n
      rw [MonoidAlgebra.of_apply, act_of]
      simp only [actN, MonoidAlgebra.lift_single, one_smul]
      rfl
    | add x y hx hy => intro n; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hx, hy]
    | smul r x hx => intro n; simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, hx]
  -- the representation on `ℚ × N`
  let gHom2 : Γ →* Module.End ℚ (ℚ × N) :=
    { toFun := fun g => LinearMap.prodMap LinearMap.id (gHomN g)
      map_one' := LinearMap.ext fun p => Prod.ext rfl (by simp)
      map_mul' := fun g h => LinearMap.ext fun p => Prod.ext rfl (by simp [map_mul]) }
  let act2 : MonoidAlgebra ℚ Γ →ₐ[ℚ] Module.End ℚ (ℚ × N) :=
    MonoidAlgebra.lift ℚ (Module.End ℚ (ℚ × N)) Γ gHom2
  have act2_apply : ∀ x (p : ℚ × N), act2 x p = (aug Γ x • p.1, actN x p.2) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      intro p
      simp only [act2, actN, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul,
        aug_single]
      rfl
    | add x y hx hy =>
      intro p
      simp only [map_add, LinearMap.add_apply, hx, hy, Prod.mk_add_mk, add_smul]
    | smul r x hx =>
      intro p
      simp only [map_smul, LinearMap.smul_apply, hx, Prod.smul_mk, smul_eq_mul, mul_assoc]
  haveI := hN
  obtain ⟨P, n, r₀, hPmul, hPleft, hPzero', hr₀, hPg⟩ := exists_rad_data act2 (fun x hx => by
    have := congrArg (fun f : Module.End ℚ (ℚ × N) => (f ((1 : ℚ), (0 : N))).1) hx
    simpa [act2_apply] using this)
  have hPzero : ∀ z, P (n + 1) z → actN z = 0 := fun z hz => by
    have h2 := hPzero' z hz
    refine LinearMap.ext fun m => ?_
    have := congrArg (fun f : Module.End ℚ (ℚ × N) => (f ((0 : ℚ), m)).2) h2
    simpa [act2_apply] using this
  set V := Submodule.span k (Set.range fun g : Γ => g • y₀) with hVdef
  have hVinv := inv_span_k hk y₀
  have hy₀V : y₀ ∈ V := Submodule.subset_span ⟨1, one_smul _ _⟩
  have hzero : ∀ z, P (n + 1) z → ∀ v ∈ V, act F Γ z v = 0 := by
    intro z hz v hv
    have hρz := hPzero z hz
    have hgen : V ≤ LinearMap.ker (actK hk z) := by
      rw [hVdef, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show act F Γ z (g • y₀) = 0
      have hgN : g • y₀ ∈ N := Submodule.subset_span ⟨g, rfl⟩
      rw [← actN_apply z ⟨_, hgN⟩, hρz]; rfl
    exact hgen hv
  let T : ℕ → Submodule k F := fun m =>
    Submodule.span k {y | ∃ z, P m z ∧ ∃ v ∈ V, y = act F Γ z v}
  have hTV : ∀ m, T m ≤ V := fun m => Submodule.span_le.2 (by
    rintro _ ⟨z, -, v, hv, rfl⟩; exact act_mem_of_inv V hVinv z hv)
  have hTzero : T (n + 1) = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨z, hz, v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact hzero z hz v hv
  have hT1 : ∀ M, IsMaxInv (Γ := Γ) V M → T 1 ≤ M := by
    intro M hM
    have hMst : ∀ z, ∀ y ∈ M, act F Γ z y ∈ M := fun z y hy => act_mem_of_inv M hM.1.2 z hy
    have hcomap : ∀ m z, P m z → M ⊔ T 1 ≤ (M ⊔ T (m + 1)).comap (actK hk z) := by
      intro m z hz
      refine sup_le (fun y hy => Submodule.mem_sup_left (hMst z y hy)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨z', hz', v, hv, rfl⟩
      show act F Γ z (act F Γ z' v) ∈ M ⊔ T (m + 1)
      rw [← Module.End.mul_apply, ← map_mul]
      exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨z * z', hPmul m z z' hz hz', v, hv, rfl⟩)
    have hU : Inv (Γ := Γ) V (M ⊔ T 1) := by
      refine ⟨sup_le hM.1.1 (hTV 1), fun g y hy => ?_⟩
      have hle : M ⊔ T 1 ≤ (M ⊔ T 1).comap (actK hk (MonoidAlgebra.single g 1)) := by
        refine sup_le (fun y hy => Submodule.mem_sup_left (hMst _ y hy)) ?_
        rw [Submodule.span_le]
        rintro _ ⟨z', hz', v, hv, rfl⟩
        show act F Γ (MonoidAlgebra.single g 1) (act F Γ z' v) ∈ M ⊔ T 1
        rw [← Module.End.mul_apply, ← map_mul]
        exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨_, hPleft _ z' hz', v, hv, rfl⟩)
      have := hle hy
      rw [Submodule.mem_comap, actK_apply, act_of] at this
      exact this
    rcases hM.2.2 _ hU le_sup_left with h | h
    · rw [← h]; exact le_sup_right
    · exfalso
      have hall : ∀ m, V ≤ M ⊔ T (m + 1) := by
        intro m
        induction m with
        | zero => exact h.ge
        | succ m ih =>
          have hle : T (m + 1) ≤ M ⊔ T (m + 1 + 1) := Submodule.span_le.2 (by
            rintro _ ⟨z, hz, v, hv, rfl⟩
            have hv' : v ∈ M ⊔ T 1 := by rw [h]; exact hv
            exact hcomap (m + 1) z hz hv')
          exact ih.trans (sup_le le_sup_left hle)
      have := hall n
      rw [hTzero, sup_bot_eq] at this
      exact hM.2.1 (le_antisymm hM.1.1 this)
  refine ⟨r₀, hr₀, fun γ => ?_⟩
  have hmem : γ • act F Γ r₀ y₀ - act F Γ r₀ y₀ ∈ T 1 := by
    apply Submodule.subset_span
    refine ⟨(MonoidAlgebra.single γ 1 - 1) * r₀, hPg γ, y₀, hy₀V, ?_⟩
    rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, act_of, map_one,
      Module.End.one_apply]
  rw [rad, Submodule.mem_inf, Submodule.mem_sInf]
  exact ⟨hTV 1 hmem, fun M hM => hT1 M hM hmem⟩

end SemialgMoments.DiffWr

end
