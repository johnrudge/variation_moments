module

public import SemialgMoments.Families.DiffLat
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Lemma idempotent

Let `Γ` act on a field `F` of characteristic zero by ring automorphisms fixing a subfield `k`,
and let `y₀ ∈ F`. Suppose that the rational span `N` of the orbit `Γ y₀` is finite dimensional
and that the augmentation of `ℚΓ` is defined on `N`: if `∑ x_g g y₀ = 0` then `∑ x_g = 0`.
Then there is `a ∈ ℚΓ` with `∑ a_g = 1` such that `Z = a y₀` satisfies `γ Z - Z ∈ rad V` for
every `γ`, where `V` is the `k`-span of the orbit (`idempotent`).

The proof uses the radical `J` of the image `A` of `ℚΓ` in `End_ℚ N`: `A / J` is semisimple and
`J` is nilpotent. The ideal of `A / J` given by the augmentation ideal has a complement, which
gives `a` with `(g - 1) a ∈ J`. Finally `J` maps `V` into every maximal invariant subspace, by
nilpotency.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace SemialgMoments.DiffWr

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]

/-- `g` as a `ℚ`-linear map. -/
def gLin (g : Γ) : Module.End ℚ F := (MulSemiringAction.toRingHom Γ F g).toRatAlgHom.toLinearMap

theorem gLin_apply (g : Γ) (y : F) : gLin g y = g • y := rfl

/-- `Γ → End_ℚ F`. -/
def gHom : Γ →* Module.End ℚ F where
  toFun := gLin
  map_one' := by ext y; rw [gLin_apply, one_smul]; rfl
  map_mul' g h := by ext y; rw [gLin_apply, mul_smul]; rfl

variable (Γ F) in
/-- The action of the rational group algebra. -/
def act : MonoidAlgebra ℚ Γ →ₐ[ℚ] Module.End ℚ F :=
  MonoidAlgebra.lift ℚ (Module.End ℚ F) Γ gHom

theorem act_single (g : Γ) (q : ℚ) (y : F) :
    act F Γ (MonoidAlgebra.single g q) y = q • (g • y) := by
  rw [act, MonoidAlgebra.lift_single]; rfl

theorem act_of (g : Γ) (y : F) : act F Γ (MonoidAlgebra.single g 1) y = g • y := by
  rw [act_single, one_smul]

variable (Γ) in
/-- The augmentation. -/
def aug : MonoidAlgebra ℚ Γ →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Γ 1

theorem aug_single (g : Γ) (q : ℚ) : aug Γ (MonoidAlgebra.single g q) = q := by
  rw [aug, MonoidAlgebra.lift_single]; simp

/-- **The ring theory behind Lemma idempotent.** Let `ρ` be a representation of `ℚΓ` on a finite
dimensional rational vector space through which the augmentation factors. With `P m z` meaning
that the image of `z` lies in the `m`th power of the radical of the image algebra, there is
`r₀` with `aug r₀ = 1` and `P 1 ((g - 1) r₀)` for all `g`. -/
theorem exists_rad_data {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : MonoidAlgebra ℚ Γ →ₐ[ℚ] Module.End ℚ V) (hρ : ∀ x, ρ x = 0 → aug Γ x = 0) :
    ∃ (P : ℕ → MonoidAlgebra ℚ Γ → Prop) (n : ℕ) (r₀ : MonoidAlgebra ℚ Γ),
      (∀ m z z', P m z → P 1 z' → P (m + 1) (z * z')) ∧
      (∀ w z, P 1 z → P 1 (w * z)) ∧
      (∀ z, P (n + 1) z → ρ z = 0) ∧
      aug Γ r₀ = 1 ∧ ∀ g : Γ, P 1 ((MonoidAlgebra.single g 1 - 1) * r₀) := by
  let A : Subalgebra ℚ (Module.End ℚ V) := ρ.range
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  let f0 : MonoidAlgebra ℚ Γ →ₐ[ℚ] A := ρ.rangeRestrict
  have hf0 : Function.Surjective f0 := AlgHom.rangeRestrict_surjective _
  have f0_zero : ∀ z, f0 z = 0 → ρ z = 0 := fun z hz => congrArg Subtype.val hz
  set J := Ring.jacobson A with hJ
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson A))
  have vanish : ∀ z, f0 z ∈ J → aug Γ z = 0 := by
    intro z hz
    have h1 : f0 (z ^ n) ∈ J ^ n := by rw [map_pow]; exact Ideal.pow_mem_pow hz n
    rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at h1
    have h2 := hρ _ (f0_zero _ h1)
    rw [map_pow] at h2
    exact eq_zero_of_pow_eq_zero h2
  -- the semisimple quotient
  let R := A ⧸ J
  let π : A →+* R := Ideal.Quotient.mk J
  let φ : MonoidAlgebra ℚ Γ →+* R := π.comp f0.toRingHom
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hf0
  have hφJ : ∀ z, φ z = 0 → f0 z ∈ J := fun z hz => Ideal.Quotient.eq_zero_iff_mem.1 hz
  let I : Submodule R R :=
    { carrier := φ '' {z | aug Γ z = 0}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        refine ⟨a + b, ?_, φ.map_add a b⟩
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      zero_mem' := ⟨0, by simp, φ.map_zero⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        obtain ⟨c', rfl⟩ := hφ c
        refine ⟨c' * a, ?_, φ.map_mul c' a⟩
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_mul, ha, mul_zero] }
  have hI2 : ∀ x ∈ I, ∀ r : R, x * r ∈ I := by
    rintro _ ⟨a, ha, rfl⟩ r
    obtain ⟨r', rfl⟩ := hφ r
    refine ⟨a * r', ?_, φ.map_mul a r'⟩
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_mul, ha, zero_mul]
  obtain ⟨L, hL⟩ := exists_isCompl I
  have h1 : (1 : R) ∈ I ⊔ L := by rw [hL.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
  have hfI : ∀ x ∈ I, x * f = 0 := fun x hx =>
    (Submodule.disjoint_def.1 hL.disjoint) _ (hI2 x hx f) (L.smul_mem x hf)
  obtain ⟨r₀, hr₀⟩ := hφ f
  obtain ⟨i, hi, rfl⟩ := he
  refine ⟨fun m z => f0 z ∈ J ^ m, n, r₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro m z z' hz hz'
    rw [map_mul, Submodule.pow_succ]
    exact Submodule.mul_mem_mul hz (by rwa [Submodule.pow_one] at hz')
  · intro w z hz
    rw [Submodule.pow_one] at hz ⊢
    rw [map_mul]; exact J.mul_mem_left _ hz
  · intro z hz
    rw [Submodule.pow_succ, hn, zero_mul, Submodule.zero_eq_bot, Submodule.mem_bot] at hz
    exact f0_zero z hz
  · have h0 : φ (1 - i - r₀) = 0 := by
      rw [φ.map_sub, φ.map_sub, φ.map_one, hr₀, ← hef]; abel
    have := vanish _ (hφJ _ h0)
    simp only [Set.mem_ofPred_eq] at hi
    rw [map_sub, map_sub, map_one, hi] at this
    linarith
  · intro g
    rw [Submodule.pow_one]
    apply hφJ
    rw [φ.map_mul, hr₀]
    refine hfI _ ⟨_, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, map_sub, aug_single, map_one, sub_self]

theorem qsmul_eq (q : ℚ) (y : F) : q • y = (q : k) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

variable (hk : ∀ (g : Γ) (c : k), g • algebraMap k F c = algebraMap k F c)
include hk

theorem act_smul (x : MonoidAlgebra ℚ Γ) (c : k) (y : F) :
    act F Γ x (c • y) = c • act F Γ x y := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, act_of, act_of, Algebra.smul_def, smul_mul', hk,
      ← Algebra.smul_def]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, smul_add]
  | smul r x hx =>
    rw [map_smul (act F Γ) r x, LinearMap.smul_apply, LinearMap.smul_apply, hx, Rat.smul_def,
      Rat.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring

/-- The action as a `k`-linear map. -/
def actK (x : MonoidAlgebra ℚ Γ) : F →ₗ[k] F where
  toFun := act F Γ x
  map_add' := map_add _
  map_smul' := act_smul hk x

theorem actK_apply (x : MonoidAlgebra ℚ Γ) (y : F) : actK hk x y = act F Γ x y := rfl

omit hk in
theorem act_mem_of_inv (U : Submodule k F) (hU : ∀ (g : Γ), ∀ y ∈ U, g • y ∈ U)
    (x : MonoidAlgebra ℚ Γ) {y : F} (hy : y ∈ U) : act F Γ x y ∈ U := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [MonoidAlgebra.of_apply, act_of]; exact hU g y hy
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact U.add_mem hx hy
  | smul r x hx => rw [map_smul, LinearMap.smul_apply, qsmul_eq (k := k)]; exact U.smul_mem _ hx

theorem inv_span_k (y₀ : F) :
    ∀ (g : Γ), ∀ y ∈ Submodule.span k (Set.range fun g : Γ => g • y₀),
      g • y ∈ Submodule.span k (Set.range fun g : Γ => g • y₀) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    exact Submodule.subset_span ⟨g * h, mul_smul g h y₀⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, smul_mul', hk, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c ha

omit hk in
theorem inv_span_q (y₀ : F) :
    ∀ (g : Γ), ∀ y ∈ Submodule.span ℚ (Set.range fun g : Γ => g • y₀),
      g • y ∈ Submodule.span ℚ (Set.range fun g : Γ => g • y₀) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    exact Submodule.subset_span ⟨g * h, mul_smul g h y₀⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [← gLin_apply, LinearMap.map_smul, gLin_apply]
    exact Submodule.smul_mem _ c ha

/-- **Lemma idempotent.** -/
theorem idempotent (y₀ : F)
    (hN : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun g : Γ => g • y₀)))
    (haug : ∀ x : MonoidAlgebra ℚ Γ, act F Γ x y₀ = 0 → aug Γ x = 0) :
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
  obtain ⟨P, n, r₀, hPmul, hPleft, hPzero, hr₀, hPg⟩ := exists_rad_data actN (fun x hx =>
    haug x (by rw [← actN_apply x ⟨y₀, hy₀N⟩, hx]; rfl))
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
