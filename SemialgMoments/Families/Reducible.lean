module

public import SemialgMoments.Families.ThmD
public import Mathlib.RepresentationTheory.Maschke

/-!
# Corollary reducible

* `exists_invCompl`: Maschke's theorem for a representation with finite image.
* `cor_reducible`: if the monodromy representation on `V` is completely reducible then `G` is a
  rational function.
* `cor_algebraic`: if `G` is algebraic over `ℂ(t)` then `G` is a rational function. Here the
  lattice inputs reduce to the augmentation, since the orbit of `G` is finite.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial
open scoped Classical

namespace SemialgMoments.DiffWr

/-! ### Maschke's theorem for a representation with finite image -/

section Maschke

variable {k : Type*} [Field k] [CharZero k] {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem exists_invCompl (ρ : Representation k Γ V) (hfin : (Set.range ρ).Finite)
    (U : Submodule k V) (hU : ∀ g v, v ∈ U → ρ g v ∈ U) :
    ∃ C : Submodule k V, (∀ g v, v ∈ C → ρ g v ∈ C) ∧ IsCompl U C := by
  set G' := ρ.toHomUnits.range with hG'
  have hfin' : Finite G' := by
    have : Set.InjOn (fun u : (Module.End k V)ˣ => (u : Module.End k V))
        (G' : Set (Module.End k V)ˣ) := fun a _ b _ h => Units.ext h
    have himg : (fun u : (Module.End k V)ˣ => (u : Module.End k V)) '' (G' : Set _) ⊆
        Set.range ρ := by
      rintro _ ⟨u, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
    exact Set.Finite.to_subtype ((hfin.subset himg).of_finite_image this)
  have hne : NeZero (Nat.card G' : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  set ρ' : Representation k G' V := (Units.coeHom (Module.End k V)).comp G'.subtype with hρ'
  have hρ'g : ∀ g : Γ, ρ' ⟨ρ.toHomUnits g, g, rfl⟩ = ρ g := fun g => rfl
  have hinv : ∀ (g' : G') (v : V), v ∈ U → ρ' g' v ∈ U := by
    rintro ⟨_, g, rfl⟩ v hv
    rw [hρ'g]; exact hU g v hv
  obtain ⟨C', hC'⟩ := exists_isCompl (⟨U, hinv⟩ : Subrepresentation ρ')
  refine ⟨C'.toSubmodule, fun g v hv => ?_, ?_⟩
  · rw [← hρ'g]; exact C'.apply_mem_toSubmodule _ hv
  · constructor
    · rw [disjoint_iff]
      have := congrArg Subrepresentation.toSubmodule hC'.1.eq_bot
      exact this
    · rw [codisjoint_iff]
      have := congrArg Subrepresentation.toSubmodule hC'.2.eq_top
      exact this

end Maschke

/-! ### The action on an invariant subspace -/

section Restrict

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable (hk : ∀ (g : Γ) (c : k), g • algebraMap k F c = algebraMap k F c)
include hk

theorem smul_ksmul (g : Γ) (c : k) (y : F) : g • (c • y) = c • (g • y) := by
  rw [Algebra.smul_def, smul_mul', hk, ← Algebra.smul_def]

/-- The action of `Γ` on an invariant subspace. -/
def ρV (V : Submodule k F) (hV : ∀ (g : Γ), ∀ y ∈ V, g • y ∈ V) : Representation k Γ V where
  toFun g :=
    { toFun := fun v => ⟨g • (v : F), hV g v v.2⟩
      map_add' := fun v w => Subtype.ext (smul_add g (v : F) w)
      map_smul' := fun c v => Subtype.ext (smul_ksmul hk g c v) }
  map_one' := by ext v; exact one_smul _ _
  map_mul' g h := by ext v; exact mul_smul _ _ _

theorem ρV_apply (V : Submodule k F) (hV : ∀ (g : Γ), ∀ y ∈ V, g • y ∈ V) (g : Γ) (v : V) :
    ((ρV hk V hV g v : V) : F) = g • (v : F) := rfl

/-- The linear map `y ↦ g • y`. -/
def gK (g : Γ) : F →ₗ[k] F where
  toFun y := g • y
  map_add' := smul_add g
  map_smul' := smul_ksmul hk g

/-- The image of `Γ` in `End(V)` is finite when `V` is spanned by a finite orbit. -/
theorem range_ρV_finite (y₀ : F) (hO : (Set.range fun g : Γ => g • y₀).Finite)
    (V : Submodule k F) (hV : ∀ (g : Γ), ∀ y ∈ V, g • y ∈ V)
    (hspan : V = Submodule.span k (Set.range fun g : Γ => g • y₀)) :
    (Set.range (ρV hk V hV)).Finite := by
  set O := Set.range fun g : Γ => g • y₀ with hOdef
  haveI : Finite O := hO.to_subtype
  have hOmem : ∀ (g : Γ) (o : O), g • (o : F) ∈ O := by
    rintro g ⟨_, h, rfl⟩; exact ⟨g * h, mul_smul _ _ _⟩
  set π : Γ → (O → O) := fun g o => ⟨g • (o : F), hOmem g o⟩ with hπ
  have hdet : ∀ g h : Γ, π g = π h → ρV hk V hV g = ρV hk V hV h := by
    intro g h hgh
    have hle : V ≤ LinearMap.eqLocus (gK hk g) (gK hk h) := by
      rw [hspan, Submodule.span_le]
      intro o ho
      have := congrArg Subtype.val (congrFun hgh ⟨o, ho⟩)
      exact this
    ext v
    exact hle v.2
  set Φ : (O → O) → Module.End k V := fun σ =>
    if hσ : ∃ g, π g = σ then ρV hk V hV hσ.choose else 0 with hΦ
  have hsub : Set.range (ρV hk V hV) ⊆ Set.range Φ := by
    rintro _ ⟨g, rfl⟩
    refine ⟨π g, ?_⟩
    have hex : ∃ g', π g' = π g := ⟨g, rfl⟩
    simp only [hΦ, dite_eq_left hex]
    exact hdet _ _ hex.choose_spec
  exact (Set.finite_range Φ).subset hsub

/-- Complete reducibility of a subspace spanned by a finite orbit. -/
theorem complRed_of_finite (hchar : CharZero k) (y₀ : F)
    (hO : (Set.range fun g : Γ => g • y₀).Finite) (V : Submodule k F)
    (hspan : V = Submodule.span k (Set.range fun g : Γ => g • y₀)) :
    ∀ U : Submodule k F, Inv (Γ := Γ) V U →
      ∃ C : Submodule k F, Inv (Γ := Γ) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V := by
  have hV : ∀ (g : Γ), ∀ y ∈ V, g • y ∈ V := by
    intro g y hy
    rw [hspan] at hy ⊢
    refine Submodule.span_induction (p := fun y _ => g • y ∈ _) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, mul_smul _ _ _⟩
    · rw [smul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [smul_add]; exact add_mem ha hb
    · intro c a _ ha; rw [smul_ksmul hk]; exact Submodule.smul_mem _ c ha
  intro U hU
  set ρ := ρV hk V hV
  set U' := U.comap V.subtype with hU'
  have hU'inv : ∀ g v, v ∈ U' → ρ g v ∈ U' := fun g v hv => hU.2 g _ hv
  obtain ⟨C', hC'inv, hC'⟩ := exists_invCompl ρ (range_ρV_finite hk y₀ hO V hV hspan) U' hU'inv
  have hUm : U'.map V.subtype = U := by
    rw [hU', Submodule.map_comap_subtype, inf_eq_right.2 hU.1]
  refine ⟨C'.map V.subtype, ⟨fun v hv => ?_, fun g v hv => ?_⟩, ?_, ?_⟩
  · obtain ⟨w, -, rfl⟩ := hv; exact w.2
  · obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨ρ g w, hC'inv g w hw, rfl⟩
  · rw [← hUm, ← Submodule.map_inf _ V.injective_subtype, hC'.1.eq_bot, Submodule.map_bot]
  · rw [← hUm, ← Submodule.map_sup, hC'.2.eq_top, Submodule.map_subtype_top]

end Restrict

end SemialgMoments.DiffWr

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.ArithVar Problem26

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

/-- **Corollary reducible.** If the monodromy representation on `V` is completely reducible, then
`G` is a rational function. -/
theorem cor_reducible (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hlat : LatticeIn hS x)
    (hcr : ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
  obtain ⟨hWV, hmax⟩ := thmD hS h0S hτ0 hray hM halg hτρ hg x hx hx0 V hspan hlat
  set W := Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) with hWdef
  have hy0V : ιN x ∈ V := by rw [hspan]; exact Submodule.subset_span ⟨1, one_smul _ _⟩
  have hgV : ∀ γ : Γ S (τ : ℂ), γ • ιN x ∈ V := fun γ => by
    rw [hspan]; exact Submodule.subset_span ⟨γ, rfl⟩
  have hWle : W ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨γ, rfl⟩; exact V.sub_mem (hgV γ) hy0V)
  have hWinv : Inv (Γ := Γ S (τ : ℂ)) V W := by
    refine ⟨hWle, fun g y hy => ?_⟩
    refine Submodule.span_induction (p := fun y _ => g • y ∈ W) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨γ, rfl⟩
      have : g • (γ • ιN x - ιN x) = ((g * γ) • ιN x - ιN x) - (g • ιN x - ιN x) := by
        rw [smul_sub, mul_smul]; abel
      rw [this]
      exact W.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    · rw [smul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [smul_add]; exact add_mem ha hb
    · intro c a _ ha
      rw [smul_ksmul (actHyp hS ht₀).fix_k]; exact W.smul_mem c ha
  obtain ⟨C, hCinv, hWC, hWCV⟩ := hcr W hWinv
  have hW0 : W = ⊥ := by
    by_contra hW0
    have hCV : C ≠ V := by
      intro hCV
      apply hW0
      rw [← hWC, hCV, inf_eq_left.2 hWle]
    have hCW : C ≤ W := hmax C hCinv hCV
    apply hWV
    rw [← hWCV, sup_eq_left.2 hCW]
  refine (actHyp hS ht₀).fixed _ fun γ => ?_
  have : γ • ιN x - ιN x ∈ W := Submodule.subset_span ⟨γ, rfl⟩
  rw [hW0, Submodule.mem_bot, sub_eq_zero] at this
  exact this

/-- **Corollary reducible, algebraic case.** If `G` is algebraic over `ℂ(t)` then it is a
rational function. The lattice inputs reduce to the augmentation, as the orbit is finite. -/
theorem cor_algebraic (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (p : Polynomial FNτ) (hp : p ≠ 0) (hpK : ∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ)))
    (hroot : p.eval (ιN x) = 0)
    (haug : ∀ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), act FNτ (Γ S (τ : ℂ)) a (ιN x) = 0 →
      aug (Γ S (τ : ℂ)) a = 0) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  set H := actHyp hS ht₀
  -- the orbit is finite
  have hO : (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨γ, rfl⟩
    have hpγ : γ • p = p := by
      ext i
      rw [Polynomial.coeff_smul]
      obtain ⟨a, ha⟩ := hpK i
      rw [← ha, H.fix_K]
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    have := Polynomial.smul_eval_smul FNτ γ p (ιN x)
    rw [hpγ, hroot, smul_zero] at this
    exact this
  set V := Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) with hV
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hO
  have hlat : LatticeIn hS x := ⟨FiniteDimensional.span_of_finite ℚ hO, haug⟩
  exact cor_reducible hS h0S hτ0 hray hM halg hτρ hg x hx V rfl hlat
    (complRed_of_finite H.fix_k inferInstance (ιN x) hO V rfl)

end SemialgMoments.ThmE.Analytic
