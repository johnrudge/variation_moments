module

public import SemialgMoments.Families.BranchAny
public import SemialgMoments.Families.ThmDPrime
public import SemialgMoments.Families.MonoZero

/-!
# Theorem D and Corollary reducible for germs and loops

`thmD_any`, `cor_reducible_any` and `cor_algebraic_any` state Theorem D and Corollary reducible
in the fraction field `FN` of the Nilsson ring, with the monodromy group `Γ` the free group on the
loops. Here they are restated with the objects of the manuscript only: germs at the base point,
continuation along loops, the span `V` of the continuations of `G` and the span `W` of the
differences `γG - G`, subspaces of `V` stable under continuation along every loop, and rational
functions as quotients of polynomials.

* `thmD_germ` (Theorem D), `cor_reducible_germ` (Corollary reducible).
* `thmD_germ_gen`, `cor_reducible_germ_gen` (Theorem D′): the same when the moments generate a
  field `ℚ(M_0, M_1, …)` meeting `π𝒫` only in `0` (`PiFree M`, see `Families/ThmDPrime.lean`);
  the algebraic versions are the special case `piFree_of_alg`.
-/

open Filter Topology Set unitInterval
open scoped PowerSeries Topology
open Polynomial

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ArithVar SemialgMoments.Monodromy SemialgMoments.DiffWr

/-! ## The objects of the manuscript -/

/-- The germ `u` at `a` continues along `γ` from `a` to `b`, ending with the germ `v`. -/
def GContTo {a b : ℂ} (γ : Path a b) (u : Germ (𝓝 a) ℂ) (v : Germ (𝓝 b) ℂ) : Prop :=
  ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
    ((F 0 : ℂ → ℂ) : Germ (𝓝 a) ℂ) = u ∧ ((F 1 : ℂ → ℂ) : Germ (𝓝 b) ℂ) = v

/-- The germ `u` continues along every path in `ℂ ∖ S` from `a`. -/
def GContOff (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Prop :=
  ∀ (b : ℂ) (γ : Path a b), (∀ s, γ s ∉ S) → ∃ v, GContTo γ u v

/-- `V`. -/
def GBranch (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Submodule ℂ (Germ (𝓝 a) ℂ) :=
  Submodule.span ℂ {v | ∃ γ : Path a a, (∀ s, γ s ∉ S) ∧ GContTo γ u v}

/-- `W`. -/
def GDiff (S : Set ℂ) {a : ℂ} (u : Germ (𝓝 a) ℂ) : Submodule ℂ (Germ (𝓝 a) ℂ) :=
  Submodule.span ℂ {w | ∃ γ : Path a a, (∀ s, γ s ∉ S) ∧ ∃ v, GContTo γ u v ∧ w = v - u}

/-- Stability under continuation along the loops. -/
def GInv (S : Set ℂ) {a : ℂ} (U : Submodule ℂ (Germ (𝓝 a) ℂ)) : Prop :=
  ∀ γ : Path a a, (∀ s, γ s ∉ S) → ∀ u ∈ U, ∀ v, GContTo γ u v → v ∈ U

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-! ## `NR` as a complex vector space -/

/-- Polynomials in `NR`. -/
def polyNHom : ℂ[X] →+* NRτ where
  toFun := polyN (t₀ := (τ : ℂ)) hS
  map_one' := Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))
  map_mul' P Q := Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))
  map_zero' := Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))
  map_add' P Q := Subtype.ext (Subtype.ext (Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)))

/-- The complex structure of `FN` (from `algFN`), the one used in `thmD_any`. -/
abbrev modFN : Module ℂ FNτ := Algebra.toModule

attribute [local instance 3000] modFN

/-- `ℂ ⊆ NR`, by the constants. -/
def algNR : Algebra ℂ NRτ := ((polyNHom hS (τ := τ)).comp Polynomial.C).toAlgebra

attribute [local instance] algNR

theorem smul_NR (c : ℂ) (y : NRτ) : c • y = polyN (t₀ := (τ : ℂ)) hS (Polynomial.C c) * y := by
  rw [Algebra.smul_def]; rfl

/-- The germ of an element of `NR`. -/
def κL : NRτ →ₗ[ℂ] Germ (𝓝 (τ : ℂ)) ℂ where
  toFun y := ((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ)
  map_add' _ _ := rfl
  map_smul' c y := by
    rw [smul_NR]
    show (((polyN (t₀ := (τ : ℂ)) hS (Polynomial.C c) : NRτ) : O S (τ : ℂ)) :
        Germ (𝓝 (τ : ℂ)) ℂ) *
        ((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ) = c • ((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ)
    induction ((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ) using Germ.inductionOn with
    | h f =>
      show ((fun z : ℂ => (Polynomial.C c).eval z : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) *
          (f : Germ (𝓝 (τ : ℂ)) ℂ) = c • (f : Germ (𝓝 (τ : ℂ)) ℂ)
      rw [← Germ.coe_mul, ← Germ.coe_smul]
      exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)

/-- The image of an element of `NR` in `FN`. -/
def θL : NRτ →ₗ[ℂ] FNτ where
  toFun y := ιN y
  map_add' _ _ := map_add _ _ _
  map_smul' c y := by
    rw [smul_NR, map_mul]
    rfl

theorem κL_injective : Function.Injective (κL hS (τ := τ)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem θL_injective : Function.Injective (θL hS (τ := τ)) :=
  IsFractionRing.injective NRτ FNτ

/-! ## Continuation of elements of `NR` along loops -/

theorem gContTo_contEquivN (ℓ : Loop S (τ : ℂ)) (y : NRτ) :
    GContTo ℓ.1 (κL hS y) (κL hS (contEquivN hS ℓ y)) := by
  obtain ⟨hF, h0⟩ := contFam_spec ℓ (y : O S (τ : ℂ))
  refine ⟨contFam ℓ (y : O S (τ : ℂ)), hF, ?_, rfl⟩
  show _ = ((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ)
  rw [← rep_coe (y : O S (τ : ℂ))]
  exact Germ.coe_eq.2 h0

theorem eq_of_gContTo (ℓ : Loop S (τ : ℂ)) (y : NRτ) {v : Germ (𝓝 (τ : ℂ)) ℂ}
    (h : GContTo ℓ.1 (κL hS y) v) : v = κL hS (contEquivN hS ℓ y) := by
  obtain ⟨F, hF, h0, h1⟩ := h
  obtain ⟨hG, hG0⟩ := contFam_spec ℓ (y : O S (τ : ℂ))
  have h0' : contFam ℓ (y : O S (τ : ℂ)) 0 =ᶠ[𝓝 (τ : ℂ)] F 0 := by
    refine hG0.trans (Germ.coe_eq.1 ?_)
    rw [rep_coe]; exact h0.symm
  have := end_unique ℓ hG hF h0'
  rw [← h1]
  exact (Germ.coe_eq.2 this).symm

/-! ## The four spans -/

theorem branch_set_eq (x : NRτ) :
    {v | ∃ γ : Path (τ : ℂ) τ, (∀ s, γ s ∉ S) ∧ GContTo γ (κL hS x) v} =
      κL hS '' range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x := by
  ext v
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, (eq_of_gContTo hS ⟨γ, hγ⟩ x h).symm⟩
  · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨ℓ.1, ℓ.2, gContTo_contEquivN hS ℓ x⟩

theorem diff_set_eq (x : NRτ) :
    {w | ∃ γ : Path (τ : ℂ) τ, (∀ s, γ s ∉ S) ∧ ∃ v, GContTo γ (κL hS x) v ∧ w = v - κL hS x} =
      κL hS '' range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x - x := by
  ext w
  constructor
  · rintro ⟨γ, hγ, v, h, rfl⟩
    refine ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, ?_⟩
    rw [map_sub, ← eq_of_gContTo hS ⟨γ, hγ⟩ x h]
  · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨ℓ.1, ℓ.2, _, gContTo_contEquivN hS ℓ x, by simp only [map_sub]⟩

theorem orbit_eq (x : NRτ) (hτS : (τ : ℂ) ∉ S) :
    (range fun g : Γ S (τ : ℂ) => g • ιN x) =
      θL hS '' range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨δ, hδ⟩ := exists_loop hS hτS g
    exact ⟨_, ⟨δ, rfl⟩, (hδ x).symm⟩
  · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨FreeGroup.of ℓ, gen_smul hS ℓ x⟩

theorem orbit_diff_eq (x : NRτ) (hτS : (τ : ℂ) ∉ S) :
    (range fun g : Γ S (τ : ℂ) => g • ιN x - ιN x) =
      θL hS '' range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x - x := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨δ, hδ⟩ := exists_loop hS hτS g
    refine ⟨_, ⟨δ, rfl⟩, ?_⟩
    dsimp only
    rw [map_sub, hδ x]; rfl
  · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
    refine ⟨FreeGroup.of ℓ, ?_⟩
    dsimp only
    rw [gen_smul hS ℓ x, map_sub]; rfl

/-! ## Transfer of subspaces -/

theorem eq_map_comap_of_le {U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ)} {B : Submodule ℂ NRτ}
    (hU : U ≤ B.map (κL hS)) : U = (U.comap (κL hS)).map (κL hS) := by
  refine le_antisymm (fun u hu => ?_) (Submodule.map_comap_le _ _)
  obtain ⟨y, -, rfl⟩ := hU hu
  exact ⟨y, hu, rfl⟩

theorem eq_map_comap_of_le' {U : Submodule ℂ FNτ} {B : Submodule ℂ NRτ}
    (hU : U ≤ B.map (θL hS)) : U = (U.comap (θL hS)).map (θL hS) := by
  refine le_antisymm (fun u hu => ?_) (Submodule.map_comap_le _ _)
  obtain ⟨y, -, rfl⟩ := hU hu
  exact ⟨y, hu, rfl⟩

/-- A germ-level invariant subspace of `V` gives an invariant subspace of `FN`. -/
theorem inv_of_gInv (hτS : (τ : ℂ) ∉ S) {A : Submodule ℂ NRτ}
    (hA : GInv S (A.map (κL hS))) (g : Γ S (τ : ℂ)) :
    ∀ z ∈ A.map (θL hS), g • z ∈ A.map (θL hS) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_loop hS hτS g
  show g • ιN y ∈ _
  rw [hδ y]
  obtain ⟨y', hy', hyy'⟩ := hA δ.1 δ.2 _ ⟨y, hy, rfl⟩ _ (gContTo_contEquivN hS δ y)
  rw [κL_injective hS hyy'] at hy'
  exact ⟨_, hy', rfl⟩

/-- An invariant subspace of `FN` gives a germ-level invariant subspace. -/
theorem gInv_of_inv {A : Submodule ℂ NRτ}
    (hA : ∀ g : Γ S (τ : ℂ), ∀ z ∈ A.map (θL hS), g • z ∈ A.map (θL hS)) :
    GInv S (A.map (κL hS)) := by
  rintro γ hγ _ ⟨y, hy, rfl⟩ v hv
  rw [eq_of_gContTo hS ⟨γ, hγ⟩ y hv]
  have h := hA (FreeGroup.of ⟨γ, hγ⟩) _ ⟨y, hy, rfl⟩
  change FreeGroup.of _ • ιN y ∈ _ at h
  rw [gen_smul hS ⟨γ, hγ⟩ y] at h
  obtain ⟨y', hy', hyy'⟩ := h
  rw [θL_injective hS hyy'] at hy'
  exact ⟨_, hy', rfl⟩

/-! ## The germ of `G` -/

theorem cont_of_gContOff {G : ℂ → ℂ} (hτS : (τ : ℂ) ∉ S)
    (h : GContOff S ((G : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) : Cont S (τ : ℂ) G := by
  refine ⟨?_, fun z γ hγ => ?_⟩
  · obtain ⟨v, F, hF, h0, -⟩ := h τ (Path.refl _) fun _ => hτS
    exact (by simpa using hF.analyticAt 0 : AnalyticAt ℂ (F 0) (τ : ℂ)).congr (Germ.coe_eq.1 h0)
  · obtain ⟨v, F, hF, h0, -⟩ := h z γ hγ
    exact ⟨F, hF, Germ.coe_eq.1 h0⟩

/-- The data of `thmD_any`, from the germ-level hypotheses. -/
theorem exists_x {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ)
    (hcont : GContOff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) :
    ∃ φ : O S (τ : ℂ), rep φ =ᶠ[𝓝 (τ : ℂ)] (fun z => ∑' m, M m * z ^ m) ∧
      ((φ : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ) =
        (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := by
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  have hc := cont_of_gContOff hτS hcont
  exact ⟨mk hc, rep_mk hc, rfl⟩

/-! ## Theorem D -/

include hS in
/-- **Theorem D′** (Theorem D when `ℚ(M_0, M_1, …) ∩ π𝒫 = {0}`), for germs and loops. -/
theorem thmD_germ_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (hK : PiFree M)
    (hM0 : ∃ m, M m ≠ 0) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ)
    (hcont : GContOff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) :
    GDiff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ≠
        GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ∧
      ∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
        U ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        GInv S U →
        U ≠ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        U ≤ GDiff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := by
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  obtain ⟨φ, hφ, hφg⟩ := exists_x hM hG hτ hτρ hray hcont
  obtain ⟨x, hxφ, hD1, hD2⟩ := thmD_any_gen hS hM hK hM0 h0S hG hτ hτρ hray φ hφ
  set g := (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) with hg
  have hgx : g = κL hS x := by rw [← hφg, ← hxφ]; rfl
  set B : Submodule ℂ NRτ := Submodule.span ℂ (range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x)
  set D : Submodule ℂ NRτ :=
    Submodule.span ℂ (range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x - x)
  have hV : GBranch S g = B.map (κL hS) := by
    rw [GBranch, hgx, branch_set_eq hS x, Submodule.span_image]
  have hW : GDiff S g = D.map (κL hS) := by
    rw [GDiff, hgx, diff_set_eq hS x, Submodule.span_image]
  have hV' : Submodule.span ℂ (range fun γ : Γ S (τ : ℂ) => γ • ιN x) = B.map (θL hS) := by
    rw [orbit_eq hS x hτS, Submodule.span_image]
  have hW' : Submodule.span ℂ (range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) = D.map (θL hS) := by
    rw [orbit_diff_eq hS x hτS, Submodule.span_image]
  rw [hV', hW'] at hD1 hD2
  rw [hV, hW]
  refine ⟨fun h => hD1 ?_, fun U hUV hUinv hUne => ?_⟩
  · have := Submodule.map_injective_of_injective (κL_injective hS) h
    rw [this]
  · set A := U.comap (κL hS)
    have hUA : U = A.map (κL hS) := eq_map_comap_of_le hS hUV
    have hAB : A ≤ B := by
      rw [hUA] at hUV
      exact (Submodule.map_le_map_iff_of_injective (κL_injective hS (τ := τ)) _ _).1 hUV
    have hinv : Inv (Γ := Γ S (τ : ℂ)) (B.map (θL hS)) (A.map (θL hS)) :=
      ⟨Submodule.map_mono hAB, inv_of_gInv hS hτS (hUA ▸ hUinv)⟩
    have hne : A.map (θL hS) ≠ B.map (θL hS) := by
      intro h
      apply hUne
      rw [hUA, Submodule.map_injective_of_injective (θL_injective hS) h]
    have hle := hD2 _ hinv hne
    rw [hUA]
    exact Submodule.map_mono
      ((Submodule.map_le_map_iff_of_injective (θL_injective hS (τ := τ)) _ _).1 hle)

include hS in
/-- **Theorem D**, for germs and loops (algebraic moments; the case `K ⊆ ℚ̄` of `thmD_germ_gen`). -/
theorem thmD_germ {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ Problem26.KZ.Qbar)
    (hM0 : ∃ m, M m ≠ 0) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ)
    (hcont : GContOff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) :
    GDiff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ≠
        GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ∧
      ∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
        U ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        GInv S U →
        U ≠ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        U ≤ GDiff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) :=
  thmD_germ_gen hS hM (piFree_of_alg halg) hM0 h0S hG hτ hτρ hray hcont

/-! ## Corollary reducible -/

/-- The germ map `NR → germs` is a ring homomorphism. -/
def κR : NRτ →+* Germ (𝓝 (τ : ℂ)) ℂ := (O S (τ : ℂ)).subtype.comp (NR (τ : ℂ) hS).subtype

theorem κR_apply (y : NRτ) : κR hS y = κL hS y := rfl

theorem κR_polyNHom (P : ℂ[X]) :
    κR hS (polyNHom hS P) = (((fun z : ℂ => P.eval z) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := rfl

theorem polyFHom_eq : polyFHom hS (τ := τ) = (algebraMap NRτ FNτ).comp (polyNHom hS) :=
  RingHom.ext fun _ => rfl

/-- A rational element of `FN` gives a rational function equal to the germ near `τ`. -/
theorem rational_of_mem_range {x : NRτ} {G : ℂ → ℂ}
    (hx : κL hS x = ((G : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) (h : ιN x ∈ Set.range (ψ hS (τ := τ))) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ), B.eval z * G z = A.eval z := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R.num, R.denom, R.denom_ne_zero, ?_⟩
  have hd : polyF hS (τ := τ) R.denom ≠ 0 := polyF_ne_zero hS R.denom_ne_zero
  have hψ : ψ hS (τ := τ) R = polyF hS R.num / polyF hS R.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom R]
    rw [map_div₀, ψ_algebraMap, ψ_algebraMap]
  have h1 : ιN (polyN hS R.denom * x) = ιN (polyN hS R.num) := by
    rw [map_mul]
    change polyF hS R.denom * ιN x = polyF hS R.num
    rw [← hR, hψ, mul_div_cancel₀ _ hd]
  have h2 := IsFractionRing.injective NRτ FNτ h1
  have h3 := congrArg (κR hS) h2
  rw [map_mul] at h3
  change κR hS (polyNHom hS R.denom) * κL hS x = κR hS (polyNHom hS R.num) at h3
  rw [κR_polyNHom, κR_polyNHom, hx, ← Germ.coe_mul] at h3
  filter_upwards [Germ.coe_eq.1 h3] with z hz
  simpa using hz

include hS in
/-- **Corollary reducible**, for germs and loops, when `ℚ(M_0, M_1, …) ∩ π𝒫 = {0}` (the
Corollary 2.5 part of Theorem D′): if the monodromy representation on `V` is completely
reducible, or if `G` is an algebraic function, then `G` is a rational function. -/
theorem cor_reducible_germ_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (hK : PiFree M) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ)
    (hcont : GContOff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ))
    (hred : (∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
        U ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        GInv S U → ∃ C : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
          C ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ∧
          GInv S C ∧ U ⊓ C = ⊥ ∧
          U ⊔ C = GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) ∨
      ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ),
        (p.map (Polynomial.evalRingHom z)).eval (∑' m, M m * z ^ m) = 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ), B.eval z * (∑' m, M m * z ^ m) = A.eval z := by
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  obtain ⟨φ, hφ, hφg⟩ := exists_x hM hG hτ hτρ hray hcont
  set g := (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) with hg
  rcases hred with hcr | ⟨p, hp0, hpG⟩
  · obtain ⟨x, hxφ, hx⟩ := cor_reducible_any_gen hS hM hK h0S hG hτ hτρ hray φ hφ
    have hgx : g = κL hS x := by rw [← hφg, ← hxφ]; rfl
    refine rational_of_mem_range hS (G := fun z => ∑' m, M m * z ^ m) hgx.symm (hx ?_)
    set B : Submodule ℂ NRτ :=
      Submodule.span ℂ (range fun ℓ : Loop S (τ : ℂ) => contEquivN hS ℓ x)
    have hV : GBranch S g = B.map (κL hS) := by
      rw [GBranch, hgx, branch_set_eq hS x, Submodule.span_image]
    have hV' : Submodule.span ℂ (range fun γ : Γ S (τ : ℂ) => γ • ιN x) = B.map (θL hS) := by
      rw [orbit_eq hS x hτS, Submodule.span_image]
    rw [hV']
    rw [hV] at hcr
    intro U' hU'
    set A' := U'.comap (θL hS)
    have hUA : U' = A'.map (θL hS) := eq_map_comap_of_le' hS hU'.1
    have hA'B : A' ≤ B := by
      have := hU'.1
      rw [hUA] at this
      exact (Submodule.map_le_map_iff_of_injective (θL_injective hS (τ := τ)) _ _).1 this
    have hginv : GInv S (A'.map (κL hS)) :=
      gInv_of_inv hS fun g' z hz => by rw [← hUA] at hz ⊢; exact hU'.2 g' z hz
    obtain ⟨C, hCB, hCinv, hinf, hsup⟩ := hcr _ (Submodule.map_mono hA'B) hginv
    set AC := C.comap (κL hS)
    have hCA : C = AC.map (κL hS) := eq_map_comap_of_le hS hCB
    have hACB : AC ≤ B := by
      have := hCB
      rw [hCA] at this
      exact (Submodule.map_le_map_iff_of_injective (κL_injective hS (τ := τ)) _ _).1 this
    refine ⟨AC.map (θL hS), ⟨Submodule.map_mono hACB, inv_of_gInv hS hτS (hCA ▸ hCinv)⟩, ?_, ?_⟩
    · have h1 : A' ⊓ AC = ⊥ := by
        apply Submodule.map_injective_of_injective (κL_injective hS (τ := τ))
        rw [Submodule.map_inf _ (κL_injective hS (τ := τ)), ← hCA, hinf, Submodule.map_bot]
      rw [hUA, ← Submodule.map_inf _ (θL_injective hS (τ := τ)), h1, Submodule.map_bot]
    · have h1 : A' ⊔ AC = B := by
        apply Submodule.map_injective_of_injective (κL_injective hS (τ := τ))
        rw [Submodule.map_sup, ← hCA, hsup]
      rw [hUA, ← Submodule.map_sup, h1]
  · obtain ⟨x, hxφ, hx⟩ := cor_algebraic_any_gen hS hM hK h0S hG hτ hτρ hray φ hφ
    have hgx : g = κL hS x := by rw [← hφg, ← hxφ]; rfl
    refine rational_of_mem_range hS (G := fun z => ∑' m, M m * z ^ m) hgx.symm
      (hx (p.map (polyFHom hS)) ?_ ?_ ?_)
    · exact (Polynomial.map_ne_zero_iff (polyFHom_injective hS)).2 hp0
    · intro i
      rw [Polynomial.coeff_map]
      exact ⟨algebraMap ℂ[X] (RatFunc ℂ) (p.coeff i), ψ_algebraMap hS _⟩
    · -- the value of `p` at `G` is the image of an element of `NR` whose germ vanishes
      have hzero : p.eval₂ (polyNHom hS) x = 0 := by
        apply κL_injective hS
        rw [map_zero, ← κR_apply, Polynomial.hom_eval₂, κR_apply, ← hgx, hg]
        rw [Polynomial.eval₂_eq_sum_range]
        have hfun : ∀ i, (κR hS).comp (polyNHom hS) (p.coeff i) =
            (((fun z : ℂ => (p.coeff i).eval z) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := fun i => rfl
        simp only [hfun]
        have hsum : (∑ i ∈ Finset.range (p.natDegree + 1),
            (((fun z : ℂ => (p.coeff i).eval z) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) *
              (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ^ i) =
            (((fun z : ℂ => (p.map (Polynomial.evalRingHom z)).eval (∑' m, M m * z ^ m)) :
              ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := by
          have e : ∀ f : ℂ → ℂ, ((f : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) =
              Germ.coeRingHom (𝓝 (τ : ℂ)) f := fun _ => rfl
          simp only [e, ← map_pow, ← map_mul, ← map_sum]
          congr 1
          funext z
          rw [Finset.sum_apply, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
          simp
        rw [hsum]
        exact Germ.coe_eq.2 hpG
      rw [Polynomial.eval_map, polyFHom_eq, ← Polynomial.hom_eval₂, hzero, map_zero]

include hS in
/-- **Corollary reducible**, for germs and loops (algebraic moments; the case `K ⊆ ℚ̄` of
`cor_reducible_germ_gen`). -/
theorem cor_reducible_germ {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (halg : ∀ m, M m ∈ Problem26.KZ.Qbar) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ)
    (hcont : GContOff S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ))
    (hred : (∀ U : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
        U ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) →
        GInv S U → ∃ C : Submodule ℂ (Germ (𝓝 (τ : ℂ)) ℂ),
          C ≤ GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) ∧
          GInv S C ∧ U ⊓ C = ⊥ ∧
          U ⊔ C = GBranch S (((fun z : ℂ => ∑' m, M m * z ^ m) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)) ∨
      ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ),
        (p.map (Polynomial.evalRingHom z)).eval (∑' m, M m * z ^ m) = 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ᶠ z in 𝓝 (τ : ℂ), B.eval z * (∑' m, M m * z ^ m) = A.eval z :=
  cor_reducible_germ_gen hS hM (piFree_of_alg halg) h0S hG hτ hτρ hray hcont hred

end SemialgMoments.ThmE.Analytic
