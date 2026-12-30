module

public import SemialgMoments.Families.CHBridge

/-!
# Singular homology of a pair of subsets of `ℂ^N`, and concrete chains

For `S, T ⊆ ℂ^N`, the **singular homology** `Hs S T q = H_q(S, S ∩ T; ℤ)` is the normalised
continuous cubical singular homology of the subspace `S` relative to `S ∩ T` (`CubHom`, Massey's
definition of singular homology): relative cycles modulo relative boundaries.

Concrete chains (`Chain q N`, maps `ℝ^q → ℂ^N` meaningful on `[0, 1]^q`) are compared with it by

* `ΦS`: restriction of cubes continuous on `[0,1]^q` with values in `S` (others give `0`); it
  commutes with the boundary (`ΦS_bdry`), sends relative cycles to relative cycles (`ΦS_relCyc`)
  and concrete relative boundaries to relative boundaries (`ΦS_relBnd`);
* `ExtS`: extension by clamping; `ExtS (ΦS Z) = clS Z` (`ExtS_ΦS`).

**`bridgeS_rel`**: if `ΦS Z` is a relative boundary, then `clS Z = ∂ e + d + δ` with continuous
cubes, `e` in `S`, `d` in `S ∩ T`, `δ` degenerate.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubHom

variable {N q : ℕ} {S T : Set (Fin N → ℂ)}

/-! ## Singular homology of a pair -/

/-- `S ∩ T`, as a subset of the subspace `S`. -/
def Tsub (S T : Set (Fin N → ℂ)) : Set ↥S := {x | x.1 ∈ T}

/-- Relative singular cycles of `(S, S ∩ T)`. -/
abbrev ZS (S T : Set (Fin N → ℂ)) (q : ℕ) : Submodule ℤ (Ch q ↥S) := relCyc ↥S (Tsub S T) q

/-- **Singular homology `H_q(S, S ∩ T; ℤ)`** (normalised cubical singular chains). -/
abbrev Hs (S T : Set (Fin N → ℂ)) (q : ℕ) : Type :=
  ZS S T q ⧸ (relBnd (Tsub S T) q).comap (ZS S T q).subtype

/-- The class of a relative cycle. -/
abbrev clsS {S : Set (Fin N → ℂ)} (T : Set (Fin N → ℂ)) (z : Ch q ↥S) (h : z ∈ ZS S T q) :
    Hs S T q :=
  Submodule.Quotient.mk ⟨z, h⟩

theorem clsS_eq_iff {z z' : Ch q ↥S} (h : z ∈ ZS S T q) (h' : z' ∈ ZS S T q) :
    clsS T z h = clsS T z' h' ↔ z - z' ∈ relBnd (Tsub S T) q := by
  rw [Submodule.Quotient.eq]
  rfl

theorem clsS_surj (κ : Hs S T q) : ∃ z, ∃ h : z ∈ ZS S T q, κ = clsS T z h := by
  obtain ⟨⟨z, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ κ
  exact ⟨z, h, rfl⟩

/-! ## Restriction and extension of cubes -/

/-- A concrete cube continuous on `[0,1]^q` with values in `S` there. -/
def GoodS (S : Set (Fin N → ℂ)) (c : Cub q N) : Prop :=
  ContinuousOn c (cube q) ∧ ∀ x ∈ cube q, c x ∈ S

/-- Restriction of a good cube. -/
def resCuS (c : Cub q N) (h : GoodS S c) : Cu q ↥S :=
  ⟨fun x => ⟨c fun i => (x i : ℝ), h.2 _ (coeI_mem_cube x)⟩,
    (h.1.comp_continuous (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
      coeI_mem_cube).subtype_mk _⟩

/-- Extension of an abstract cube by clamping. -/
def extCuS (c : Cu q ↥S) : Cub q N := fun x => (c (clampI x)).1

theorem continuous_extCuS (c : Cu q ↥S) : Continuous (extCuS c) :=
  continuous_subtype_val.comp (c.continuous.comp continuous_clampI)

theorem extCuS_mem (c : Cu q ↥S) (x : Fin q → ℝ) : extCuS c x ∈ S := (c (clampI x)).2

theorem goodS_face {c : Cub (q + 1) N} (h : GoodS S c) (i : Fin (q + 1)) (b : Bool) :
    GoodS S (face i (TrivChains.ev b) c) :=
  ⟨continuousOn_face h.1 i (TrivChains.ev_mem b),
    fun x hx => h.2 _ (TrivChains.insertNth_mem_cube i (TrivChains.ev_mem b) hx)⟩

theorem resCuS_face {c : Cub (q + 1) N} (h : GoodS S c) (i : Fin (q + 1)) (b : Bool) :
    resCuS (face i (TrivChains.ev b) c) (goodS_face h i b) = fc i (CubHom.ev b) (resCuS c h) := by
  ext x
  simp only [resCuS, ContinuousMap.coe_mk, fc_apply, face]
  rw [coe_insertNth, evI]

theorem extCuS_fc (c : Cu (q + 1) ↥S) (i : Fin (q + 1)) (b : Bool) :
    extCuS (fc i (CubHom.ev b) c) = face i (TrivChains.ev b) (extCuS c) := by
  funext x
  simp only [extCuS, fc_apply, face]
  rw [← evI, clampI_insertNth]

/-! ## The comparison maps -/

/-- Restriction of one cube, or `0`. -/
def resQS (S : Set (Fin N → ℂ)) (c : Cub q N) : Ch q ↥S :=
  if h : GoodS S c then Finsupp.single (resCuS c h) 1 else 0

variable (S) in
/-- **Restriction of chains.** -/
def ΦS : Chain q N →+ Ch q ↥S :=
  Finsupp.liftAddHom fun c => zmultiplesHom _ (resQS S c)

theorem ΦS_single (c : Cub q N) (n : ℤ) : ΦS S (Finsupp.single c n) = n • resQS S c := by
  simp [ΦS]

/-- **Extension of chains.** -/
def ExtS : Ch q ↥S →+ Chain q N := Finsupp.mapDomain.addMonoidHom extCuS

theorem ExtS_single (c : Cu q ↥S) (n : ℤ) :
    ExtS (Finsupp.single c n) = Finsupp.single (extCuS c) n := by
  simp [ExtS]

/-- Precomposition with the clamp. -/
def clS : Chain q N →+ Chain q N := Finsupp.mapDomain.addMonoidHom fun c => c ∘ clampR

theorem clS_single (c : Cub q N) (n : ℤ) :
    clS (Finsupp.single c n) = Finsupp.single (c ∘ clampR) n := by
  simp [clS]

/-- All cubes are good. -/
def AllGoodS (S : Set (Fin N → ℂ)) (Z : Chain q N) : Prop := ∀ c ∈ Z.support, GoodS S c

theorem resQS_face {c : Cub (q + 1) N} (h : GoodS S c) (i : Fin (q + 1)) (b : Bool) :
    resQS S (face i (TrivChains.ev b) c) = Finsupp.single (fc i (CubHom.ev b) (resCuS c h)) 1 := by
  rw [resQS, dite_eq_left (goodS_face h i b), resCuS_face]

theorem ΦS_bdryCube {c : Cub (q + 1) N} (h : GoodS S c) :
    ΦS S (bdryCube c) = bdryCu (resCuS c h) := by
  simp only [bdryCube, bdryCu, map_sum, map_zsmul, map_sub, ΦS_single, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 := resQS_face h i false
  have e1 := resQS_face h i true
  simp only [TrivChains.ev, CubHom.ev, Bool.false_eq_true, ite_false, ite_true] at e0 e1
  rw [e0, e1]

theorem sum_single_supportS {M : Type*} [AddCommMonoid M] (f : Cub q N →₀ ℤ)
    (F : (Cub q N →₀ ℤ) →+ M) : F f = ∑ c ∈ f.support, F (Finsupp.single c (f c)) := by
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum]

theorem ΦS_bdry {Z : Chain (q + 1) N} (hZ : AllGoodS S Z) : ΦS S (bdry Z) = bd (ΦS S Z) := by
  rw [show ΦS S (bdry Z) = ((ΦS S).comp bdry) Z from rfl,
    show bd (ΦS S Z) = ((bd.toAddMonoidHom).comp (ΦS S)) Z from rfl,
    sum_single_supportS Z, sum_single_supportS Z]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [TrivChains.bdry_single', map_zsmul, ΦS_bdryCube (hZ c hc),
    ΦS_single, resQS, dite_eq_left (hZ c hc), map_zsmul, bd_single, one_smul]

theorem ExtS_bd (w : Ch (q + 1) ↥S) : ExtS (bd w) = bdry (ExtS w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r =>
    rw [bd_single, map_zsmul, ExtS_single, TrivChains.bdry_single', bdryCu, bdryCube]
    simp only [map_sum, map_zsmul, map_sub, ExtS_single]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := extCuS_fc c i false
    have h1 := extCuS_fc c i true
    simp only [TrivChains.ev, CubHom.ev, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    rw [h0, h1]

theorem ExtS_ΦS {Z : Chain q N} (hZ : AllGoodS S Z) : ExtS (ΦS S Z) = clS Z := by
  rw [show ExtS (ΦS S Z) = (ExtS.comp (ΦS S)) Z from rfl, sum_single_supportS Z,
    sum_single_supportS Z clS]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [AddMonoidHom.comp_apply, ΦS_single, resQS, dite_eq_left (hZ c hc), map_zsmul, ExtS_single,
    show extCuS (resCuS c (hZ c hc)) = c ∘ clampR from rfl, clS_single, Finsupp.smul_single_one]

/-! ## Relative cycles and boundaries -/

theorem allGoodS_of_suppInC {Z : Chain q N} (h : SuppInC Z S) : AllGoodS S Z := h

/-- A concrete chain of good cubes in `S ∩ T` restricts into `chA (Tsub S T)`. -/
theorem ΦS_mem_chA {d : Chain q N} (hd : ∀ c ∈ d.support, GoodS (S ∩ T) c) :
    ΦS S d ∈ chA (Tsub S T) q := by
  rw [sum_single_supportS d (ΦS S)]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hg : GoodS S c := ⟨(hd c hc).1, fun x hx => ((hd c hc).2 x hx).1⟩
  rw [ΦS_single, resQS, dite_eq_left hg]
  refine Submodule.smul_mem _ _ ⟨Finsupp.single ⟨fun x => ⟨resCuS c hg x, ((hd c hc).2 _
    (coeI_mem_cube x)).2⟩, (resCuS c hg).continuous.subtype_mk _⟩ 1, ?_⟩
  rw [push_single]
  rfl

/-- **Restriction of a concrete relative cycle.** -/
theorem ΦS_relCyc {Z : Chain q N} (hZ : RelCycC q Z S (S ∩ T)) : ΦS S Z ∈ ZS S T q := by
  cases q with
  | zero => exact Submodule.mem_top
  | succ q =>
    show bd (ΦS S Z) ∈ chA (Tsub S T) q ⊔ Dg q ↥S
    rw [← ΦS_bdry hZ.1]
    exact Submodule.mem_sup_left (ΦS_mem_chA hZ.2)

/-- A concrete degenerate good cube restricts to a degenerate cube. -/
theorem ΦS_mem_Dg {δ : Chain q N} (hδ : ∀ c ∈ δ.support, GoodS S c ∧ Degen c) :
    ΦS S δ ∈ Dg q ↥S := by
  rw [sum_single_supportS δ (ΦS S)]
  refine Submodule.sum_mem _ fun c hc => ?_
  rw [ΦS_single, resQS, dite_eq_left (hδ c hc).1]
  refine Submodule.smul_mem _ _ (single_mem_Dg ?_ 1)
  obtain ⟨j, hj⟩ := (hδ c hc).2
  refine ⟨j, fun x t => ?_⟩
  apply Subtype.ext
  simp only [resCuS, ContinuousMap.coe_mk]
  have : (fun i => ((Function.update x j t i : I) : ℝ)) =
      Function.update (fun i => (x i : ℝ)) j (t : ℝ) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [this, hj]

/-- **Restriction of a concrete relative boundary** `∂ e + d + δ`. -/
theorem ΦS_relBnd {e : Chain (q + 1) N} {d δ : Chain q N} (he : AllGoodS S e)
    (hd : ∀ c ∈ d.support, GoodS (S ∩ T) c) (hδ : ∀ c ∈ δ.support, GoodS S c ∧ Degen c) :
    ΦS S (bdry e + d + δ) ∈ relBnd (Tsub S T) q := by
  rw [map_add, map_add, ΦS_bdry he]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (bd_mem_bnd _)
  · exact Submodule.mem_sup_right (ΦS_mem_chA hd)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (ΦS_mem_Dg hδ))

/-- **From a relative boundary to a concrete relation.** -/
theorem bridgeS_rel {Z : Chain q N} (hZ : AllGoodS S Z)
    (h : ΦS S Z ∈ relBnd (Tsub S T) q) :
    ∃ (e : Chain (q + 1) N) (d δ : Chain q N), clS Z = bdry e + d + δ ∧
      (∀ c ∈ e.support, Continuous c ∧ ∀ x, c x ∈ S) ∧
      (∀ c ∈ d.support, Continuous c ∧ ∀ x, c x ∈ S ∩ T) ∧
      (∀ c ∈ δ.support, Continuous c ∧ (∀ x, c x ∈ S) ∧ Degen c) := by
  obtain ⟨b, hb, a, ⟨d', rfl⟩, hab⟩ := Submodule.mem_sup.1 h
  obtain ⟨_, ⟨e, rfl⟩, δ, hδ, rfl⟩ := Submodule.mem_sup.1 hb
  refine ⟨ExtS e, ExtS (push (incl (Tsub S T)) d'), ExtS δ, ?_, ?_, ?_, ?_⟩
  · rw [← ExtS_ΦS hZ, ← hab, map_add, map_add, ExtS_bd]; abel
  · intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    exact ⟨continuous_extCuS c', extCuS_mem c'⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨c'', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc')
    exact ⟨continuous_extCuS _, fun x => ⟨(c'' (clampI x)).1.2, (c'' (clampI x)).2⟩⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨j, hj⟩ := mem_Dg_iff.1 hδ c' hc'
    refine ⟨continuous_extCuS c', extCuS_mem c', j, fun x t => ?_⟩
    simp only [extCuS]
    have : clampI (Function.update x j t) =
        Function.update (clampI x) j (clampI (fun _ => t) j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [clampI]
      · simp [clampI, hi]
    rw [this, hj]

end SemialgMoments.ArithVar.VarN.RayTop.Sing
