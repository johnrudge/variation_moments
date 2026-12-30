module

public import SemialgMoments.Families.CHFib

/-!
# From concrete cubical chains to the cubical homology of the fibres

Concrete chains (`Chain q N`, maps `ℝ^q → ℂ^N` meaningful on `[0, 1]^q`) and abstract chains of the
fibre (`CubHom.Ch q ↥(F s)`, continuous maps `I^q → F_s`) are compared by

* `Φ`: restriction of cubes continuous on `[0,1]^q` with values in `F_s`; it commutes with the
  boundary (`Φ_bdry`) and sends relative cycles to relative cycles (`Φ_relCyc`);
* `Ext`: extension by clamping to `[0,1]^q`; it commutes with the boundary (`Ext_bd`), and
  `Ext (Φ Z) = cl Z` is `Z` precomposed with the clamp (`Ext_Φ`).

**`bridge_rel`**: if `Φ Z` is a relative boundary of `(F_s, D ∩ F_s)`, then
`cl Z = ∂ e + d + δ` with continuous cubes, `e` in `F_s`, `d` in `D ∩ F_s`, `δ` degenerate.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum CubHom

variable {𝔇 : CubeDatum} {s : ℂ} {q : ℕ}

/-! ## Clamping -/

/-- The clamp of a point to the unit cube, as a point of `I^q`. -/
def clampI (x : Fin q → ℝ) : Fin q → I := fun i => Set.projIcc 0 1 zero_le_one (x i)

/-- The clamp, as a point of `ℝ^q`. -/
def clampR (x : Fin q → ℝ) : Fin q → ℝ := fun i => (clampI x i : ℝ)

theorem continuous_clampI : Continuous (clampI (q := q)) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

theorem continuous_clampR : Continuous (clampR (q := q)) :=
  continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_clampI)

theorem coeI_mem_cube (x : Fin q → I) : (fun i => (x i : ℝ)) ∈ cube q :=
  ⟨fun i => (x i).2.1, fun i => (x i).2.2⟩

theorem clampR_mem_cube (x : Fin q → ℝ) : clampR x ∈ cube q := coeI_mem_cube _

theorem clampR_of_mem {x : Fin q → ℝ} (hx : x ∈ cube q) : clampR x = x := by
  funext i
  have hm : x i ∈ Icc (0 : ℝ) 1 := ⟨hx.1 i, hx.2 i⟩
  simp only [clampR, clampI]
  rw [Set.projIcc_of_mem zero_le_one hm]

theorem clampI_coe (x : Fin q → I) : clampI (fun i => (x i : ℝ)) = x := by
  funext i
  simp only [clampI]
  exact Set.projIcc_val zero_le_one (x i)

theorem coe_insertNth (i : Fin (q + 1)) (ε : I) (x : Fin q → I) :
    (fun m => ((Fin.insertNth i ε x : Fin (q + 1) → I) m : ℝ)) =
      Fin.insertNth i (ε : ℝ) (fun m => (x m : ℝ)) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m', rfl⟩
  · simp
  · simp

theorem clampI_insertNth (i : Fin (q + 1)) (ε : I) (x : Fin q → ℝ) :
    clampI (Fin.insertNth i (ε : ℝ) x) = Fin.insertNth i ε (clampI x) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m', rfl⟩
  · simp [clampI, Set.projIcc_val]
  · simp [clampI]

/-! ## Restriction and extension of cubes -/

/-- A concrete cube continuous on `[0,1]^q` with values in `F_s` there. -/
def GoodC (𝔇 : CubeDatum) (s : ℂ) (c : Cub q 𝔇.N) : Prop :=
  ContinuousOn c (cube q) ∧ ∀ x ∈ cube q, c x ∈ 𝔇.F s

/-- Restriction of a good cube. -/
def resCu (c : Cub q 𝔇.N) (h : GoodC 𝔇 s c) : Cu q ↥(𝔇.F s) :=
  ⟨fun x => ⟨c fun i => (x i : ℝ), h.2 _ (coeI_mem_cube x)⟩,
    (h.1.comp_continuous (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
      coeI_mem_cube).subtype_mk _⟩

/-- Extension of an abstract cube by clamping. -/
def extCu (c : Cu q ↥(𝔇.F s)) : Cub q 𝔇.N := fun x => (c (clampI x)).1

theorem continuous_extCu (c : Cu q ↥(𝔇.F s)) : Continuous (extCu c) :=
  continuous_subtype_val.comp (c.continuous.comp continuous_clampI)

theorem extCu_mem (c : Cu q ↥(𝔇.F s)) (x : Fin q → ℝ) : extCu c x ∈ 𝔇.F s := (c (clampI x)).2

theorem extCu_resCu (c : Cub q 𝔇.N) (h : GoodC 𝔇 s c) : extCu (resCu c h) = c ∘ clampR := rfl

theorem goodC_face {c : Cub (q + 1) 𝔇.N} (h : GoodC 𝔇 s c) (i : Fin (q + 1)) (b : Bool) :
    GoodC 𝔇 s (face i (TrivChains.ev b) c) :=
  ⟨continuousOn_face h.1 i (TrivChains.ev_mem b),
    fun x hx => h.2 _ (TrivChains.insertNth_mem_cube i (TrivChains.ev_mem b) hx)⟩

theorem evI (b : Bool) : ((CubHom.ev b : I) : ℝ) = TrivChains.ev b := by
  cases b <;> simp [CubHom.ev, TrivChains.ev]

theorem resCu_face {c : Cub (q + 1) 𝔇.N} (h : GoodC 𝔇 s c) (i : Fin (q + 1)) (b : Bool) :
    resCu (face i (TrivChains.ev b) c) (goodC_face h i b) = fc i (CubHom.ev b) (resCu c h) := by
  ext x
  simp only [resCu, ContinuousMap.coe_mk, fc_apply, face]
  rw [coe_insertNth, evI]

theorem extCu_fc (c : Cu (q + 1) ↥(𝔇.F s)) (i : Fin (q + 1)) (b : Bool) :
    extCu (fc i (CubHom.ev b) c) = face i (TrivChains.ev b) (extCu c) := by
  funext x
  simp only [extCu, fc_apply, face]
  rw [← evI, clampI_insertNth]

/-! ## The comparison maps -/

/-- Restriction of one cube, or `0`. -/
def resQ (𝔇 : CubeDatum) (s : ℂ) (c : Cub q 𝔇.N) : Ch q ↥(𝔇.F s) :=
  if h : GoodC 𝔇 s c then Finsupp.single (resCu c h) 1 else 0

variable (𝔇 s) in
/-- **Restriction of chains.** -/
def Φ : Chain q 𝔇.N →+ Ch q ↥(𝔇.F s) :=
  Finsupp.liftAddHom fun c => zmultiplesHom _ (resQ 𝔇 s c)

theorem Φ_single (c : Cub q 𝔇.N) (n : ℤ) : Φ 𝔇 s (Finsupp.single c n) = n • resQ 𝔇 s c := by
  simp [Φ]

/-- **Extension of chains.** -/
def Ext : Ch q ↥(𝔇.F s) →+ Chain q 𝔇.N := Finsupp.mapDomain.addMonoidHom extCu

theorem Ext_single (c : Cu q ↥(𝔇.F s)) (n : ℤ) : Ext (Finsupp.single c n) = Finsupp.single (extCu c) n := by
  simp [Ext]

/-- Precomposition with the clamp. -/
def cl : Chain q 𝔇.N →+ Chain q 𝔇.N := Finsupp.mapDomain.addMonoidHom fun c => c ∘ clampR

theorem cl_single (c : Cub q 𝔇.N) (n : ℤ) : cl (Finsupp.single c n) = Finsupp.single (c ∘ clampR) n := by
  simp [cl]

/-- All cubes are good. -/
def AllGoodC (𝔇 : CubeDatum) (s : ℂ) (Z : Chain q 𝔇.N) : Prop := ∀ c ∈ Z.support, GoodC 𝔇 s c

theorem resQ_face {c : Cub (q + 1) 𝔇.N} (h : GoodC 𝔇 s c) (i : Fin (q + 1)) (b : Bool) :
    resQ 𝔇 s (face i (TrivChains.ev b) c) = Finsupp.single (fc i (CubHom.ev b) (resCu c h)) 1 := by
  rw [resQ, dite_eq_left (goodC_face h i b), resCu_face]

theorem Φ_bdryCube {c : Cub (q + 1) 𝔇.N} (h : GoodC 𝔇 s c) :
    Φ 𝔇 s (bdryCube c) = bdryCu (resCu c h) := by
  simp only [bdryCube, bdryCu, map_sum, map_zsmul, map_sub, Φ_single, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 := resQ_face h i false
  have e1 := resQ_face h i true
  simp only [TrivChains.ev, CubHom.ev, Bool.false_eq_true, ite_false, ite_true] at e0 e1
  rw [e0, e1]

theorem sum_single_support {M : Type*} [AddCommMonoid M] (f : Cub q 𝔇.N →₀ ℤ)
    (F : (Cub q 𝔇.N →₀ ℤ) →+ M) : F f = ∑ c ∈ f.support, F (Finsupp.single c (f c)) := by
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum]

theorem Φ_bdry {Z : Chain (q + 1) 𝔇.N} (hZ : AllGoodC 𝔇 s Z) : Φ 𝔇 s (bdry Z) = bd (Φ 𝔇 s Z) := by
  rw [show Φ 𝔇 s (bdry Z) = ((Φ 𝔇 s).comp bdry) Z from rfl,
    show bd (Φ 𝔇 s Z) = ((bd.toAddMonoidHom).comp (Φ 𝔇 s)) Z from rfl,
    sum_single_support Z, sum_single_support Z]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [ TrivChains.bdry_single', map_zsmul, Φ_bdryCube (hZ c hc),
    Φ_single, resQ, dite_eq_left (hZ c hc), map_zsmul, bd_single, one_smul]

theorem Ext_bd (w : Ch (q + 1) ↥(𝔇.F s)) : Ext (bd w) = bdry (Ext w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single c r =>
    rw [bd_single, map_zsmul, Ext_single, TrivChains.bdry_single', bdryCu, bdryCube]
    simp only [map_sum, map_zsmul, map_sub, Ext_single]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := extCu_fc c i false
    have h1 := extCu_fc c i true
    simp only [TrivChains.ev, CubHom.ev, Bool.false_eq_true, ite_false, ite_true] at h0 h1
    rw [h0, h1]

theorem Ext_Φ {Z : Chain q 𝔇.N} (hZ : AllGoodC 𝔇 s Z) : Ext (Φ 𝔇 s Z) = cl Z := by
  rw [show Ext (Φ 𝔇 s Z) = (Ext.comp (Φ 𝔇 s)) Z from rfl, sum_single_support Z,
    sum_single_support Z cl]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [AddMonoidHom.comp_apply, Φ_single, resQ, dite_eq_left (hZ c hc), map_zsmul, Ext_single,
    extCu_resCu, cl_single, Finsupp.smul_single_one]

/-! ## Relative cycles and boundaries -/

/-- The boundary cubes lie in `D ∩ F_s` (and are continuous on the cube). -/
theorem Φ_relCyc {Z : Chain (q + 1) 𝔇.N} (hZ : AllGoodC 𝔇 s Z)
    (hb : ∀ c ∈ (bdry Z).support, ContinuousOn c (cube q) ∧ ∀ x ∈ cube q, c x ∈ 𝔇.D ∩ 𝔇.F s) :
    Φ 𝔇 s Z ∈ relCyc ↥(𝔇.F s) (DF 𝔇 s) (q + 1) := by
  show bd (Φ 𝔇 s Z) ∈ chA (DF 𝔇 s) q ⊔ Dg q ↥(𝔇.F s)
  rw [← Φ_bdry hZ, sum_single_support (bdry Z) (Φ 𝔇 s)]
  refine Submodule.mem_sup_left (Submodule.sum_mem _ fun c hc => ?_)
  have hg : GoodC 𝔇 s c := ⟨(hb c hc).1, fun x hx => ((hb c hc).2 x hx).2⟩
  rw [Φ_single, resQ, dite_eq_left hg]
  refine Submodule.smul_mem _ _ ⟨Finsupp.single ⟨fun x => ⟨resCu c hg x, ((hb c hc).2 _
    (coeI_mem_cube x)).1⟩, (resCu c hg).continuous.subtype_mk _⟩ 1, ?_⟩
  rw [push_single]
  rfl

/-- **From a relative boundary to a concrete relation.** -/
theorem bridge_rel {Z : Chain q 𝔇.N} (hZ : AllGoodC 𝔇 s Z)
    (h : Φ 𝔇 s Z ∈ relBnd (DF 𝔇 s) q) :
    ∃ (e : Chain (q + 1) 𝔇.N) (d δ : Chain q 𝔇.N), cl Z = bdry e + d + δ ∧
      (∀ c ∈ e.support, Continuous c ∧ ∀ x, c x ∈ 𝔇.F s) ∧
      (∀ c ∈ d.support, Continuous c ∧ ∀ x, c x ∈ 𝔇.D ∩ 𝔇.F s) ∧
      (∀ c ∈ δ.support, Continuous c ∧ (∀ x, c x ∈ 𝔇.F s) ∧ Degen c) := by
  obtain ⟨b, hb, a, ⟨d', rfl⟩, hab⟩ := Submodule.mem_sup.1 h
  obtain ⟨_, ⟨e, rfl⟩, δ, hδ, rfl⟩ := Submodule.mem_sup.1 hb
  refine ⟨Ext e, Ext (push (incl (DF 𝔇 s)) d'), Ext δ, ?_, ?_, ?_, ?_⟩
  · rw [← Ext_Φ hZ, ← hab, map_add, map_add, Ext_bd]; abel
  · intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    exact ⟨continuous_extCu c', extCu_mem c'⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨c'', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc')
    exact ⟨continuous_extCu _, fun x => ⟨(c'' (clampI x)).2, (c'' (clampI x)).1.2⟩⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨j, hj⟩ := mem_Dg_iff.1 hδ c' hc'
    refine ⟨continuous_extCu c', extCu_mem c', j, fun x t => ?_⟩
    simp only [extCu]
    have : clampI (Function.update x j t) = Function.update (clampI x) j (clampI (fun _ => t) j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [clampI]
      · simp [clampI, hi]
    rw [this, hj]

end SemialgMoments.ArithVar.VarN.RayTop
