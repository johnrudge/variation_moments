module

public import SemialgMoments.Families.DiffOps

/-!
# Invariant subspaces and their operators (Lemma operators, Lemma descent)

A group `Γ` acts on the differential field `F` by differential automorphisms which fix `k` and
`ι(K)`, and whose fixed field is `ι(K)`. Let `V ⊆ F` be a finite dimensional invariant subspace.

* `exists_LU`, `LU`: every invariant `U ⊆ V` is the kernel of a unique monic operator `L_U` of
  order `dim U` with coefficients in `K` (Lemma operators (1)).
* `le_iff_dvd`: `U ⊆ U'` iff `L_{U'} = Q ∘ L_U` (Lemma operators (2)).
* `factor_LU`: a monic right factor of `L_V` is `L_U` for `U = ker R` (Lemma operators (3)).
* `descent_rad`: if an automorphism `τ` of `K` commuting with the derivation fixes `L_V`, it fixes
  `L_{rad V}` (the lattice part of Lemma descent).
-/

@[expose] public section
noncomputable section

open Polynomial Finset
open scoped Classical

namespace SemialgMoments.DiffWr

variable {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k F]
variable {D : DF k F} {E : DK K} {ι : K →+* F}
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]

/-- The hypotheses on the action. -/
structure ActHyp (D : DF k F) (E : DK K) (ι : K →+* F) (Γ : Type*) [Group Γ]
    [MulSemiringAction Γ F] : Prop where
  hι : ∀ a, ι (E.δ a) = D.δ (ι a)
  δ_comm : ∀ (g : Γ) x, g • D.δ x = D.δ (g • x)
  fix_k : ∀ (g : Γ) (c : k), g • algebraMap k F c = algebraMap k F c
  fix_K : ∀ (g : Γ) (a : K), g • ι a = ι a
  fixed : ∀ x : F, (∀ g : Γ, g • x = x) → x ∈ Set.range ι

variable (H : ActHyp D E ι Γ)
include H

theorem smul_opApp (g : Γ) (P : K[X]) (y : F) : g • opApp D ι P y = opApp D ι P (g • y) := by
  have hit : ∀ n x, g • D.δ^[n] x = D.δ^[n] (g • x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.δ_comm, ih]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [opApp_add_left, opApp_add_left, smul_add, hp, hq]
  | monomial n a => rw [opApp_monomial, opApp_monomial, smul_mul', H.fix_K, hit]

/-- Invariant subspaces of `V`. -/
def Inv (V U : Submodule k F) : Prop := U ≤ V ∧ ∀ (g : Γ), ∀ x ∈ U, g • x ∈ U

omit H in
theorem inv_V {V : Submodule k F} (hV : ∀ (g : Γ), ∀ x ∈ V, g • x ∈ V) : Inv (Γ := Γ) V V :=
  ⟨le_rfl, hV⟩

omit H in
theorem opApp_eq_app' {P : K[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d) (y : F) :
    opApp D ι P y = app D (fun i : Fin d => ι (P.coeff i)) y := by
  subst hd; exact (app_eq_opApp hP y).symm

/-- **Lemma operators (1).** -/
theorem exists_LU {U : Submodule k F} [FiniteDimensional k U]
    (hU : ∀ (g : Γ), ∀ x ∈ U, g • x ∈ U) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = Module.finrank k U ∧ kerOp D ι P = U ∧
      ∀ P' : K[X], P'.Monic → P'.natDegree = Module.finrank k U → U ≤ kerOp D ι P' → P' = P := by
  set d := Module.finrank k U
  set b := Module.finBasis k U
  set u : Fin d → F := fun i => (b i : F)
  have hu : LinearIndependent k u := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hspan : Submodule.span k (Set.range u) = U := by
    have := congrArg (Submodule.map U.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this
  obtain ⟨c, hc, huniq⟩ := exists_unique_monic D u hu
  have hcfix : ∀ i, ∃ a : K, ι a = c i := by
    intro i
    apply H.fixed
    intro g
    have h := monic_fixed D u hu c hc (MulSemiringAction.toRingEquiv _ F g) (fun x => H.δ_comm g x)
      (fun a => H.fix_k g a) (fun j => by rw [hspan]; exact hU g _ (b j).2)
    exact congrFun h i
  choose a ha using hcfix
  set P : K[X] := X ^ d + ∑ i : Fin d, C (a i) * X ^ (i : ℕ) with hP
  have hdeg : (∑ i : Fin d, C (a i) * X ^ (i : ℕ)).degree < (X ^ d : K[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.2)
  have hmon : P.Monic := (monic_X_pow d).add_of_left hdeg
  have hnd : P.natDegree = d := by
    rw [hP, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hcoeff : ∀ i : Fin d, P.coeff i = a i := by
    intro i
    rw [hP, coeff_add, coeff_X_pow, ite_eq_right (by have := i.2; omega), zero_add, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hji
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro h; exact hji (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ i) h
  have happ : ∀ y, opApp D ι P y = app D c y := by
    intro y
    rw [opApp_eq_app' hmon hnd]
    congr 1
    funext i
    rw [hcoeff i, ha]
  have hker : kerOp D ι P = U := by
    rw [← hspan, ← ker_monic D u hu c hc]
    ext y; exact Iff.of_eq (congrArg (· = 0) (happ y))
  refine ⟨P, hmon, hnd, hker, fun P' hP' hnd' hle => ?_⟩
  -- uniqueness
  set c' : Fin d → F := fun i => ι (P'.coeff i)
  have happ' : ∀ y, app D c' y = opApp D ι P' y := fun y => (opApp_eq_app' hP' hnd' y).symm
  have hc' : c' = c := huniq c' fun j => by rw [happ']; exact hle (b j).2
  ext n
  rcases lt_trichotomy n d with hn | hn | hn
  · have h1 := congrFun hc' ⟨n, hn⟩
    simp only [c'] at h1
    rw [show P.coeff n = a ⟨n, hn⟩ from hcoeff ⟨n, hn⟩]
    exact ι.injective (h1.trans (ha _).symm)
  · subst hn
    have e1 : P'.coeff d = 1 := by rw [← hnd']; exact hP'.coeff_natDegree
    have e2 : P.coeff d = 1 := by rw [← hnd]; exact hmon.coeff_natDegree
    rw [e1, e2]
  · rw [coeff_eq_zero_of_natDegree_lt (hnd'.symm ▸ hn), coeff_eq_zero_of_natDegree_lt (hnd.symm ▸ hn)]

variable {V : Submodule k F} [FiniteDimensional k V]

omit H in
theorem fd_of_inv {U : Submodule k F} (hU : Inv (Γ := Γ) V U) : FiniteDimensional k U :=
  Submodule.finiteDimensional_of_le hU.1

/-- The operator `L_U`. -/
def LU (U : Submodule k F) (hU : Inv (Γ := Γ) V U) : K[X] :=
  have := fd_of_inv hU
  Classical.choose (exists_LU H hU.2)

theorem LU_spec (U : Submodule k F) (hU : Inv (Γ := Γ) V U) :
    have := fd_of_inv hU
    (LU H U hU).Monic ∧ (LU H U hU).natDegree = Module.finrank k U ∧ kerOp D ι (LU H U hU) = U ∧
      ∀ P' : K[X], P'.Monic → P'.natDegree = Module.finrank k U → U ≤ kerOp D ι P' →
        P' = LU H U hU := by
  have := fd_of_inv hU
  exact Classical.choose_spec (exists_LU H hU.2)

theorem LU_monic (U) (hU : Inv (Γ := Γ) V U) : (LU H U hU).Monic := (LU_spec H U hU).1

theorem LU_ker (U) (hU : Inv (Γ := Γ) V U) : kerOp D ι (LU H U hU) = U := (LU_spec H U hU).2.2.1

theorem LU_natDegree (U) (hU : Inv (Γ := Γ) V U) :
    (LU H U hU).natDegree = Module.finrank k U := (LU_spec H U hU).2.1

/-- **Lemma operators (2).** -/
theorem le_iff_dvd {U U' : Submodule k F} (hU : Inv (Γ := Γ) V U) (hU' : Inv (Γ := Γ) V U') :
    U ≤ U' ↔ ∃ Q, LU H U' hU' = comp E Q (LU H U hU) := by
  have := fd_of_inv hU
  constructor
  · intro hle
    obtain ⟨Q, L', hQ, hL'⟩ := divR (E := E) (LU_monic H U hU) (LU H U' hU')
    refine ⟨Q, ?_⟩
    suffices hL'0 : L' = 0 by rw [hQ, hL'0, add_zero]
    by_contra hne
    have hkill : U ≤ kerOp D ι L' := by
      intro y hy
      have h1 : opApp D ι (LU H U' hU') y = 0 := by
        have : y ∈ kerOp D ι (LU H U' hU') := by rw [LU_ker]; exact hle hy
        exact this
      have h2 : opApp D ι (LU H U hU) y = 0 := by
        have : y ∈ kerOp D ι (LU H U hU) := by rw [LU_ker]; exact hy
        exact this
      show opApp D ι L' y = 0
      rw [hQ, opApp_add_left, opApp_comp H.hι, h2, opApp_zero, zero_add] at h1
      exact h1
    have h3 := finrank_le_of_le_kerOp (D := D) (ι := ι) hne U hkill
    have h4 : L'.natDegree < (LU H U hU).natDegree := by
      have := (LU_monic H U hU).ne_zero
      exact natDegree_lt_natDegree hne hL'
    rw [LU_natDegree] at h4
    omega
  · rintro ⟨Q, hQ⟩
    rw [← LU_ker H U hU, ← LU_ker H U' hU', hQ]
    exact kerOp_comp_le H.hι Q _

/-- **Lemma operators (3).** -/
theorem factor_LU (hV : Inv (Γ := Γ) V V) {R Q : K[X]} (hR : R.Monic)
    (hQ : LU H V hV = comp E Q R) :
    ∃ hU : Inv (Γ := Γ) V (kerOp D ι R), LU H (kerOp D ι R) hU = R := by
  have hsub : kerOp D ι R ≤ V := by
    rw [← LU_ker H V hV, hQ]; exact kerOp_comp_le H.hι Q R
  have hinv : ∀ (g : Γ), ∀ x ∈ kerOp D ι R, g • x ∈ kerOp D ι R := by
    intro g x hx
    show opApp D ι R (g • x) = 0
    rw [← smul_opApp H, show opApp D ι R x = 0 from hx, smul_zero]
  have hU : Inv (Γ := Γ) V (kerOp D ι R) := ⟨hsub, hinv⟩
  refine ⟨hU, ?_⟩
  have : FiniteDimensional k (kerOp D ι (LU H V hV)) := by rw [LU_ker]; infer_instance
  have hdim : Module.finrank k (kerOp D ι (LU H V hV)) = (LU H V hV).natDegree := by
    rw [LU_ker, LU_natDegree]
  have hfr := finrank_ker_factor (E := E) H.hι (LU_monic H V hV) hR hQ hdim
  exact ((LU_spec H _ hU).2.2.2 R hR hfr.symm le_rfl).symm

theorem LU_congr {U U' : Submodule k F} (h : U = U') (hU : Inv (Γ := Γ) V U)
    (hU' : Inv (Γ := Γ) V U') : LU H U hU = LU H U' hU' := by
  subst h; rfl

/-! ### The lattice part of Lemma descent -/

omit H in
theorem commutes_symm {τ : K ≃+* K} (hτ : Commutes E τ) : Commutes E τ.symm := by
  intro a
  apply τ.injective
  rw [RingEquiv.apply_symm_apply, hτ, RingEquiv.apply_symm_apply]

section Tr

variable (hV : Inv (Γ := Γ) V V)

/-- The transform of an invariant subspace under `τ`. -/
def tr (τ : K ≃+* K) (U : Submodule k F) (hU : Inv (Γ := Γ) V U) : Submodule k F :=
  kerOp D ι ((LU H U hU).map (τ : K →+* K))

theorem tr_congr (τ : K ≃+* K) {U U' : Submodule k F} (h : U = U') (hU : Inv (Γ := Γ) V U)
    (hU' : Inv (Γ := Γ) V U') : tr H τ U hU = tr H τ U' hU' := by
  subst h; rfl

theorem tr_spec {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) (U : Submodule k F)
    (hU : Inv (Γ := Γ) V U) :
    ∃ hT : Inv (Γ := Γ) V (tr H τ U hU), LU H (tr H τ U hU) hT = (LU H U hU).map (τ : K →+* K) := by
  obtain ⟨Q, hQ⟩ := (le_iff_dvd H hU hV).1 hU.1
  have h1 := congrArg (Polynomial.map (τ : K →+* K)) hQ
  rw [hfix, map_comp hτ] at h1
  exact factor_LU H hV ((LU_monic H U hU).map _) h1

theorem tr_mono {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) {U U' : Submodule k F}
    (hU : Inv (Γ := Γ) V U) (hU' : Inv (Γ := Γ) V U') (hle : U ≤ U') :
    tr H τ U hU ≤ tr H τ U' hU' := by
  obtain ⟨hT, hLT⟩ := tr_spec H hV hτ hfix U hU
  obtain ⟨hT', hLT'⟩ := tr_spec H hV hτ hfix U' hU'
  obtain ⟨Q, hQ⟩ := (le_iff_dvd H hU hU').1 hle
  refine (le_iff_dvd H hT hT').2 ⟨Q.map (τ : K →+* K), ?_⟩
  rw [hLT, hLT', hQ, map_comp hτ]

theorem fix_symm {τ : K ≃+* K} (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) :
    (LU H V hV).map (τ.symm : K →+* K) = LU H V hV := by
  conv_lhs => rw [← hfix]
  rw [Polynomial.map_map]
  convert Polynomial.map_id
  ext a; simp

theorem tr_symm_tr {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) (U : Submodule k F)
    (hU : Inv (Γ := Γ) V U) (hT : Inv (Γ := Γ) V (tr H τ U hU)) :
    tr H τ.symm (tr H τ U hU) hT = U := by
  obtain ⟨hT₀, hLT⟩ := tr_spec H hV hτ hfix U hU
  show kerOp D ι ((LU H (tr H τ U hU) hT).map (τ.symm : K →+* K)) = U
  rw [LU_congr H rfl hT hT₀, hLT, Polynomial.map_map]
  have : ((τ.symm : K →+* K).comp (τ : K →+* K)) = RingHom.id K := by ext a; simp
  rw [this, Polynomial.map_id, LU_ker]

theorem tr_V {τ : K ≃+* K} (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) :
    tr H τ V hV = V := by
  unfold tr; rw [hfix, LU_ker]

/-- Maximal invariant proper subspaces. -/
def IsMaxInv (V M : Submodule k F) : Prop :=
  Inv (Γ := Γ) V M ∧ M ≠ V ∧ ∀ U, Inv (Γ := Γ) V U → M ≤ U → U = M ∨ U = V

/-- The radical: the intersection of the maximal invariant proper subspaces. -/
def rad (V : Submodule k F) : Submodule k F := V ⊓ sInf {M | IsMaxInv (Γ := Γ) V M}

omit H [FiniteDimensional k V] in
theorem rad_inv (hV : Inv (Γ := Γ) V V) : Inv (Γ := Γ) V (rad (Γ := Γ) V) := by
  refine ⟨inf_le_left, fun g x hx => ?_⟩
  rw [rad, Submodule.mem_inf, Submodule.mem_sInf] at hx ⊢
  refine ⟨hV.2 g x hx.1, fun M hM => hM.1.2 g x (hx.2 M hM)⟩

omit H [FiniteDimensional k V] in
theorem le_rad_iff {U : Submodule k F} (hU : U ≤ V) :
    U ≤ rad (Γ := Γ) V ↔ ∀ M, IsMaxInv (Γ := Γ) V M → U ≤ M := by
  constructor
  · intro h M hM x hx
    have := h hx
    rw [rad, Submodule.mem_inf, Submodule.mem_sInf] at this
    exact this.2 M hM
  · intro h x hx
    rw [rad, Submodule.mem_inf, Submodule.mem_sInf]
    exact ⟨hU hx, fun M hM => h M hM hx⟩

theorem tr_isMax {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) {M : Submodule k F}
    (hM : IsMaxInv (Γ := Γ) V M) : IsMaxInv (Γ := Γ) V (tr H τ M hM.1) := by
  obtain ⟨hT, -⟩ := tr_spec H hV hτ hfix M hM.1
  have hτ' := commutes_symm hτ
  have hfix' := fix_symm H hV hfix
  refine ⟨hT, fun heq => ?_, fun U hU hle => ?_⟩
  · apply hM.2.1
    rw [← tr_symm_tr H hV hτ hfix M hM.1 hT]
    have : tr H τ.symm (tr H τ M hM.1) hT = tr H τ.symm V hV := tr_congr H τ.symm heq hT hV
    rw [this, tr_V H hV hfix']
  · obtain ⟨hS, -⟩ := tr_spec H hV hτ' hfix' U hU
    have h1 : M ≤ tr H τ.symm U hU := by
      have := tr_mono H hV hτ' hfix' hT hU hle
      rwa [tr_symm_tr H hV hτ hfix M hM.1 hT] at this
    have hback : tr H τ (tr H τ.symm U hU) hS = U := by
      have := tr_symm_tr H hV hτ' hfix' U hU hS
      simpa using this
    rcases hM.2.2 _ hS h1 with h2 | h2
    · left
      rw [← hback]; exact tr_congr H τ h2 hS hM.1
    · right
      rw [← hback]
      have : tr H τ (tr H τ.symm U hU) hS = tr H τ V hV := tr_congr H τ h2 hS hV
      rw [this, tr_V H hV hfix]

theorem tr_rad_le {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) :
    tr H τ (rad (Γ := Γ) V) (rad_inv hV) ≤ rad (Γ := Γ) V := by
  obtain ⟨hT, -⟩ := tr_spec H hV hτ hfix _ (rad_inv hV)
  have hτ' := commutes_symm hτ
  have hfix' := fix_symm H hV hfix
  rw [le_rad_iff hT.1]
  intro M hM
  have hSmax := tr_isMax H hV hτ' hfix' hM
  have h1 : rad (Γ := Γ) V ≤ tr H τ.symm M hM.1 := ((le_rad_iff (rad_inv hV).1).1 le_rfl) _ hSmax
  have h2 := tr_mono H hV hτ hfix (rad_inv hV) hSmax.1 h1
  have hback : tr H τ (tr H τ.symm M hM.1) hSmax.1 = M := by
    have := tr_symm_tr H hV hτ' hfix' M hM.1 hSmax.1
    simpa using this
  rwa [hback] at h2

/-- **Lemma descent, lattice part**: `τ(L_V) = L_V` implies `τ(L_{rad V}) = L_{rad V}`. -/
theorem descent_rad {τ : K ≃+* K} (hτ : Commutes E τ)
    (hfix : (LU H V hV).map (τ : K →+* K) = LU H V hV) :
    (LU H (rad (Γ := Γ) V) (rad_inv hV)).map (τ : K →+* K) = LU H (rad (Γ := Γ) V) (rad_inv hV) := by
  have hτ' := commutes_symm hτ
  have hfix' := fix_symm H hV hfix
  obtain ⟨hT, hLT⟩ := tr_spec H hV hτ hfix _ (rad_inv hV)
  have hle := tr_rad_le H hV hτ hfix
  have hge : rad (Γ := Γ) V ≤ tr H τ (rad (Γ := Γ) V) (rad_inv hV) := by
    obtain ⟨hS, -⟩ := tr_spec H hV hτ' hfix' _ (rad_inv hV)
    have h1 := tr_rad_le H hV hτ' hfix'
    have h2 := tr_mono H hV hτ hfix hS (rad_inv hV) h1
    have hback : tr H τ (tr H τ.symm (rad (Γ := Γ) V) (rad_inv hV)) hS = rad (Γ := Γ) V := by
      have := tr_symm_tr H hV hτ' hfix' _ (rad_inv hV) hS
      simpa using this
    rwa [hback] at h2
  rw [← hLT]
  exact LU_congr H (le_antisymm hle hge) hT (rad_inv hV)

end Tr

end SemialgMoments.DiffWr
