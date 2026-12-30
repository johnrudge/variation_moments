module

public import SemialgMoments.Families.SingRel

/-!
# Period functionals in every degree

`P_wd0`: the well-definedness of `SingWell3` in degree `0` (smoothing moves points along
segments, and a segment is a smooth `1`-chain). With `P_wd` this gives the pairing
`pairSG : H_q(S, D ∩ S; ℤ) → M` in every degree `q`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {𝔇 : CubeDatum} {S V : Set (Fin 𝔇.N → ℂ)} {M : Type*} [AddCommGroup M]

theorem bern_zero {N : ℕ} (n : ℕ) (c : Cub 0 N) : bern n c = c := by
  funext x
  simp only [bern, Fintype.sum_unique, W, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  exact congrArg c (Subsingleton.elim _ _)

/-- **A segment does not change a period in degree `0`.** -/
theorem P0_seg (P : PerFun 𝔇 S 0 M) (R : PRetr 𝔇 S V) {y₁ y₂ : Fin 𝔇.N → ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y₁ + t • y₂ ∈ V) :
    P.P (Finsupp.single (fun _ => R.π y₁) 1) = P.P (Finsupp.single (fun _ => R.π y₂) 1) := by
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun t _ => R.π ((1 - t) • y₁ + t • y₂) with hH
  set c₀ : Cub 0 𝔇.N := fun _ => y₁ with hc₀
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (prismCube H c₀) := by
    show ContDiff ℝ (⊤ : ℕ∞) fun v : Fin 1 → ℝ => R.π ((1 - v 0) • y₁ + v 0 • y₂)
    exact R.smooth.comp (((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).smul contDiff_const).add
      ((contDiff_apply ℝ ℝ 0).smul contDiff_const))
  have hS : SuppIn (prism H (Finsupp.single c₀ 1)) S := by
    intro c hc
    rw [prism_single] at hc
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
    exact ⟨hsm, fun v hv => R.mem _ (hseg _ (zero_mem_Icc_of_cube hv))⟩
  have h := P.bdry0 _ hS
  rw [bdry_prism_zero, push_single, push_single, map_sub, sub_eq_zero] at h
  convert h using 3 <;> funext x <;> simp [hH, hc₀]

namespace SmPar

variable {R : PRetr 𝔇 S V} (A : SmPar R)

/-- **Smoothing does not change periods in degree `0`.** -/
theorem P_Tn0 (P : PerFun 𝔇 S 0 M) (k n : ℕ) {W : Chain 0 𝔇.N} (hW : SuppIn W S)
    (hWK : SuppInC W A.K) : P.P W = P.P (A.Tn k n W) := by
  classical
  have hKV : ∀ y ∈ A.K, y ∈ V := fun y hy => A.hV (self_subset_cthickening _ hy)
  rw [A.Tn_eq_mapDomain, ← P.sd_iter k hW]
  have hXK := suppInC_Sd_iter k hWK
  set X := Sd^[k] W with hX
  set g : Cub 0 𝔇.N → Cub 0 𝔇.N := fun c => R.π ∘ bern n (R.π ∘ (pinchV 𝔇 A.δ 1 ∘ c)) with hg
  have hmap : Finsupp.mapDomain g X = ∑ c ∈ X.support, Finsupp.single (g c) (X c) := by
    rw [Finsupp.mapDomain, Finsupp.sum]
  rw [hmap, map_sum, P_sum_single P.P X]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [show Finsupp.single (g c) (X c) = X c • Finsupp.single (g c) 1 by
    rw [Finsupp.smul_single_one], map_zsmul]
  congr 1
  have h0 : (0 : Fin 0 → ℝ) ∈ cube 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hyK : c 0 ∈ A.K := (hXK c hc).2 0 h0
  have hyS : c 0 ∈ S := A.hKS hyK
  have hc' : c = fun _ => R.π (c 0) := by
    funext x
    rw [R.id (c 0) (hKV _ hyK) hyS]
    exact congrArg c (Subsingleton.elim _ _)
  have hpV : pinchV 𝔇 A.δ 1 (c 0) ∈ V := A.pinV hyK ⟨zero_le_one, le_rfl⟩
  have hπV : R.π (pinchV 𝔇 A.δ 1 (c 0)) ∈ V :=
    A.hV (cthickening_mono (by linarith [A.hη]) _ (A.hπ _ hyK))
  have hgc : g c = fun _ => R.π (pinchV 𝔇 A.δ 1 (c 0)) := by
    funext x
    simp only [hg, Function.comp_apply, bern_zero]
    rw [show c x = c 0 from congrArg c (Subsingleton.elim _ _)]
    exact R.id _ hπV (R.mem _ hpV)
  rw [hgc]
  have hP := P0_seg P R (y₁ := c 0) (y₂ := pinchV 𝔇 A.δ 1 (c 0)) fun t ht => by
    rw [seg_eq_pinch]; exact A.pinV hyK ht
  rw [← hP]
  exact congrArg (fun c' => P.P (Finsupp.single c' 1)) hc'

end SmPar

/-- **Well-definedness in degree `0`.** -/
theorem P_wd0 (P : PerFun 𝔇 S 0 M) (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S)
    {W₁ W₂ : Chain 0 𝔇.N} (h₁ : SuppIn W₁ S) (h₂ : SuppIn W₂ S)
    (h : ΦS S W₁ - ΦS S W₂ ∈ relBnd (Tsub S 𝔇.D) 0) : P.P W₁ = P.P W₂ := by
  classical
  have hW₁C := suppInC_of_suppIn h₁
  have hW₂C := suppInC_of_suppIn h₂
  obtain ⟨E, dA, δE, hE, hdA, hδE, heq⟩ := relS_lift hW₁C hW₂C h
  have hδEC := dgC_suppInC hδE
  set K := chainImg E ∪ chainImg dA ∪ chainImg δE ∪ chainImg W₁ ∪ chainImg W₂ with hKdef
  have hKc : IsCompact K :=
    ((((isCompact_chainImg hE).union (isCompact_chainImg hdA)).union
      (isCompact_chainImg hδEC)).union (isCompact_chainImg hW₁C)).union (isCompact_chainImg hW₂C)
  have hKS : K ⊆ S :=
    union_subset (union_subset (union_subset (union_subset (chainImg_sub hE)
      ((chainImg_sub hdA).trans inter_subset_right)) (chainImg_sub hδEC)) (chainImg_sub hW₁C))
      (chainImg_sub hW₂C)
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR K hKc hKS
  obtain ⟨A, hAK⟩ := SmPar.exists R hKc hKS hKV
  have hsub : ∀ {r : ℕ} {X : Chain r 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)}, SuppInC X T →
      chainImg X ⊆ K → SuppInC X A.K := fun hX h => by rw [hAK]; exact suppInC_K hX h
  have hEK := hsub hE (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hdAK := hsub hdA (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hδEK := hsub hδEC (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hW₁K := hsub hW₁C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hW₂K := hsub hW₂C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  obtain ⟨k, hkA⟩ := A.exists_KGood (X := dA) fun c hc => (hdA c hc).1
  have gA := hkA k le_rfl
  obtain ⟨n1, hn1⟩ := A.exists_NGood k hEK
  obtain ⟨n2, hn2⟩ := A.exists_NGood k hdAK
  obtain ⟨n3, hn3⟩ := A.exists_NGood k hδEK
  set n := max (max n1 n2) n3 with hndef
  have m1 := hn1 n (by omega)
  have m2 := hn2 n (by omega)
  have m3 := hn3 n (by omega)
  have hn : 0 < n := m1.1
  have key : A.Tn k n (clS W₁) =
      A.Tn k n (bdry E) + A.Tn k n δE + A.Tn k n dA + A.Tn k n (clS W₂) := by
    rw [show clS W₁ = bdry E + δE + dA + clS W₂ by rw [← sub_eq_iff_eq_add, heq]; abel,
      A.Tn_add, A.Tn_add, A.Tn_add]
  rw [A.Tn_eq_of_nu k n hn (mapDomain_nu_clS W₁), A.Tn_eq_of_nu k n hn (mapDomain_nu_clS W₂),
    ← A.bdry_Tn k n hn] at key
  have e1 : P.P (bdry (A.Tn k n E)) = 0 := P.bdry0 _ (A.suppIn_Tn hEK m1)
  have e2 : P.P (A.Tn k n δE) = 0 :=
    P.degen0 _ (A.suppIn_Tn hδEK m3) (A.degen_Tn hδEK fun c hc => (hδE c hc).2)
  have e3 : P.P (A.Tn k n dA) = 0 :=
    P.face0 _ (A.suppIn_Tn_D hSY hdAK (fun c hc x hx => ((hdA c hc).2 x hx).1) gA m2)
  rw [A.P_Tn0 P k n h₁ hW₁K, A.P_Tn0 P k n h₂ hW₂K, key, map_add, map_add, map_add,
    e1, e2, e3, zero_add, zero_add, zero_add]

/-- **Well-definedness in every degree.** -/
theorem P_wdG {q : ℕ} (P : PerFun 𝔇 S q M) (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S)
    {W₁ W₂ : Chain q 𝔇.N} (h₁ : SmoothRelD 𝔇 q W₁ S) (h₂ : SmoothRelD 𝔇 q W₂ S)
    (h : ΦS S W₁ - ΦS S W₂ ∈ relBnd (Tsub S 𝔇.D) q) : P.P W₁ = P.P W₂ := by
  cases q with
  | zero => exact P_wd0 P hSY hR h₁ h₂ h
  | succ p => exact P_wd P hSY hR h₁ h₂ h

/-! ## The pairing in every degree -/

variable {q : ℕ} (P : PerFun 𝔇 S q M) (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S)

/-- The chosen smooth representative. -/
def repG (z : ZS S 𝔇.D q) : Chain q 𝔇.N := Classical.choose (surj_class hSY hR z.2)

theorem repG_spec (z : ZS S 𝔇.D q) : SmoothRelD 𝔇 q (repG hSY hR z) S ∧
    (z : Ch q ↥S) - ΦS S (repG hSY hR z) ∈ relBnd (Tsub S 𝔇.D) q :=
  Classical.choose_spec (surj_class hSY hR z.2)

theorem P_repG_eq (z : ZS S 𝔇.D q) {W : Chain q 𝔇.N} (hW : SmoothRelD 𝔇 q W S)
    (hzW : (z : Ch q ↥S) - ΦS S W ∈ relBnd (Tsub S 𝔇.D) q) :
    P.P (repG hSY hR z) = P.P W := by
  refine P_wdG P hSY hR (repG_spec hSY hR z).1 hW ?_
  have := Submodule.sub_mem _ hzW (repG_spec hSY hR z).2
  rwa [sub_sub_sub_cancel_left] at this

/-- The pairing on relative singular cycles. -/
def pairZG : ZS S 𝔇.D q →+ M where
  toFun z := P.P (repG hSY hR z)
  map_zero' := by
    rw [P_repG_eq P hSY hR 0 (SmoothRelD.zero _) (by simp), map_zero]
  map_add' z z' := by
    rw [P_repG_eq P hSY hR (z + z') ((repG_spec hSY hR z).1.add (repG_spec hSY hR z').1),
      map_add]
    have := Submodule.add_mem _ (repG_spec hSY hR z).2 (repG_spec hSY hR z').2
    rw [Submodule.coe_add, map_add]
    convert this using 1
    abel

/-- **The pairing on singular homology** `H_q(S, D ∩ S; ℤ)`, in every degree. -/
def pairSG : Hs S 𝔇.D q →ₗ[ℤ] M :=
  Submodule.liftQ _ (pairZG P hSY hR).toIntLinearMap (fun z hz => by
    rw [LinearMap.mem_ker]
    show P.P (repG hSY hR z) = 0
    rw [P_repG_eq P hSY hR z (SmoothRelD.zero _) (by simpa using hz), map_zero])

/-- **The pairing is computed by any smooth representative.** -/
theorem pairSG_cls {z : Ch q ↥S} (hz : z ∈ ZS S 𝔇.D q) {W : Chain q 𝔇.N}
    (hW : SmoothRelD 𝔇 q W S) (hzW : z - ΦS S W ∈ relBnd (Tsub S 𝔇.D) q) :
    pairSG P hSY hR (clsS 𝔇.D z hz) = P.P W :=
  P_repG_eq P hSY hR ⟨z, hz⟩ hW hzW

end SemialgMoments.ArithVar.VarN.RayTop.Sing
