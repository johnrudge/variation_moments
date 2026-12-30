module

public import SemialgMoments.Families.SingWell2

/-!
# Period functionals on singular homology

* `P_wd`: two smooth relative cycles of `(S, D ∩ S)` whose singular classes agree have the same
  period.
* `pairS`: hence every period functional `P` descends to a `ℤ`-linear map on the singular
  homology `H_{p+1}(S, D ∩ S; ℤ)`, with `pairS (cls z) = P W` for any smooth representative `W`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {𝔇 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)} {M : Type*} [AddCommGroup M]

theorem suppInC_K {r : ℕ} {X : Chain r 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (hX : SuppInC X T)
    {K : Set (Fin 𝔇.N → ℂ)} (h : chainImg X ⊆ K) : SuppInC X K :=
  fun c hc => ⟨(hX c hc).1, fun x hx => h (mem_chainImg hc hx)⟩

theorem suppInC_mono' {r : ℕ} {X : Chain r 𝔇.N} {T T' : Set (Fin 𝔇.N → ℂ)} (hX : SuppInC X T)
    (h : T ⊆ T') : SuppInC X T' := fun c hc => ⟨(hX c hc).1, fun x hx => h ((hX c hc).2 x hx)⟩

/-- **Well-definedness**: periods of smooth relative cycles only depend on singular classes. -/
theorem P_wd {p : ℕ} (P : PerFun 𝔇 S (p + 1) M) (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S)
    {W₁ W₂ : Chain (p + 1) 𝔇.N} (h₁ : SmoothRelD 𝔇 (p + 1) W₁ S)
    (h₂ : SmoothRelD 𝔇 (p + 1) W₂ S)
    (h : ΦS S W₁ - ΦS S W₂ ∈ relBnd (Tsub S 𝔇.D) (p + 1)) : P.P W₁ = P.P W₂ := by
  classical
  obtain ⟨hW₁, d₁, δ₁, hb₁, hd₁, hδ₁, hδd₁⟩ := h₁
  obtain ⟨hW₂, d₂, δ₂, hb₂, hd₂, hδ₂, hδd₂⟩ := h₂
  obtain ⟨b, hb, a, ⟨a₀, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
  obtain ⟨b₁, ⟨e, rfl⟩, δ, hδ, hb'⟩ := Submodule.mem_sup.1 hb
  set E := ExtS e with hEdef
  set dA := ExtS (push (incl (Tsub S 𝔇.D)) a₀) with hdAdef
  set δE := ExtS δ with hδEdef
  have hE : SuppInC E S := suppInC_ExtS e
  have hdA : SuppInC dA (𝔇.D ∩ S) := suppInC_ExtS_chA a₀
  have hδE : DgC S δE := dgC_ExtS hδ
  have hW₁C := suppInC_of_suppIn hW₁
  have hW₂C := suppInC_of_suppIn hW₂
  have hd₁C := suppInC_of_suppIn hd₁
  have hd₂C := suppInC_of_suppIn hd₂
  have hδ₁C := suppInC_of_suppIn hδ₁
  have hδ₂C := suppInC_of_suppIn hδ₂
  have hδEC := dgC_suppInC hδE
  have heq : clS W₁ = bdry E + δE + dA + clS W₂ := by
    have h0 : ΦS S W₁ = bd e + δ + push (incl (Tsub S 𝔇.D)) a₀ + ΦS S W₂ := by
      rw [hb', hsum, sub_add_cancel]
    have := congrArg ExtS h0
    rwa [map_add, map_add, map_add, ExtS_bd, ExtS_ΦS (allGoodS_of_suppInC hW₁C),
      ExtS_ΦS (allGoodS_of_suppInC hW₂C)] at this
  set K := chainImg E ∪ chainImg dA ∪ chainImg δE ∪ chainImg W₁ ∪ chainImg W₂ ∪ chainImg d₁ ∪
    chainImg d₂ ∪ chainImg δ₁ ∪ chainImg δ₂ with hKdef
  have hKc : IsCompact K :=
    ((((((((isCompact_chainImg hE).union (isCompact_chainImg hdA)).union
      (isCompact_chainImg hδEC)).union (isCompact_chainImg hW₁C)).union
      (isCompact_chainImg hW₂C)).union (isCompact_chainImg hd₁C)).union
      (isCompact_chainImg hd₂C)).union (isCompact_chainImg hδ₁C)).union (isCompact_chainImg hδ₂C)
  have hDS : 𝔇.D ∩ S ⊆ S := inter_subset_right
  have hKS : K ⊆ S :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      (union_subset (union_subset (chainImg_sub hE) ((chainImg_sub hdA).trans hDS))
      (chainImg_sub hδEC)) (chainImg_sub hW₁C)) (chainImg_sub hW₂C))
      ((chainImg_sub hd₁C).trans hDS)) ((chainImg_sub hd₂C).trans hDS)) (chainImg_sub hδ₁C))
      (chainImg_sub hδ₂C)
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR K hKc hKS
  obtain ⟨A, hAK⟩ := SmPar.exists R hKc hKS hKV
  have hsub : ∀ {r : ℕ} {X : Chain r 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)}, SuppInC X T →
      chainImg X ⊆ K → SuppInC X A.K := fun hX h => by rw [hAK]; exact suppInC_K hX h
  have hEK := hsub hE (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hdAK := hsub hdA (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hδEK := hsub hδEC (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hW₁K := hsub hW₁C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hW₂K := hsub hW₂C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hd₁K := hsub hd₁C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hd₂K := hsub hd₂C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hδ₁K := hsub hδ₁C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  have hδ₂K := hsub hδ₂C (fun y hy => by simp only [hKdef, mem_union]; tauto)
  -- subdivision level
  obtain ⟨kA, hkA⟩ := A.exists_KGood (X := dA) fun c hc => (hdA c hc).1
  obtain ⟨k₁, hk₁⟩ := A.exists_KGood (X := d₁) fun c hc => (hd₁C c hc).1
  obtain ⟨k₂, hk₂⟩ := A.exists_KGood (X := d₂) fun c hc => (hd₂C c hc).1
  set k := max (max kA k₁) k₂ with hkdef
  have gA := hkA k (by omega)
  have g₁ := hk₁ k (by omega)
  have g₂ := hk₂ k (by omega)
  -- Bernstein degree
  obtain ⟨n1, hn1⟩ := A.exists_NGood k hEK
  obtain ⟨n2, hn2⟩ := A.exists_NGood k hdAK
  obtain ⟨n3, hn3⟩ := A.exists_NGood k hδEK
  obtain ⟨n4, hn4⟩ := A.exists_NGood k hW₁K
  obtain ⟨n5, hn5⟩ := A.exists_NGood k hW₂K
  obtain ⟨n6, hn6⟩ := A.exists_NGood k hd₁K
  obtain ⟨n7, hn7⟩ := A.exists_NGood k hd₂K
  obtain ⟨n8, hn8⟩ := A.exists_NGood k hδ₁K
  obtain ⟨n9, hn9⟩ := A.exists_NGood k hδ₂K
  set n := max (max (max (max (max (max (max (max n1 n2) n3) n4) n5) n6) n7) n8) n9 with hndef
  have m1 := hn1 n (by omega)
  have m2 := hn2 n (by omega)
  have m3 := hn3 n (by omega)
  have m4 := hn4 n (by omega)
  have m5 := hn5 n (by omega)
  have m6 := hn6 n (by omega)
  have m7 := hn7 n (by omega)
  have m8 := hn8 n (by omega)
  have m9 := hn9 n (by omega)
  have hn : 0 < n := m1.1
  have key : A.Tn k n (clS W₁) =
      A.Tn k n (bdry E) + A.Tn k n δE + A.Tn k n dA + A.Tn k n (clS W₂) := by
    rw [heq, A.Tn_add, A.Tn_add, A.Tn_add]
  rw [A.Tn_eq_of_nu k n hn (mapDomain_nu_clS W₁), A.Tn_eq_of_nu k n hn (mapDomain_nu_clS W₂),
    ← A.bdry_Tn k n hn] at key
  have e1 : P.P (bdry (A.Tn k n E)) = 0 := P.bdry0 _ (A.suppIn_Tn hEK m1)
  have e2 : P.P (A.Tn k n δE) = 0 :=
    P.degen0 _ (A.suppIn_Tn hδEK m3) (A.degen_Tn hδEK fun c hc => (hδE c hc).2)
  have e3 : P.P (A.Tn k n dA) = 0 :=
    P.face0 _ (A.suppIn_Tn_D hSY hdAK (fun c hc x hx => ((hdA c hc).2 x hx).1) gA m2)
  rw [A.P_Tn P hSY hW₁ hW₁K hb₁ hd₁ hd₁K hδ₁ hδ₁K hδd₁ g₁ m4 m6 m8,
    A.P_Tn P hSY hW₂ hW₂K hb₂ hd₂ hd₂K hδ₂ hδ₂K hδd₂ g₂ m5 m7 m9, key, map_add, map_add, map_add,
    e1, e2, e3, zero_add, zero_add, zero_add]

/-! ## Smooth representatives form a group -/

theorem suppIn_zeroS {q : ℕ} (T : Set (Fin 𝔇.N → ℂ)) : SuppIn (0 : Chain q 𝔇.N) T := by
  intro c hc; simp at hc

theorem suppIn_addS {q : ℕ} {Z Z' : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (h : SuppIn Z T)
    (h' : SuppIn Z' T) : SuppIn (Z + Z') T := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  exacts [h c hc, h' c hc]

theorem SmoothRelD.zero (q : ℕ) : SmoothRelD 𝔇 q 0 S := by
  cases q with
  | zero => exact suppIn_zeroS S
  | succ q => exact ⟨suppIn_zeroS S, 0, 0, by simp, suppIn_zeroS _, suppIn_zeroS S, by simp⟩

theorem SmoothRelD.add {q : ℕ} {W W' : Chain q 𝔇.N} (h : SmoothRelD 𝔇 q W S)
    (h' : SmoothRelD 𝔇 q W' S) : SmoothRelD 𝔇 q (W + W') S := by
  classical
  cases q with
  | zero => exact suppIn_addS h h'
  | succ q =>
    obtain ⟨hW, d, δ, hb, hd, hδ, hδd⟩ := h
    obtain ⟨hW', d', δ', hb', hd', hδ', hδd'⟩ := h'
    refine ⟨suppIn_addS hW hW', d + d', δ + δ', by rw [map_add, hb, hb']; abel,
      suppIn_addS hd hd', suppIn_addS hδ hδ', fun c hc => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
    exacts [hδd c hc, hδd' c hc]

/-! ## The descended pairing -/

variable {p : ℕ} (P : PerFun 𝔇 S (p + 1) M) (hSY : S ⊆ 𝔇.Y) (hR : RetrSupply 𝔇 S)

/-- The chosen smooth representative. -/
def rep (z : ZS S 𝔇.D (p + 1)) : Chain (p + 1) 𝔇.N := Classical.choose (surj_class hSY hR z.2)

theorem rep_spec (z : ZS S 𝔇.D (p + 1)) : SmoothRelD 𝔇 (p + 1) (rep hSY hR z) S ∧
    (z : Ch (p + 1) ↥S) - ΦS S (rep hSY hR z) ∈ relBnd (Tsub S 𝔇.D) (p + 1) :=
  Classical.choose_spec (surj_class hSY hR z.2)

theorem P_rep_eq (z : ZS S 𝔇.D (p + 1)) {W : Chain (p + 1) 𝔇.N} (hW : SmoothRelD 𝔇 (p + 1) W S)
    (hzW : (z : Ch (p + 1) ↥S) - ΦS S W ∈ relBnd (Tsub S 𝔇.D) (p + 1)) :
    P.P (rep hSY hR z) = P.P W := by
  refine P_wd P hSY hR (rep_spec hSY hR z).1 hW ?_
  have := Submodule.sub_mem _ hzW (rep_spec hSY hR z).2
  rwa [sub_sub_sub_cancel_left] at this

/-- The pairing on relative singular cycles. -/
def pairZ : ZS S 𝔇.D (p + 1) →+ M where
  toFun z := P.P (rep hSY hR z)
  map_zero' := by
    rw [P_rep_eq P hSY hR 0 (SmoothRelD.zero _) (by simp), map_zero]
  map_add' z z' := by
    rw [P_rep_eq P hSY hR (z + z') ((rep_spec hSY hR z).1.add (rep_spec hSY hR z').1), map_add]
    have := Submodule.add_mem _ (rep_spec hSY hR z).2 (rep_spec hSY hR z').2
    rw [Submodule.coe_add, map_add]
    convert this using 1
    abel

/-- **The pairing on singular homology** `H_{p+1}(S, D ∩ S; ℤ)`. -/
def pairS : Hs S 𝔇.D (p + 1) →ₗ[ℤ] M :=
  Submodule.liftQ _ (pairZ P hSY hR).toIntLinearMap (fun z hz => by
    rw [LinearMap.mem_ker]
    show P.P (rep hSY hR z) = 0
    rw [P_rep_eq P hSY hR z (SmoothRelD.zero _) (by simpa using hz), map_zero])

/-- **The pairing is computed by any smooth representative.** -/
theorem pairS_cls {z : Ch (p + 1) ↥S} (hz : z ∈ ZS S 𝔇.D (p + 1)) {W : Chain (p + 1) 𝔇.N}
    (hW : SmoothRelD 𝔇 (p + 1) W S) (hzW : z - ΦS S W ∈ relBnd (Tsub S 𝔇.D) (p + 1)) :
    pairS P hSY hR (clsS 𝔇.D z hz) = P.P W :=
  P_rep_eq P hSY hR ⟨z, hz⟩ hW hzW

/-- Every class has a smooth representative, on which the pairing is the period. -/
theorem pairS_exists (κ : Hs S 𝔇.D (p + 1)) : ∃ W : Chain (p + 1) 𝔇.N,
    SmoothRelD 𝔇 (p + 1) W S ∧ ∃ h : ΦS S W ∈ ZS S 𝔇.D (p + 1),
      κ = clsS 𝔇.D (ΦS S W) h ∧ pairS P hSY hR κ = P.P W := by
  obtain ⟨z, hz, rfl⟩ := clsS_surj κ
  obtain ⟨W, hW, hzW⟩ := surj_class hSY hR hz
  have hm : ΦS S W ∈ ZS S 𝔇.D (p + 1) := relD_smooth_mem hW
  refine ⟨W, hW, hm, (clsS_eq_iff hz hm).2 hzW, pairS_cls P hSY hR hz hW hzW⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
