module

public import SemialgMoments.Shifts.DilTransc

/-!
# The disjoint-sets step for a family of substitutions

`gen_transc`: the argument of `dil_transc` for an arbitrary family of substitutions `τ g`
realised on `Ω` by automorphisms `σ g`.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology
open scoped PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Analytic
  SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] {emb : ℂ⟦X⟧ →ₐ[ℂ] Ω}

/-- **The disjoint-sets step, general form.** `τ g` are substitutions on series, realised on `Ω` by
`σ g`; the transformed series of `G₀` are convergent Nilsson series with singular set `W g ⊆ {0} ∪ S g`
at every small base point, and the `S g` are pairwise disjoint. -/
theorem gen_transc (hemb : Function.Injective emb) {ι : Type*} {σ : ι → Ω ≃+* Ω}
    {τ : ι → ℂ⟦X⟧ → ℂ⟦X⟧} {Y : Ω} {G₀ : Set ℂ⟦X⟧}
    (hστ : ∀ g p, σ g (emb p) = emb (τ g p))
    (hP : range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ G₀)
    (hY : Y ∈ Subfield.closure (emb '' G₀)) (V : Finset ι) {j : ι} (hj : j ∈ V)
    (hYM : σ j Y ∈ Mf emb) (hYK : σ j Y ∉ Kt emb)
    (S W : ι → Set ℂ) (hSfin : ∀ g, (S g).Finite) (hWfin : ∀ g, (W g).Finite)
    (h0S : ∀ g, (0 : ℂ) ∉ S g) (hdil : ∀ g, W g ⊆ {0} ∪ S g)
    (hV : ∀ g ∈ V, ∀ g' ∈ V, g ≠ g' → Disjoint (S g) (S g'))
    {ρ' : ℝ} (hρ' : 0 < ρ')
    (hdilCR : ∀ t₁ : ℂ, t₁ ≠ 0 → ‖t₁‖ < ρ' → ∀ g ∈ V, ∀ p ∈ G₀, ∃ ρg : ℝ, ∃ hρg : ‖t₁‖ < ρg,
      ρ' ≤ ρg ∧ τ g p ∈ CR t₁ (hWfin g) ρg hρg) :
    Transcendental (Algebra.adjoin (Kt emb) ((fun g : ι => σ g Y) '' ((V : Set ι) \ {j})))
      (σ j Y) := by
  classical
  intro halg
  set T' : Set ℂ := {0} ∪ ⋃ g ∈ V, S g with hT'def
  have hT' : T'.Finite :=
    (finite_singleton 0).union (V.finite_toSet.biUnion fun g _ => hSfin g)
  have hST : ∀ g ∈ V, S g ⊆ T' := fun g hg z hz => Or.inr (mem_iUnion₂.2 ⟨g, hg, hz⟩)
  have hdilT : ∀ g ∈ V, W g ⊆ T' := fun g hg =>
    (hdil g).trans (union_subset (fun z hz => Or.inl hz) (hST g hg))
  obtain ⟨t₁, ht₁, hgen⟩ := exists_generic hT' hρ'
  have ht₁0 : t₁ ≠ 0 := fun h => hgen.1 (h ▸ Or.inl rfl)
  have hdilCR' := hdilCR t₁ ht₁0 ht₁
  -- the generating series
  set G' : Set ℂ⟦X⟧ := (⋃ g ∈ V, τ g '' G₀) ∪
    range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) with hG'def
  have hρt : ‖t₁‖ < ρ' := ht₁
  have hresc : ∀ g ∈ V, τ g '' G₀ ⊆ G' := fun g hg q hq =>
    Or.inl (mem_iUnion₂.2 ⟨g, hg, hq⟩)
  have hpolyG : range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ G' := fun q hq => Or.inr hq
  have hG' : G' ⊆ CR t₁ hT' ρ' hρt := by
    rintro q (hq | ⟨P, rfl⟩)
    · obtain ⟨g, hg, hq'⟩ := mem_iUnion₂.1 hq
      obtain ⟨p, hp, rfl⟩ := hq'
      obtain ⟨ρg, hρg, hle, hm⟩ := hdilCR' g hg p hp
      exact CR_anti hT' hρg hρt hle (CR_mono _ hT' (hdilT g hg) hρg hm)
    · exact poly_mem_CR' hT' hρt P
  set lift := liftE hT' hρt hG' hemb with hliftdef
  -- the polynomial part
  have hpolyGc : ∀ P : Polynomial ℂ, sumN hT' hρt ⟨(P : ℂ⟦X⟧), hG' (hpolyG ⟨P, rfl⟩)⟩ ∈
      Gc t₁ hT' ∅ ∩ Gan t₁ hT' ρ' := fun P =>
    sumN_mem hT' finite_empty hρt hρt _ (poly_mem_CR' finite_empty hρt P)
  have hpolyLE : emb '' range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ LE emb G' :=
    fun x ⟨q, hq, hx⟩ => hx ▸ Subfield.subset_closure ⟨q, hpolyG hq, rfl⟩
  have hpoly_lift : ∀ (W : Set ℂ) (x : Ω) (hx : x ∈ Subfield.closure
      (emb '' range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)))),
      lift ⟨x, Subfield.closure_le.2 hpolyLE hx⟩ ∈ genF t₁ hT' (Gc t₁ hT' W) := by
    intro W x hx
    refine liftE_closure hT' hρt hG' hemb _ hpolyLE ?_ hx
    rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    rw [liftE_gen hT' hρt hG' hemb (hpolyG ⟨P, rfl⟩)]
    exact Subfield.subset_closure ⟨_, gc_mono (empty_subset W) (hpolyGc P).1, rfl⟩
  -- the dilated parts
  have hdLE : ∀ g ∈ V, emb '' (τ g '' G₀) ⊆ LE emb G' :=
    fun g hg x ⟨q, hq, hx⟩ => hx ▸ Subfield.subset_closure ⟨q, hresc g hg hq, rfl⟩
  have hd_lift : ∀ g (hg : g ∈ V), ∀ (x : Ω) (hx : x ∈ Subfield.closure
      (emb '' (τ g '' G₀))),
      lift ⟨x, Subfield.closure_le.2 (hdLE g hg) hx⟩ ∈
        genF t₁ hT' (Gc t₁ hT' (W g) ∩ Gan t₁ hT' ρ') := by
    intro g hg x hx
    refine liftE_closure hT' hρt hG' hemb _ (hdLE g hg) ?_ hx
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [liftE_gen hT' hρt hG' hemb (hresc g hg ⟨p, hp, rfl⟩)]
    obtain ⟨ρg, hρg, -, hm⟩ := hdilCR' g hg p hp
    exact Subfield.subset_closure ⟨_, sumN_mem hT' (hWfin g) hρt hρg _ hm, rfl⟩
  -- the dilated functions
  have hσY : ∀ g : ι, σ g Y ∈ Subfield.closure (emb '' (τ g '' G₀)) := by
    intro g
    have : Subfield.closure (emb '' G₀) ≤
        (Subfield.closure (emb '' (τ g '' G₀))).comap (σ g : Ω →+* Ω) := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      simp only [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.coe_toRingHom]
      rw [hστ]
      exact Subfield.subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact this hY
  have hσYLE : ∀ g ∈ V, σ g Y ∈ LE emb G' := fun g hg =>
    Subfield.closure_le.2 (hdLE g hg) (hσY g)
  have hKtLE : ∀ x ∈ Kt emb, x ∈ LE emb G' := fun x hx =>
    Subfield.closure_le.2 hpolyLE (Kt_le_poly hx)
  -- the field `M_j`
  set Mj := genF t₁ hT' (Gc t₁ hT' (T' \ S j)) with hMjdef
  set A := Algebra.adjoin (Kt emb) ((fun g : ι => σ g Y) '' ((V : Set ι) \ {j})) with hAdef
  set Q : Subfield Ω := (Mj.comap lift).map (LE emb G').subtype with hQdef
  have hAQ : ∀ a ∈ A, a ∈ Q := by
    intro a ha
    have ha' : a ∈ A.toSubring := ha
    rw [hAdef, Algebra.adjoin_eq_ring_closure] at ha'
    have hle : Subring.closure (range (algebraMap (Kt emb) Ω) ∪
        (fun g : ι => σ g Y) '' ((V : Set ι) \ {j})) ≤ Q.toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨k, rfl⟩ | ⟨g, ⟨hgV, hgj⟩, rfl⟩)
      · refine ⟨⟨k, hKtLE k k.2⟩, ?_, rfl⟩
        exact hpoly_lift (T' \ S j) k (Kt_le_poly k.2)
      · refine ⟨⟨σ g Y, hσYLE g hgV⟩, ?_, rfl⟩
        have hgj' : g ≠ j := hgj
        refine genF_mono (fun φ hφ => gc_mono ?_ hφ.1) (hd_lift g hgV _ (hσY g))
        intro z hz
        refine ⟨hdilT g hgV hz, fun hzj => ?_⟩
        rcases hdil g hz with hz0 | hzg
        · exact h0S j (hz0 ▸ hzj)
        · exact Set.disjoint_left.1 (hV g hgV j hj hgj') hzg hzj
    exact hle ha'
  have hALE : ∀ a ∈ A, a ∈ LE emb G' := by
    intro a ha
    obtain ⟨w, -, hw⟩ := hAQ a ha
    rw [← hw]; exact w.2
  -- step 1: into `LE`
  set R : Subring (LE emb G') := A.toSubring.comap (LE emb G').subtype with hRdef
  let g₁ : R ≃+* A :=
    { toFun := fun r => ⟨r.1.1, r.2⟩
      invFun := fun a => ⟨⟨a.1, hALE a.1 a.2⟩, a.2⟩
      left_inv := fun r => rfl
      right_inv := fun a => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  set y' : LE emb G' := ⟨σ j Y, hσYLE j hj⟩ with hy'def
  have h1 : IsAlgebraic R y' :=
    isAlgebraic_transfer_rev (LE emb G').subtype Subtype.val_injective g₁ (fun _ => rfl) halg
  -- step 2: into the Nilsson field
  have hRM : ∀ r : R, lift r.1 ∈ Mj := by
    intro r
    obtain ⟨w, hw, hwx⟩ := hAQ r.1.1 r.2
    have : w = r.1 := Subtype.ext hwx
    rw [← this]; exact hw
  have h2 : IsAlgebraic Mj (lift y') :=
    isAlgebraic_transfer lift ((lift.comp R.subtype).codRestrict Mj hRM)
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val
        (lift.injective (congrArg Subtype.val hab))))) (fun _ => rfl) h1
  -- step 3: the disjoint-sets step
  set V' : Set ℂ := ⋃ g ∈ (V : Set ι) \ {j}, S g with hV'def
  have hcover : ∀ s ∈ T', s ∈ S j ∨ s ∈ V' ∨ s = 0 := by
    rintro s (hs | hs)
    · exact Or.inr (Or.inr hs)
    · obtain ⟨g, hg, hsg⟩ := mem_iUnion₂.1 hs
      by_cases hgj : g = j
      · exact Or.inl (hgj ▸ hsg)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨g, ⟨hg, hgj⟩, hsg⟩))
  have hy : lift y' ∈ genF t₁ hT' (Gc t₁ hT' (T' \ V') ∩ Gan t₁ hT' ρ') := by
    refine genF_mono (show Gc t₁ hT' (W j) ∩ Gan t₁ hT' ρ' ⊆
      Gc t₁ hT' (T' \ V') ∩ Gan t₁ hT' ρ' from fun φ hφ => ⟨gc_mono ?_ hφ.1, hφ.2⟩)
      (hd_lift j hj _ (hσY j))
    intro z hz
    refine ⟨hdilT j hj hz, fun hzV => ?_⟩
    obtain ⟨g, ⟨hgV, hgj⟩, hzg⟩ := mem_iUnion₂.1 hzV
    rcases hdil j hz with hz0 | hzj
    · exact h0S g (hz0 ▸ hzg)
    · exact Set.disjoint_left.1 (hV j hj g hgV (Ne.symm hgj)) hzj hzg
  have h3 : IsAlgebraic (KN (t₀ := t₁) hT') (lift y') :=
    alg_of_split hgen hρt hcover Mj le_rfl hy h2
  -- step 4: back to `LE`
  have hKNrange : ∀ k ∈ KN (t₀ := t₁) hT', ∃ c : LE emb G',
      c.1 ∈ Subfield.closure (emb '' range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧))) ∧ lift c = k := by
    intro k hk
    have hle : KN (t₀ := t₁) hT' ≤ ((Subfield.closure
        (emb '' range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)))).comap (LE emb G').subtype).map lift := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨P, rfl⟩
      refine ⟨⟨emb (P : ℂ⟦X⟧), hpolyLE ⟨_, ⟨P, rfl⟩, rfl⟩⟩,
        Subfield.subset_closure ⟨_, ⟨P, rfl⟩, rfl⟩, ?_⟩
      show lift ⟨emb (P : ℂ⟦X⟧), _⟩ = _
      rw [liftE_gen hT' hρt hG' hemb (hpolyG ⟨P, rfl⟩), sumN_poly' hT' hρt P]
    obtain ⟨c, hc, rfl⟩ := hle hk
    exact ⟨c, hc, rfl⟩
  set C : Subfield (LE emb G') := (KN (t₀ := t₁) hT').comap lift with hCdef
  let g₃ : C ≃+* KN (t₀ := t₁) hT' :=
    RingEquiv.ofBijective ((lift.comp C.subtype).codRestrict (KN (t₀ := t₁) hT') fun c => c.2)
      ⟨fun a b hab => Subtype.ext (lift.injective (congrArg Subtype.val hab)), fun k => by
        obtain ⟨c, -, hc⟩ := hKNrange k.1 k.2
        exact ⟨⟨c, show lift c ∈ _ from hc ▸ k.2⟩, Subtype.ext hc⟩⟩
  have h4 : IsAlgebraic C y' := isAlgebraic_transfer_rev lift lift.injective g₃ (fun _ => rfl) h3
  -- step 5: algebraic over `K`
  have hCK : ∀ c : C, (c.1 : Ω) ∈ Kt emb := by
    intro c
    obtain ⟨c', hc', hcc'⟩ := hKNrange (lift c.1) c.2
    have : c' = c.1 := lift.injective hcc'
    rw [← this]
    have hle : Subfield.closure (emb '' range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧))) ≤
        (Kt emb).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
      exact emb_poly_mem_Kt P
    exact hle hc'
  have h5 : IsAlgebraic (Kt emb) (σ j Y) :=
    isAlgebraic_transfer (LE emb G').subtype
      (((LE emb G').subtype.comp C.subtype).codRestrict (Kt emb) hCK)
      (fun a b hab => by
        have h := congrArg (fun x : Kt emb => (x : Ω)) hab
        apply Subtype.ext; apply Subtype.ext; exact h) (fun _ => rfl) h4
  -- step 6: Theorem E
  have hbot := (theoremE_uncond emb hemb).2 (σ j Y) hYM h5
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hbot
  exact hYK (hk ▸ k.2)

end SemialgMoments.Shifts

end
