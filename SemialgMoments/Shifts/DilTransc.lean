module

public import SemialgMoments.Shifts.DilDisjoint

/-!
# Theorem `shifts`(1): the disjoint-sets step

`dil_transc`: if the dilated singular sets `g⁻¹ (Σ ∖ {0})`, `g ∈ V`, are pairwise disjoint, then
`Y(j t)` is transcendental over the algebra generated over `K` by the `Y(g t)`, `g ∈ V ∖ {j}`.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology
open scoped PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Analytic
  SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] {emb : ℂ⟦X⟧ →ₐ[ℂ] Ω}

/-- Germs of convergent Nilsson series continue and are holomorphic on the disc. -/
theorem sumN_mem {T W : Set ℂ} (hT : T.Finite) (hW : W.Finite) {t₁ : ℂ} {ρ ρ'' : ℝ}
    (hρ : ‖t₁‖ < ρ) (hρ'' : ‖t₁‖ < ρ'') {p : ℂ⟦X⟧} (hp : p ∈ CR t₁ hT ρ hρ)
    (hpW : p ∈ CR t₁ hW ρ'' hρ'') :
    sumN hT hρ ⟨p, hp⟩ ∈ Gc t₁ hT W ∩ Gan t₁ hT ρ := by
  obtain ⟨φ, hφ⟩ := hpW.2
  have hs := sumN_spec hT hρ ⟨p, hp⟩
  exact ⟨(rep_cont (φ : O W t₁)).congr (hφ.trans hs.symm), PSEval.eval p,
    Monodromy.analyticOnNhd_eval hp.1, hs⟩

theorem gc_mono {T : Set ℂ} {hT : T.Finite} {t₁ : ℂ} {W W' : Set ℂ} (h : W ⊆ W') :
    Gc t₁ hT W ⊆ Gc t₁ hT W' := fun _ hφ => Cont.mono_set h hφ

theorem genF_mono {T : Set ℂ} {hT : T.Finite} {t₁ : ℂ} {G G' : Set (NR t₁ hT)} (h : G ⊆ G') :
    genF t₁ hT G ≤ genF t₁ hT G' := Subfield.closure_mono (image_mono h)

section Lift

variable {T : Set ℂ} {t₁ : ℂ} (hT : T.Finite) {ρ : ℝ} (hρ : ‖t₁‖ < ρ) {G : Set ℂ⟦X⟧}
  (hG : G ⊆ CR t₁ hT ρ hρ) (hemb : Function.Injective emb)

theorem liftE_closure (M : Subfield (FN (t₀ := t₁) hT)) {s : Set Ω} (hs : s ⊆ LE emb G)
    (hgen : ∀ x (hx : x ∈ s), liftE hT hρ hG hemb ⟨x, hs hx⟩ ∈ M) {x : Ω}
    (hx : x ∈ Subfield.closure s) :
    liftE hT hρ hG hemb ⟨x, Subfield.closure_le.2 hs hx⟩ ∈ M := by
  have hle : Subfield.closure s ≤ (M.comap (liftE hT hρ hG hemb)).map (LE emb G).subtype :=
    Subfield.closure_le.2 fun z hz => ⟨⟨z, hs hz⟩, hgen z hz, rfl⟩
  obtain ⟨w, hw, hwx⟩ := hle hx
  have : w = ⟨x, Subfield.closure_le.2 hs hx⟩ := Subtype.ext hwx
  rw [← this]; exact hw

theorem liftE_gen {p : ℂ⟦X⟧} (hp : p ∈ G) :
    liftE hT hρ hG hemb ⟨emb p, Subfield.subset_closure ⟨p, hp, rfl⟩⟩ =
      algebraMap (NR t₁ hT) (FN (t₀ := t₁) hT) (sumN hT hρ ⟨p, hG hp⟩) :=
  liftE_emb hT hρ hG hemb ⟨p, Subring.subset_closure hp⟩

end Lift

/-- **The disjoint-sets step for dilations.** -/
theorem dil_transc (hemb : Function.Injective emb) {σ : ℂˣ → Ω ≃+* Ω} (hσ : IsDil emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) {G₀ : Set ℂ⟦X⟧} {Sg : Set ℂ}
    {hSg : Sg.Finite} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hP : range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ G₀)
    (hY : Y ∈ Subfield.closure (emb '' G₀)) (H : UniData G₀ Sg hSg ρ₀) (V : Finset ℂˣ)
    (hV : ∀ g ∈ V, ∀ g' ∈ V, g ≠ g' →
      Disjoint (dilS (g : ℂ) (Sg \ {0})) (dilS (g' : ℂ) (Sg \ {0})))
    {j : ℂˣ} (hj : j ∈ V) :
    Transcendental (Algebra.adjoin (Kt emb) ((fun g : ℂˣ => σ g Y) '' ((V : Set ℂˣ) \ {j})))
      (σ j Y) := by
  intro halg
  set S : ℂˣ → Set ℂ := fun g => dilS (g : ℂ) (Sg \ {0}) with hSdef
  have hSfin : ∀ g : ℂˣ, (S g).Finite := fun g => dilS_finite g.ne_zero hSg.sdiff
  set T' : Set ℂ := {0} ∪ ⋃ g ∈ V, S g with hT'def
  have hT' : T'.Finite :=
    (finite_singleton 0).union (V.finite_toSet.biUnion fun g _ => hSfin g)
  have hdil : ∀ g : ℂˣ, dilS (g : ℂ) Sg ⊆ {0} ∪ S g := by
    intro g z hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · refine Or.inr ⟨hz, fun h => hz0 ?_⟩
      have : (g : ℂ) * z = 0 := h
      exact (mul_eq_zero.1 this).resolve_left g.ne_zero
  have h0S : ∀ g : ℂˣ, (0 : ℂ) ∉ S g := fun g h => h.2 (by simp)
  have hST : ∀ g ∈ V, S g ⊆ T' := fun g hg z hz => Or.inr (mem_iUnion₂.2 ⟨g, hg, hz⟩)
  have hdilT : ∀ g ∈ V, dilS (g : ℂ) Sg ⊆ T' := fun g hg =>
    (hdil g).trans (union_subset (fun z hz => Or.inl hz) (hST g hg))
  -- constants
  set Mc : ℝ := 1 + ∑ g ∈ V, ‖(g : ℂ)‖ with hMcdef
  have hM : 0 < Mc := by positivity
  have hgM : ∀ g ∈ V, ‖(g : ℂ)‖ ≤ Mc := fun g hg => by
    have := Finset.single_le_sum (f := fun g : ℂˣ => ‖(g : ℂ)‖) (fun _ _ => norm_nonneg _) hg
    linarith
  set ρ₁ : ℝ := ρ₀ / 2 with hρ₁def
  set ρ' : ℝ := ρ₁ / Mc with hρ'def
  have hρ' : 0 < ρ' := by positivity
  obtain ⟨t₁, ht₁, hgen⟩ := exists_generic hT' hρ'
  have ht₁0 : t₁ ≠ 0 := fun h => hgen.1 (h ▸ Or.inl rfl)
  have hgt : ∀ g ∈ V, ‖(g : ℂ) * t₁‖ < ρ₁ := fun g hg => by
    rw [norm_mul]
    calc ‖(g : ℂ)‖ * ‖t₁‖ ≤ Mc * ‖t₁‖ := mul_le_mul_of_nonneg_right (hgM g hg) (norm_nonneg _)
      _ < Mc * ρ' := mul_lt_mul_of_pos_left ht₁ hM
      _ = ρ₁ := by rw [hρ'def]; field_simp
  have hρ'g : ∀ g ∈ V, ρ' ≤ ρ₁ / ‖(g : ℂ)‖ := fun g hg =>
    div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.2 g.ne_zero) (hgM g hg)
  have hdilCR : ∀ g ∈ V, ∀ p ∈ G₀, ∃ hρg : ‖t₁‖ < ρ₁ / ‖(g : ℂ)‖,
      PowerSeries.rescale (g : ℂ) p ∈ CR t₁ (dilS_finite g.ne_zero hSg) (ρ₁ / ‖(g : ℂ)‖) hρg := by
    intro g hg p hp
    have hgt0 : (g : ℂ) * t₁ ≠ 0 := mul_ne_zero g.ne_zero ht₁0
    have hρ₁ : ‖(g : ℂ) * t₁‖ < ρ₁ := hgt g hg
    have hmem := (H _ hgt0 (by linarith)).2 ρ₁ hρ₁ (by linarith) p hp
    exact rescale_mem_CR g.ne_zero hSg hρ₁ hmem
  -- the generating series
  set G' : Set ℂ⟦X⟧ := (⋃ g ∈ V, PowerSeries.rescale (g : ℂ) '' G₀) ∪
    range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) with hG'def
  have hρt : ‖t₁‖ < ρ' := ht₁
  have hresc : ∀ g ∈ V, PowerSeries.rescale (g : ℂ) '' G₀ ⊆ G' := fun g hg q hq =>
    Or.inl (mem_iUnion₂.2 ⟨g, hg, hq⟩)
  have hpolyG : range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ G' := fun q hq => Or.inr hq
  have hG' : G' ⊆ CR t₁ hT' ρ' hρt := by
    rintro q (hq | ⟨P, rfl⟩)
    · obtain ⟨g, hg, hq'⟩ := mem_iUnion₂.1 hq
      obtain ⟨p, hp, rfl⟩ := hq'
      obtain ⟨hρg, hm⟩ := hdilCR g hg p hp
      exact CR_anti hT' hρg hρt (hρ'g g hg) (CR_mono _ hT' (hdilT g hg) hρg hm)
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
  have hdLE : ∀ g ∈ V, emb '' (PowerSeries.rescale (g : ℂ) '' G₀) ⊆ LE emb G' :=
    fun g hg x ⟨q, hq, hx⟩ => hx ▸ Subfield.subset_closure ⟨q, hresc g hg hq, rfl⟩
  have hd_lift : ∀ g (hg : g ∈ V), ∀ (x : Ω) (hx : x ∈ Subfield.closure
      (emb '' (PowerSeries.rescale (g : ℂ) '' G₀))),
      lift ⟨x, Subfield.closure_le.2 (hdLE g hg) hx⟩ ∈
        genF t₁ hT' (Gc t₁ hT' (dilS (g : ℂ) Sg) ∩ Gan t₁ hT' ρ') := by
    intro g hg x hx
    refine liftE_closure hT' hρt hG' hemb _ (hdLE g hg) ?_ hx
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [liftE_gen hT' hρt hG' hemb (hresc g hg ⟨p, hp, rfl⟩)]
    obtain ⟨hρg, hm⟩ := hdilCR g hg p hp
    exact Subfield.subset_closure ⟨_, sumN_mem hT' (dilS_finite g.ne_zero hSg) hρt hρg _ hm, rfl⟩
  -- the dilated functions
  have hσY : ∀ g : ℂˣ, σ g Y ∈ Subfield.closure (emb '' (PowerSeries.rescale (g : ℂ) '' G₀)) := by
    intro g
    have : Subfield.closure (emb '' G₀) ≤
        (Subfield.closure (emb '' (PowerSeries.rescale (g : ℂ) '' G₀))).comap (σ g : Ω →+* Ω) := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      simp only [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.coe_toRingHom]
      rw [hσ]
      exact Subfield.subset_closure ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact this hY
  have hσYLE : ∀ g ∈ V, σ g Y ∈ LE emb G' := fun g hg =>
    Subfield.closure_le.2 (hdLE g hg) (hσY g)
  have hKtLE : ∀ x ∈ Kt emb, x ∈ LE emb G' := fun x hx =>
    Subfield.closure_le.2 hpolyLE (Kt_le_poly hx)
  -- the field `M_j`
  set Mj := genF t₁ hT' (Gc t₁ hT' (T' \ S j)) with hMjdef
  set A := Algebra.adjoin (Kt emb) ((fun g : ℂˣ => σ g Y) '' ((V : Set ℂˣ) \ {j})) with hAdef
  set Q : Subfield Ω := (Mj.comap lift).map (LE emb G').subtype with hQdef
  have hAQ : ∀ a ∈ A, a ∈ Q := by
    intro a ha
    have ha' : a ∈ A.toSubring := ha
    rw [hAdef, Algebra.adjoin_eq_ring_closure] at ha'
    have hle : Subring.closure (range (algebraMap (Kt emb) Ω) ∪
        (fun g : ℂˣ => σ g Y) '' ((V : Set ℂˣ) \ {j})) ≤ Q.toSubring := by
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
  set V' : Set ℂ := ⋃ g ∈ (V : Set ℂˣ) \ {j}, S g with hV'def
  have hcover : ∀ s ∈ T', s ∈ S j ∨ s ∈ V' ∨ s = 0 := by
    rintro s (hs | hs)
    · exact Or.inr (Or.inr hs)
    · obtain ⟨g, hg, hsg⟩ := mem_iUnion₂.1 hs
      by_cases hgj : g = j
      · exact Or.inl (hgj ▸ hsg)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨g, ⟨hg, hgj⟩, hsg⟩))
  have hy : lift y' ∈ genF t₁ hT' (Gc t₁ hT' (T' \ V') ∩ Gan t₁ hT' ρ') := by
    refine genF_mono (show Gc t₁ hT' (dilS (j : ℂ) Sg) ∩ Gan t₁ hT' ρ' ⊆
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
  have hbot := (theoremE_uncond emb hemb).2 (σ j Y) (dil_Mf hσ j hYM) h5
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hbot
  exact dil_not_Kt hσ j (Mf_le_Rg hYM) hYK (hk ▸ k.2)

end SemialgMoments.Shifts

end
