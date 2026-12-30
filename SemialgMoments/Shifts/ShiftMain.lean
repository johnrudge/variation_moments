module

public import SemialgMoments.Shifts.GenTransc
public import SemialgMoments.Shifts.MobCR
public import SemialgMoments.Shifts.OmegaShift
public import SemialgMoments.Shifts.DilMain

/-!
# Theorem `shifts`(2)

`shifts_two`: for `Y ∈ 𝔐 ∖ K` the functions `Y(t/(1+bt))`, `b ∈ ℂ`, are algebraically
independent over the algebraic closure of `ℜ`. The substitutions are a family `σ b` of
automorphisms of `Ω` with `σ b (emb p) = emb (p(t/(1+bt)))` (`IsShift`).

The disjoint-sets step is `gen_transc` with the singular sets `mobS b (Σ ∖ {0})`; in the
coordinate `s = 1/t` these are translates by `-b` of one finite set, which gives the counting
bound. The rest is as for dilations.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped PowerSeries
open SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] {emb : ℂ⟦X⟧ →ₐ[ℂ] Ω}

theorem zero_not_mem_mobS (b : ℂ) {S : Set ℂ} (h0 : (0 : ℂ) ∉ S) : (0 : ℂ) ∉ mobS b S := by
  rintro (h | h)
  · simp at h
  · exact h0 (by simpa [ThmE.Analytic.mob] using h)

theorem mobS_sub (b : ℂ) (Sg : Set ℂ) :
    mobS b (Sg ∪ {b⁻¹}) ⊆ {0} ∪ mobS b (Sg \ {0}) := by
  rintro z (hz | hz)
  · exact Or.inr (Or.inl hz)
  · by_cases hp : 1 + b * z = 0
    · exact Or.inr (Or.inl hp)
    · have hmz : ThmE.Analytic.mob b z ∈ Sg ∪ {b⁻¹} := hz
      by_cases h0 : ThmE.Analytic.mob b z = 0
      · left
        have : z / (1 + b * z) = 0 := h0
        rcases div_eq_zero_iff.1 this with h | h
        · exact h
        · exact absurd h hp
      · rcases hmz with h | h
        · exact Or.inr (Or.inr ⟨h, h0⟩)
        · exfalso
          rw [mem_singleton_iff] at h
          by_cases hb : b = 0
          · subst hb; simp at h; exact h0 h
          · have : z / (1 + b * z) = b⁻¹ := h
            rw [div_eq_iff hp] at this
            have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
            exact one_ne_zero (by linear_combination (-b) * this - (1 + b * z) * hbb : (1 : ℂ) = 0)

/-- In the coordinate `1/t` the singular set is a translate. -/
theorem inv_add_mem (b : ℂ) {Sp : Set ℂ} (h0 : (0 : ℂ) ∉ Sp) {z : ℂ} (hz : z ∈ mobS b Sp) :
    z⁻¹ + b ∈ insert (0 : ℂ) ((fun s => s⁻¹) '' Sp) := by
  have hz0 : z ≠ 0 := fun h => zero_not_mem_mobS b h0 (h ▸ hz)
  by_cases hp : 1 + b * z = 0
  · left
    field_simp
    linear_combination hp
  · rcases hz with h | h
    · exact absurd h hp
    · right
      refine ⟨ThmE.Analytic.mob b z, h, ?_⟩
      show (ThmE.Analytic.mob b z)⁻¹ = z⁻¹ + b
      rw [ThmE.Analytic.mob, inv_div, add_div, one_div, mul_div_assoc, div_self hz0, mul_one]

/-- **The disjoint-sets step for the substitutions `t ↦ t/(1+bt)`.** -/
theorem mob_transc (hemb : Function.Injective emb) {σ : ℂ → Ω ≃+* Ω} (hσ : IsShift emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) {G₀ : Set ℂ⟦X⟧} {Sg : Set ℂ}
    {hSg : Sg.Finite} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hP : range (fun P : Polynomial ℂ => (P : ℂ⟦X⟧)) ⊆ G₀)
    (hY : Y ∈ Subfield.closure (emb '' G₀)) (H : UniData G₀ Sg hSg ρ₀) (V : Finset ℂ)
    (hV : ∀ g ∈ V, ∀ g' ∈ V, g ≠ g' → Disjoint (mobS g (Sg \ {0})) (mobS g' (Sg \ {0})))
    {j : ℂ} (hj : j ∈ V) :
    Transcendental (Algebra.adjoin (Kt emb) ((fun g : ℂ => σ g Y) '' ((V : Set ℂ) \ {j})))
      (σ j Y) := by
  have hYR : Y ∈ Rg emb := Mf_le_Rg hYM
  set Mc : ℝ := 1 + ∑ g ∈ V, ‖g‖ with hMcdef
  have hM : 0 < Mc := by positivity
  have hgM : ∀ g ∈ V, ‖g‖ ≤ Mc := fun g hg => by
    have := Finset.single_le_sum (f := fun g : ℂ => ‖g‖) (fun _ _ => norm_nonneg _) hg
    linarith
  set ρ₁ : ℝ := ρ₀ / 2 with hρ₁def
  set r : ℝ := min (1 / (2 * Mc)) (ρ₁ / 2) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hgr : ∀ g ∈ V, ‖g‖ * r ≤ 1 / 2 := fun g hg => by
    calc ‖g‖ * r ≤ Mc * (1 / (2 * Mc)) :=
          mul_le_mul (hgM g hg) (min_le_left _ _) hr.le hM.le
      _ = 1 / 2 := by field_simp
  refine gen_transc hemb (τ := fun g p => p.subst (gB g)) (fun g p => hσ g p) hP hY V hj
    (shift_Mf hemb hσ j hYM) (shift_not_Kt hemb hσ j hYR hYK)
    (fun g => mobS g (Sg \ {0})) (fun g => mobS g (Sg ∪ {g⁻¹}))
    (fun g => mobS_finite g hSg.sdiff) (fun g => mobS_finite g (hSg.union (finite_singleton _)))
    (fun g => zero_not_mem_mobS g (by simp)) (fun g => mobS_sub g Sg) hV hr ?_
  intro t₁ ht₁0 ht₁ g hg p hp
  have hgt : ‖g * t₁‖ ≤ 1 / 2 := by
    rw [norm_mul]
    calc ‖g‖ * ‖t₁‖ ≤ ‖g‖ * r := mul_le_mul_of_nonneg_left ht₁.le (norm_nonneg _)
      _ ≤ 1 / 2 := hgr g hg
  have hden : 1 / 2 ≤ ‖1 + g * t₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(g * t₁))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have ht : 1 + g * t₁ ≠ 0 := fun h => by rw [h, norm_zero] at hden; linarith
  have hmob : ‖ThmE.Analytic.mob g t₁‖ ≤ 2 * ‖t₁‖ := by
    rw [ThmE.Analytic.mob, norm_div]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg t₁]
  have hmob0 : ThmE.Analytic.mob g t₁ ≠ 0 := div_ne_zero ht₁0 ht
  have hr2 : 2 * r ≤ ρ₁ := by
    have := min_le_right (1 / (2 * Mc)) (ρ₁ / 2); linarith
  have hmρ : ‖ThmE.Analytic.mob g t₁‖ < ρ₁ := by linarith
  have hmρ₀ : ‖ThmE.Analytic.mob g t₁‖ < ρ₀ := by linarith
  have hcr := (H _ hmob0 hmρ₀).2 ρ₁ hmρ (by linarith) p hp
  have hcr' := CR_mono hSg (hSg.union (finite_singleton g⁻¹)) subset_union_left hmρ hcr
  refine ⟨r, ht₁, le_rfl, ?_⟩
  refine mob_mem_CR (hSg.union (finite_singleton g⁻¹)) (fun _ => Or.inr rfl) ht hmρ hcr' hr.le
    (by linarith [hgr g hg]) ?_ ht₁
  have h1 : 1 / 2 ≤ 1 - ‖g‖ * r := by linarith [hgr g hg]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Independence over `K` on a lattice of substitutions. -/
theorem shift_lattice (hemb : Function.Injective emb) {σ : ℂ → Ω ≃+* Ω} (hσ : IsShift emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) {n : ℕ} (φ : (Fin n → ℤ) → ℂ)
    (hφ : ∀ v w, φ (v + w) = φ v + φ w) (hinj : Function.Injective φ) :
    AlgebraicIndependent (Kt emb) (fun v => σ (φ v) Y) := by
  classical
  obtain ⟨G₀, Sg, hSg, ρ₀, -, hρ₀, hP, hY, H⟩ := uni_mf hYM
  have hYR : Y ∈ Rg emb := Mf_le_Rg hYM
  set Sp : Set ℂ := Sg \ {0}
  have hSp : Sp.Finite := hSg.sdiff
  have hSp0 : (0 : ℂ) ∉ Sp := by simp [Sp]
  set S : ℂ → Set ℂ := fun g => mobS g Sp
  set Yv : (Fin n → ℤ) → Ω := fun v => σ (φ v) Y with hYv
  set R : (Fin n → ℤ) → (Fin n → ℤ) → Prop := fun v v' => ¬ Disjoint (S (φ v)) (S (φ v'))
  have hR : Symmetric R := fun v v' h h' => h h'.symm
  set U : Finset ℂ := insert 0 (hSp.toFinset.image fun s => s⁻¹)
  have hU : ∀ g : ℂ, ∀ z ∈ S g, z⁻¹ + g ∈ U := by
    intro g z hz
    have := inv_add_mem g hSp0 hz
    rcases this with h | ⟨s, hs, h⟩
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨s, hSp.mem_toFinset.2 hs, h⟩))
  have hc : ∀ v, ∃ T : Finset (Fin n → ℤ), T.card ≤ U.card * U.card ∧
      ∀ v', v' ≠ v → R v v' → v' ∈ T := by
    intro v
    set D : Finset ℂ := (U ×ˢ U).image fun q => φ v + (q.2 - q.1)
    have hinj' : Set.InjOn φ (φ ⁻¹' (D : Set ℂ)) := fun a _ b _ h => hinj h
    refine ⟨D.preimage φ hinj', ?_, fun v' _ hR' => ?_⟩
    · calc (D.preimage φ hinj').card ≤ D.card :=
            Finset.card_le_card_of_injOn φ (fun a ha => by simpa using ha)
              (fun a _ b _ h => hinj h)
        _ ≤ (U ×ˢ U).card := Finset.card_image_le
        _ = U.card * U.card := Finset.card_product _ _
    · rw [Finset.mem_preimage]
      obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hR'
      refine Finset.mem_image.2 ⟨(z⁻¹ + φ v, z⁻¹ + φ v'), ?_, by ring⟩
      exact Finset.mem_product.2 ⟨hU _ z hz1, hU _ z hz2⟩
  have hdisj : ∀ V : Finset (Fin n → ℤ), (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ¬ R v v') →
      AlgebraicIndepOn (Kt emb) Yv (V : Set (Fin n → ℤ)) := by
    intro V hV
    refine indepOn_of_transcendental Yv V fun W hW i hi => ?_
    have h := mob_transc hemb hσ hYM hYK hρ₀ hP hY H (W.image φ) (fun g hg g' hg' hgg' => ?_)
      (Finset.mem_image_of_mem φ hi)
    · have hset : (fun g : ℂ => σ g Y) '' (((W.image φ : Finset ℂ) : Set ℂ) \ {φ i}) =
          Yv '' ((W : Set (Fin n → ℤ)) \ {i}) := by
        ext x
        simp only [mem_image, mem_sdiff, Finset.coe_image, mem_singleton_iff, Finset.mem_coe, Yv]
        constructor
        · rintro ⟨g, ⟨⟨u, hu, rfl⟩, hne⟩, rfl⟩
          exact ⟨u, ⟨hu, fun h' => hne (h' ▸ rfl)⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
          exact ⟨φ u, ⟨⟨u, hu, rfl⟩, fun h' => hne (hinj h')⟩, rfl⟩
      rw [hset] at h
      exact h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hg'
      have hne : u ≠ u' := fun h' => hgg' (h' ▸ rfl)
      exact not_not.1 (hV u (hW hu) u' (hW hu') hne)
  have hshift : ∀ (J : Finset (Fin n → ℤ)) (v w : Fin n → ℤ),
      IsAlgebraic (Algebra.adjoin (Kt emb) (Yv '' (J : Set (Fin n → ℤ)))) (Yv v) →
      IsAlgebraic (Algebra.adjoin (Kt emb)
        (Yv '' ((fun x => x + w) '' (J : Set (Fin n → ℤ))))) (Yv (v + w)) := by
    intro J v w h
    have hmul : ∀ u, σ (φ w) (Yv u) = Yv (u + w) := by
      intro u
      simp only [Yv]
      rw [shift_add hσ _ _ Y hYR, hφ, add_comm]
    rw [← hmul v]
    refine isAlgebraic_subalgebra_map _ _ (σ (φ w) : Ω →+* Ω) (σ (φ w)).injective ?_ h
    intro a ha
    have ha' : a ∈ (Algebra.adjoin (Kt emb) (Yv '' (J : Set (Fin n → ℤ)))).toSubring := ha
    rw [Algebra.adjoin_eq_ring_closure] at ha'
    have hle : Subring.closure (range (algebraMap (Kt emb) Ω) ∪ Yv '' (J : Set (Fin n → ℤ))) ≤
        (Algebra.adjoin (Kt emb) (Yv '' ((fun x => x + w) '' (J : Set (Fin n → ℤ))))).toSubring.comap
          (σ (φ w) : Ω →+* Ω) := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨k, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp only [SetLike.mem_coe, Subring.mem_comap, RingEquiv.coe_toRingHom]
        have hk : σ (φ w) (algebraMap (Kt emb) Ω k) =
            algebraMap (Kt emb) Ω ⟨_, shift_Kt hemb hσ (φ w) k.2⟩ := rfl
        rw [hk]
        exact Subalgebra.algebraMap_mem _ _
      · simp only [SetLike.mem_coe, Subring.mem_comap, RingEquiv.coe_toRingHom]
        rw [hmul u]
        exact Algebra.subset_adjoin ⟨u + w, ⟨u, hu, rfl⟩, rfl⟩
    exact hle ha'
  exact algebraicIndependent_of_disjoint Yv R hR (U.card * U.card) hc hdisj hshift

/-- **Theorem `shifts`(2).** -/
theorem shifts_two (hemb : Function.Injective emb) {σ : ℂ → Ω ≃+* Ω} (hσ : IsShift emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) :
    AlgebraicIndependent (ThmE.Transc.Rbar emb) (fun b : ℂ => σ b Y) := by
  refine ThmE.Transc.transc_two_uncond emb hemb (fun b => shift_Mf hemb hσ b hYM) ?_
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  set t' : Set (Multiplicative ℂ) := Multiplicative.ofAdd '' t
  have : Finite t' := (ht.image _).to_subtype
  set B := Subgroup.closure t'
  have htf : ∀ x ∈ B, ∀ k : ℕ, k ≠ 0 → x ^ k = 1 → x = 1 := by
    intro x _ k hk hx
    have h1 : (k : ℂ) * Multiplicative.toAdd x = 0 := by
      rw [← nsmul_eq_mul, ← toAdd_pow, hx, toAdd_one]
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (by exact_mod_cast h) hk
    · exact Multiplicative.toAdd.injective (h.trans toAdd_one.symm)
  obtain ⟨n, φ, hφ, hinj, hsurj⟩ := exists_lattice B htf
  set φ' : (Fin n → ℤ) → ℂ := fun v => Multiplicative.toAdd (φ v)
  have hφ' : ∀ v w, φ' (v + w) = φ' v + φ' w := fun v w => by
    simp only [φ', hφ, toAdd_mul]
  have hinj' : Function.Injective φ' := fun v w h => hinj (Multiplicative.toAdd.injective h)
  have hind := shift_lattice hemb hσ hYM hYK φ' hφ' hinj'
  choose ψ hψ using fun i : t =>
    hsurj (Multiplicative.ofAdd i.1) (Subgroup.subset_closure ⟨i.1, i.2, rfl⟩)
  have hψ' : ∀ i : t, φ' (ψ i) = i.1 := fun i => by
    simp only [φ', hψ i, toAdd_ofAdd]
  have hψinj : Function.Injective ψ := fun i j h =>
    Subtype.ext (by rw [← hψ' i, ← hψ' j, h])
  have := hind.comp ψ hψinj
  convert this using 1
  funext i
  simp only [Function.comp_apply, hψ']

end SemialgMoments.Shifts

end
