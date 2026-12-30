module

public import SemialgMoments.Shifts.DilTransc
public import SemialgMoments.Shifts.Count
public import SemialgMoments.Shifts.GroupRed

/-!
# Theorem `shifts`(1)

`shifts_one`: for `Y ∈ 𝔐 ∖ K` and a torsion free subgroup `A ⊆ ℂˣ`, the dilations `Y(a t)`,
`a ∈ A`, are algebraically independent over the algebraic closure of `ℜ`. The dilations are a
family `σ a` of automorphisms of `Ω` with `σ a (emb p) = emb (p(a t))` (`IsDil`).

Finitely many `a` generate a lattice `ℤⁿ` (`exists_lattice`); on it the counting argument
`algebraicIndependent_of_disjoint` applies, with the disjoint-sets step `dil_transc`, and
`transc_two_uncond` passes from `K` to the algebraic closure of `ℜ`.
-/

@[expose] public section
noncomputable section

open Set
open scoped PowerSeries
open SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] {emb : ℂ⟦X⟧ →ₐ[ℂ] Ω}

/-- Independence over `K` on a lattice of dilations. -/
theorem dil_lattice (hemb : Function.Injective emb) {σ : ℂˣ → Ω ≃+* Ω} (hσ : IsDil emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) {n : ℕ} (φ : (Fin n → ℤ) → ℂˣ)
    (hφ : ∀ v w, φ (v + w) = φ v * φ w) (hinj : Function.Injective φ) :
    AlgebraicIndependent (Kt emb) (fun v => σ (φ v) Y) := by
  classical
  obtain ⟨G₀, Sg, hSg, ρ₀, -, hρ₀, hP, hY, H⟩ := uni_mf hYM
  have hYR : Y ∈ Rg emb := Mf_le_Rg hYM
  set Sp : Set ℂ := Sg \ {0}
  have hSp : Sp.Finite := hSg.sdiff
  set S : ℂˣ → Set ℂ := fun g => dilS (g : ℂ) Sp
  set Yv : (Fin n → ℤ) → Ω := fun v => σ (φ v) Y with hYv
  set R : (Fin n → ℤ) → (Fin n → ℤ) → Prop := fun v v' => ¬ Disjoint (S (φ v)) (S (φ v'))
  have hR : Symmetric R := fun v v' h h' => h h'.symm
  set F := hSp.toFinset
  have hc : ∀ v, ∃ T : Finset (Fin n → ℤ), T.card ≤ F.card * F.card ∧
      ∀ v', v' ≠ v → R v v' → v' ∈ T := by
    intro v
    set D : Finset ℂ := (F ×ˢ F).image fun p => (φ v : ℂ) * (p.2 / p.1)
    have hinj' : Set.InjOn (fun v' => (φ v' : ℂ)) ((fun v' => (φ v' : ℂ)) ⁻¹' (D : Set ℂ)) :=
      fun a _ b _ h => hinj (Units.ext h)
    refine ⟨D.preimage _ hinj', ?_, fun v' _ hR' => ?_⟩
    · calc (D.preimage _ hinj').card ≤ D.card :=
            Finset.card_le_card_of_injOn (fun v' => (φ v' : ℂ))
              (fun a ha => by simpa using ha) (fun a _ b _ h => hinj (Units.ext h))
        _ ≤ (F ×ˢ F).card := Finset.card_image_le
        _ = F.card * F.card := Finset.card_product _ _
    · rw [Finset.mem_preimage]
      obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hR'
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hz1.2 (by simp)
      have hne : (φ v : ℂ) * z ≠ 0 := mul_ne_zero (φ v).ne_zero hz0
      refine Finset.mem_image.2 ⟨((φ v : ℂ) * z, (φ v' : ℂ) * z), ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨hSp.mem_toFinset.2 hz1, hSp.mem_toFinset.2 hz2⟩
      · simp only
        field_simp
  have hdisj : ∀ V : Finset (Fin n → ℤ), (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ¬ R v v') →
      AlgebraicIndepOn (Kt emb) Yv (V : Set (Fin n → ℤ)) := by
    intro V hV
    refine indepOn_of_transcendental Yv V fun W hW i hi => ?_
    have h := dil_transc hemb hσ hYM hYK hρ₀ hP hY H (W.image φ) (fun g hg g' hg' hgg' => ?_)
      (Finset.mem_image_of_mem φ hi)
    · have hset : (fun g : ℂˣ => σ g Y) '' (((W.image φ : Finset ℂˣ) : Set ℂˣ) \ {φ i}) =
          Yv '' ((W : Set (Fin n → ℤ)) \ {i}) := by
        ext x
        simp only [mem_image, Set.mem_sdiff, Finset.coe_image, mem_singleton_iff, Finset.mem_coe, Yv]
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
      rw [dil_mul hσ _ _ Y hYR, hφ, mul_comm]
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
            algebraMap (Kt emb) Ω ⟨_, dil_Kt hσ (φ w) k.2⟩ := rfl
        rw [hk]
        exact Subalgebra.algebraMap_mem _ _
      · simp only [SetLike.mem_coe, Subring.mem_comap, RingEquiv.coe_toRingHom]
        rw [hmul u]
        exact Algebra.subset_adjoin ⟨u + w, ⟨u, hu, rfl⟩, rfl⟩
    exact hle ha'
  exact algebraicIndependent_of_disjoint Yv R hR (F.card * F.card) hc hdisj hshift

/-- **Theorem `shifts`(1).** -/
theorem shifts_one (hemb : Function.Injective emb) {σ : ℂˣ → Ω ≃+* Ω} (hσ : IsDil emb σ)
    {Y : Ω} (hYM : Y ∈ Mf emb) (hYK : Y ∉ Kt emb) (A : Subgroup ℂˣ)
    (hA : ∀ a ∈ A, ∀ n : ℕ, n ≠ 0 → a ^ n = 1 → a = 1) :
    AlgebraicIndependent (ThmE.Transc.Rbar emb) (fun a : A => σ a Y) := by
  refine ThmE.Transc.transc_two_uncond emb hemb (fun a => dil_Mf hσ a hYM) ?_
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  set t' : Set ℂˣ := Subtype.val '' t
  have : Finite t' := (ht.image _).to_subtype
  set B := Subgroup.closure t'
  have hBA : B ≤ A := (Subgroup.closure_le A).2 fun x ⟨a, _, hx⟩ => hx ▸ a.2
  obtain ⟨n, φ, hφ, hinj, hsurj⟩ := exists_lattice B fun x hx => hA x (hBA hx)
  have hind := dil_lattice hemb hσ hYM hYK φ hφ hinj
  choose ψ hψ using fun i : t => hsurj i.1.1 (Subgroup.subset_closure ⟨i.1, i.2, rfl⟩)
  have hψinj : Function.Injective ψ := fun i j h =>
    Subtype.ext (Subtype.ext (by rw [← hψ i, ← hψ j, h]))
  have := hind.comp ψ hψinj
  convert this using 1
  funext i
  simp only [Function.comp_apply, hψ]

end SemialgMoments.Shifts

end
