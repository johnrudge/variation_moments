module

public import SemialgMoments.ThmE.Analytic.SpecialAux

/-!
# Lemma special from Lemma complexdata

`cert_near`: for one list of families whose values at `c` are independent, the certificates of
independence hold at all nearby points of an algebraic set through `c` (in the coordinates of the
parameters and of the coefficients of the operators). `certIndep_of_complexData`: the hypothesis
`CertIndepHyp` of Lemma special follows from `ComplexDataHyp`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

theorem PF_polyOf {V : Type} {d : ℕ} (A : (V → ℂ) → Fin (d + 1) → ℂ)
    (hA : ∀ j, ∃ v, ∀ z, A z j = z v) :
    PF (univ : Set V) (fun z => ((polyOf (A z) : Polynomial ℂ) : ℂ⟦X⟧)) := by
  refine PF.congr (fun z => (coe_polyOf (A z)).symm) (PF.sum _ _ fun j _ => ?_)
  obtain ⟨v, hv⟩ := hA j
  refine PF.mul (PF.congr (fun z => by rw [hv z]) (PF.param (mem_univ v))) (PF.pow PF.X _)

/-- **Lemma special for one list**, at the point `c`, given the operators. -/
theorem cert_near (hC : ComplexDataHyp) (hemb : Function.Injective emb) {Param : Type}
    {κ : Type} [Fintype κ] (Y : κ → Fam Param) (c : Param → ℂ)
    (hY : LinearIndependent (Kt emb) (fun i => emb (fval c (Y i)))) {n : ℕ} (u : Fin n → Param)
    (hu : Function.Injective u) (hcov : ∀ i, ∀ p ∈ paramsF (Y i), ∃ j, u j = p) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (Z : Finset (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
      (∀ G ∈ Z, MvPolynomial.aeval (Sum.elim (c ∘ u) a) G = 0) ∧
      ∀ᶠ z in 𝓝 (Sum.elim (c ∘ u) a), (∀ G ∈ Z, MvPolynomial.aeval z G = 0) →
        Cert emb (fun i => emb (fval (extPt u z) (Y i))) := by
  -- the operators at `c`
  have hne : ∀ i, fval c (Y i) ≠ 0 := fun i h => hY.ne_zero i (by simp [h])
  choose ℓ P hℓ hlast hrel using fun i => exists_series_op hC c (Y i) (hne i)
  set d : ℕ := ∑ i, ∑ k, (P i k).natDegree
  have hd : ∀ i k, (P i k).natDegree ≤ d := fun i k =>
    (Finset.single_le_sum (f := fun k => (P i k).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, (P i k).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set a₀ : (i : κ) → Fin (ℓ i + 1) → Fin (d + 1) → ℂ := fun i k j => (P i k).coeff j
  have ha₀ : ∀ i k, polyOf (a₀ i k) = P i k := fun i k => polyOf_coeff_eq (hd i k)
  -- the auxiliary coordinates
  set Aux := Σ i : κ, Fin (ℓ i + 1) × Fin (d + 1)
  set e := Fintype.equivFin Aux
  set m := Fintype.card Aux
  set a : Fin m → ℂ := fun j => a₀ (e.symm j).1 (e.symm j).2.1 (e.symm j).2.2
  set z₀ : Fin n ⊕ Fin m → ℂ := Sum.elim (c ∘ u) a
  set A : (Fin n ⊕ Fin m → ℂ) → (i : κ) → Fin (ℓ i + 1) → Fin (d + 1) → ℂ :=
    fun z i k j => z (Sum.inr (e ⟨i, k, j⟩))
  have hA₀ : ∀ i, A z₀ i = a₀ i := fun i => by
    funext k j
    show a₀ (e.symm (e ⟨i, (k, j)⟩)).1 (e.symm (e ⟨i, (k, j)⟩)).2.1 (e.symm (e ⟨i, (k, j)⟩)).2.2 = _
    rw [Equiv.symm_apply_apply]
  have hAc : ∀ i k, Continuous fun z => A z i k :=
    fun i k => continuous_pi fun j => continuous_apply _
  -- the series
  set f : (Fin n ⊕ Fin m → ℂ) → κ → ℂ⟦X⟧ := fun z i => fval (extPt u z) (Y i)
  have hf₀ : ∀ i, f z₀ i = fval c (Y i) := fun i => fval_congr _ fun p hp => by
    obtain ⟨j, rfl⟩ := hcov i p hp
    rw [extPt_apply hu]; rfl
  -- the equations
  set G : κ → (Fin n ⊕ Fin m → ℂ) → ℂ⟦X⟧ :=
    fun i z => ∑ k, ((polyOf (A z i k) : Polynomial ℂ) : ℂ⟦X⟧) * dt k (f z i)
  have hGPF : ∀ i, PF ((Finset.univ : Finset (Fin n ⊕ Fin m)) : Set (Fin n ⊕ Fin m)) (G i) := by
    intro i
    rw [Finset.coe_univ]
    refine PF.sum _ _ fun k _ => PF.mul (PF_polyOf (fun z => A z i k) fun j => ⟨_, fun z => rfl⟩)
      (PF.deriv (PF.extPt u (PF.fval (Y i))) k)
  choose T hT1 hT2 using fun i => exists_finite_eqns (hGPF i)
  have hG₀ : ∀ i, G i z₀ = 0 := fun i => by
    simp only [G, hA₀, ha₀, hf₀]; exact hrel i
  refine ⟨m, a, Finset.univ.biUnion T, fun q hq => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hq
    exact (hT1 i q hi).2 z₀ (hG₀ i)
  set Zs := {z : Fin n ⊕ Fin m → ℂ | ∀ q ∈ Finset.univ.biUnion T, MvPolynomial.aeval z q = 0}
  have hGZ : ∀ z ∈ Zs, ∀ i, G i z = 0 := fun z hz i =>
    hT2 i z fun q hq => hz q (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hq⟩)
  suffices H : ∀ᶠ z in 𝓝[Zs] z₀, Cert emb (fun i => emb (f z i)) from
    eventually_nhdsWithin_iff.1 H
  set l := 𝓝[Zs] z₀
  -- uniform bounds
  choose C₁ R₁ hR₁ hB using fun i => lgb_fval (Y i) (extPt u z₀)
  set C : ℝ := ∑ i, |C₁ i|
  set R : ℝ := ∑ i, R₁ i + 1
  have hR0 : 0 ≤ R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (zero_le_one.trans (hR₁ i)); linarith
  have hRpos : 0 < R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (zero_le_one.trans (hR₁ i)); linarith
  have hBz : ∀ᶠ z in 𝓝 z₀, ∀ i, GBnd C R (f z i) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [((continuous_extPt u).tendsto z₀).eventually (hB i)] with z hz
    refine hz.mono ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C₁ i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (zero_le_one.trans (hR₁ i)) ?_
    have := Finset.single_le_sum (f := R₁) (fun j _ => zero_le_one.trans (hR₁ j))
      (Finset.mem_univ i)
    linarith
  have hf : ∀ᶠ z in l, ∀ i, GBnd C R (f z i) := hBz.filter_mono nhdsWithin_le_nhds
  have hf0 : ∀ i, GBnd C R (f z₀ i) := hBz.self_of_nhds
  have hc : ∀ i N, Tendsto (fun z => PowerSeries.coeff N (f z i)) l
      (𝓝 (PowerSeries.coeff N (f z₀ i))) := by
    intro i N
    obtain ⟨p, -, hp⟩ := PF.extPt (m := m) u (PF.fval (Y i)) N
    have : (fun z => PowerSeries.coeff N (f z i)) = fun z => MvPolynomial.aeval z p :=
      funext hp
    rw [this, hp z₀]
    exact ((cont_aeval' p).tendsto z₀).mono_left nhdsWithin_le_nhds
  have hrelz : ∀ᶠ z in l, ∀ i, ∑ k, ((polyOf (A z i k) : Polynomial ℂ) : ℂ⟦X⟧) * dt k (f z i) = 0 :=
    eventually_mem_nhdsWithin.mono fun z hz i => hGZ z hz i
  have hrel0 : ∀ i, ∑ k, ((polyOf (a₀ i k) : Polynomial ℂ) : ℂ⟦X⟧) * dt k (f z₀ i) = 0 :=
    fun i => by have := hG₀ i; simp only [G, hA₀] at this; exact this
  have ha : ∀ i k, Tendsto (fun z => A z i k) l (𝓝 (a₀ i k)) := fun i k => by
    have := ((hAc i k).tendsto z₀).mono_left (nhdsWithin_le_nhds (s := Zs))
    rwa [hA₀] at this
  -- the data of Lemma complexdata
  choose Sg hSg τ hτ hray H using fun i => hC Param c (Y i)
  obtain ⟨τm, hτm, hτle⟩ := exists_pos_le τ hτ
  set L : ℕ := ∑ i, ℓ i
  have hℓL : ∀ i, ℓ i ≤ L := fun i =>
    Finset.single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set ε : ℝ := min τm (1 / (2 ^ (L + 1) * R))
  have hε : 0 < ε := lt_min hτm (by positivity)
  set Rt : Set ℂ := ⋃ i, {w | (P i (Fin.last _)).eval w = 0}
  have hRt : Rt.Finite := finite_iUnion fun i => Polynomial.finite_setOfPred_isRoot (hlast i)
  set S' : Set ℂ := (⋃ i, Sg i) ∪ Rt
  have hS' : S'.Finite := (finite_iUnion hSg).union hRt
  obtain ⟨t₁, ht₁0, ht₁ε, ht₁S⟩ := exists_real_avoid hS' hε
  have ht₁τ : ∀ i, t₁ < τ i := fun i => ht₁ε.trans_le ((min_le_left _ _).trans (hτle i))
  have hnorm : ‖(t₁ : ℂ)‖ = t₁ := by rw [Complex.norm_real, Real.norm_of_nonneg ht₁0.le]
  have hsmall : ∀ q : ℕ, q ≤ L + 1 → ‖(t₁ : ℂ)‖ * (2 ^ q * R) < 1 := by
    intro q hq
    rw [hnorm]
    have h1 : t₁ < 1 / (2 ^ (L + 1) * R) := ht₁ε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    refine lt_of_le_of_lt ?_ h1
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR0) ht₁0.le
    exact pow_le_pow_right₀ (by norm_num) hq
  choose ρ hρ hW _ _ _ _ using fun i => H i t₁ ht₁0 (ht₁τ i)
  obtain ⟨r, hr, hrle⟩ := exists_pos_le (fun i => ρ i - ‖(t₁ : ℂ)‖) fun i => sub_pos.2 (hρ i)
  set ρ₀ := ‖(t₁ : ℂ)‖ + r
  have hρ₀ : ‖(t₁ : ℂ)‖ < ρ₀ := by linarith
  have hρ₀le : ∀ i, ρ₀ ≤ ρ i := fun i => by have := hrle i; linarith
  set fi : κ → CR (t₁ : ℂ) hS' ρ₀ hρ₀ := fun i =>
    ⟨fval c (Y i), CR_mono (hSg i) hS' (fun w hw => Or.inl (mem_iUnion.2 ⟨i, hw⟩)) hρ₀
      (CR_anti (hSg i) (hρ i) hρ₀ (hρ₀le i) (hW i))⟩
  obtain ⟨δ, hdet⟩ := exists_loops_det emb hS' hρ₀ hemb ht₁S fi hY
  refine stability emb hemb ℓ hℓ A a₀ ha f (fun i => f z₀ i) hR0 hf hf0 hc hrelz hrel0
    (fun i => hsmall _ (by have := hℓL i; omega)) (by simpa using hsmall 1 (by omega)) δ ?_
    (fun i => ((sumN hS' hρ₀ (fi i) : NR (t₁ : ℂ) hS') : O S' t₁)) ?_ hdet
  · intro i j t h
    rw [ha₀] at h
    exact (δ j).2 t (Or.inr (mem_iUnion.2 ⟨i, h⟩))
  · intro i
    rw [hf₀ i]
    exact sumN_spec hS' hρ₀ (fi i)

/-- **Lemma special from Lemma complexdata.** -/
theorem certIndep_of_complexData (hC : ComplexDataHyp) (hemb : Function.Injective emb) :
    CertIndepHyp emb := by
  intro Param ι ι' _ _ Y Y' c S hY hY'
  set T : Finset Param := S ∪ Finset.univ.biUnion (fun i => paramsF (Y i)) ∪
    Finset.univ.biUnion (fun i => paramsF (Y' i))
  set n := T.card
  set u : Fin n → Param := fun j => (T.equivFin.symm j : Param)
  have hu : Function.Injective u := fun j j' h => T.equivFin.symm.injective (Subtype.ext h)
  have hmem : ∀ p ∈ T, ∃ j, u j = p := fun p hp => ⟨T.equivFin ⟨p, hp⟩, by simp [u]⟩
  obtain ⟨m₁, a₁, Z₁, hZ₁, h₁⟩ := cert_near emb hC hemb Y c hY u hu fun i p hp =>
    hmem p (by simp only [T, Finset.mem_union, Finset.mem_biUnion]; exact Or.inl (Or.inr ⟨i, by simp, hp⟩))
  obtain ⟨m₂, a₂, Z₂, hZ₂, h₂⟩ := cert_near emb hC hemb Y' c hY' u hu fun i p hp =>
    hmem p (by simp only [T, Finset.mem_union, Finset.mem_biUnion]; exact Or.inr ⟨i, by simp, hp⟩)
  set ι₁ : Fin n ⊕ Fin m₁ → Fin n ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.castAdd m₂)
  set ι₂ : Fin n ⊕ Fin m₂ → Fin n ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.natAdd m₁)
  set a : Fin (m₁ + m₂) → ℂ := Fin.append a₁ a₂
  set z₀ : Fin n ⊕ Fin (m₁ + m₂) → ℂ := Sum.elim (c ∘ u) a
  have e₁ : z₀ ∘ ι₁ = Sum.elim (c ∘ u) a₁ := by
    funext x; rcases x with x | x
    · rfl
    · simp [z₀, ι₁, a, Fin.append_left]
  have e₂ : z₀ ∘ ι₂ = Sum.elim (c ∘ u) a₂ := by
    funext x; rcases x with x | x
    · rfl
    · simp [z₀, ι₂, a, Fin.append_right]
  have hc₁ : Continuous fun z : Fin n ⊕ Fin (m₁ + m₂) → ℂ => z ∘ ι₁ :=
    continuous_pi fun x => continuous_apply _
  have hc₂ : Continuous fun z : Fin n ⊕ Fin (m₁ + m₂) → ℂ => z ∘ ι₂ :=
    continuous_pi fun x => continuous_apply _
  set Z : Finset (MvPolynomial (Fin n ⊕ Fin (m₁ + m₂)) ℚ) :=
    Z₁.image (MvPolynomial.rename ι₁) ∪ Z₂.image (MvPolynomial.rename ι₂)
  have hZ : ∀ z : Fin n ⊕ Fin (m₁ + m₂) → ℂ, (∀ G ∈ Z, MvPolynomial.aeval z G = 0) ↔
      (∀ G ∈ Z₁, MvPolynomial.aeval (z ∘ ι₁) G = 0) ∧
        (∀ G ∈ Z₂, MvPolynomial.aeval (z ∘ ι₂) G = 0) := by
    intro z
    simp only [Z, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      exact ⟨fun G hG => by have := h _ (Or.inl ⟨G, hG, rfl⟩); rwa [MvPolynomial.aeval_rename] at this,
        fun G hG => by have := h _ (Or.inr ⟨G, hG, rfl⟩); rwa [MvPolynomial.aeval_rename] at this⟩
    · rintro ⟨h1, h2⟩ G (⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩)
      · rw [MvPolynomial.aeval_rename]; exact h1 G hG
      · rw [MvPolynomial.aeval_rename]; exact h2 G hG
  have hev : ∀ᶠ z in 𝓝 z₀, ((∀ G ∈ Z₁, MvPolynomial.aeval (z ∘ ι₁) G = 0) →
      Cert emb (fun i => emb (fval (extPt u (z ∘ ι₁)) (Y i)))) ∧
      ((∀ G ∈ Z₂, MvPolynomial.aeval (z ∘ ι₂) G = 0) →
      Cert emb (fun i => emb (fval (extPt u (z ∘ ι₂)) (Y' i)))) := by
    have k1 := (hc₁.tendsto z₀).eventually (p := fun w : Fin n ⊕ Fin m₁ → ℂ =>
      (∀ G ∈ Z₁, MvPolynomial.aeval w G = 0) → Cert emb (fun i => emb (fval (extPt u w) (Y i))))
      (by rw [e₁]; exact h₁)
    have k2 := (hc₂.tendsto z₀).eventually (p := fun w : Fin n ⊕ Fin m₂ → ℂ =>
      (∀ G ∈ Z₂, MvPolynomial.aeval w G = 0) → Cert emb (fun i => emb (fval (extPt u w) (Y' i))))
      (by rw [e₂]; exact h₂)
    exact k1.and k2
  refine ⟨n, m₁ + m₂, u, a, Z, interior {z | ((∀ G ∈ Z₁, MvPolynomial.aeval (z ∘ ι₁) G = 0) →
      Cert emb (fun i => emb (fval (extPt u (z ∘ ι₁)) (Y i)))) ∧
      ((∀ G ∈ Z₂, MvPolynomial.aeval (z ∘ ι₂) G = 0) →
      Cert emb (fun i => emb (fval (extPt u (z ∘ ι₂)) (Y' i))))},
    fun s hs => hmem s (by simp [T, hs]), isOpen_interior, mem_interior_iff_mem_nhds.2 hev,
    (hZ z₀).2 ⟨by rw [e₁]; exact hZ₁, by rw [e₂]; exact hZ₂⟩, fun z hz hzZ => ?_⟩
  obtain ⟨k1, k2⟩ := interior_subset hz
  obtain ⟨hz1, hz2⟩ := (hZ z).1 hzZ
  exact ⟨k1 hz1, k2 hz2⟩

end SemialgMoments.ThmE.Analytic
