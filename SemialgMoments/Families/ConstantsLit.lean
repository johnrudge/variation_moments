module

public import SemialgMoments.Families.Sep8

/-!
# Lemma constants, as stated

Inside `ℂ((t))`, with `K = ℂ(t)` (`KL`), `K₀ = 𝔸(t)` (`K0L`) and `𝔸((t))` (`algL`, a subfield):
for `y_i ∈ 𝔸((t))`, `trdeg_K K(y) = trdeg_{K₀} K₀(y)`, and `K ∩ 𝔸((t)) = K₀`. The first sentence
of the lemma is `constants_first` (Families/Sep8).
-/

@[expose] public section
noncomputable section

open Set Polynomial
open scoped Classical

namespace SemialgMoments.ThmE

/-- The coefficient map `𝔸((t)) → ℂ((t))`. -/
def algMapL : LaurentSeries 𝔸 →+* LaurentSeries ℂ where
  toFun z := z.map (algebraMap 𝔸 ℂ)
  map_one' := HahnSeries.map_one (algebraMap 𝔸 ℂ : 𝔸 →*₀ ℂ)
  map_mul' x y := HahnSeries.map_mul (algebraMap 𝔸 ℂ).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap 𝔸 ℂ : ZeroHom 𝔸 ℂ)
  map_add' x y := HahnSeries.map_add (algebraMap 𝔸 ℂ : 𝔸 →+ ℂ)

theorem algMapL_mem (z : LaurentSeries 𝔸) : algMapL z ∈ algL := fun n =>
  mem_algebraicClosure_iff.1 (z.coeff n).2

theorem algL_preimage {x : LaurentSeries ℂ} (hx : x ∈ algL) : ∃ z, algMapL z = x := by
  refine ⟨⟨fun n => ⟨x.coeff n, mem_algebraicClosure_iff.2 (hx n)⟩, ?_⟩, ?_⟩
  · refine x.isPWO_support.mono fun n hn => ?_
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h; apply hn; exact Subtype.ext h
  · ext n; rfl

theorem algL_inv {x : LaurentSeries ℂ} (hx : x ∈ algL) : x⁻¹ ∈ algL := by
  obtain ⟨z, rfl⟩ := algL_preimage hx
  rw [← map_inv₀]; exact algMapL_mem _

/-- `𝔸((t))` is a field. -/
def algF : Subfield (LaurentSeries ℂ) :=
  { algL with inv_mem' := fun _ hx => algL_inv hx }

/-- `K = ℂ(t)` inside `ℂ((t))`. -/
def KL : Subfield (LaurentSeries ℂ) := Subfield.closure (Set.range polyL)

/-- `K₀ = 𝔸(t)` inside `ℂ((t))`. -/
def K0L : Subfield (LaurentSeries ℂ) :=
  Subfield.closure (polyL '' {p | ∀ m, IsAlgebraic ℚ (p.coeff m)})

theorem K0L_le_KL : K0L ≤ KL := Subfield.closure_mono (image_subset_range _ _)

theorem K0L_le_algF : K0L ≤ algF :=
  Subfield.closure_le.2 (by rintro _ ⟨p, hp, rfl⟩; exact polyL_mem_algL hp)

theorem polyL_mem_K0L {p : ℂ[X]} (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) : polyL p ∈ K0L :=
  Subfield.subset_closure ⟨p, hp, rfl⟩

theorem KL_frac {x : LaurentSeries ℂ} (hx : x ∈ KL) :
    ∃ p q : ℂ[X], polyL q ≠ 0 ∧ x = polyL p / polyL q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hR : Subring.closure (Set.range polyL) = polyL.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hR] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  by_cases hq : polyL q = 0
  · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [hq, div_zero, map_zero, zero_div]⟩
  · exact ⟨p, q, hq, rfl⟩

/-- **Lemma constants**, last clause: `K ∩ 𝔸((t)) = K₀`. -/
theorem constants_inter : (KL : Set (LaurentSeries ℂ)) ∩ algL = K0L := by
  ext x
  refine ⟨fun ⟨hK, hA⟩ => ?_, fun h => ⟨K0L_le_KL h, K0L_le_algF h⟩⟩
  obtain ⟨g, f, hf, rfl⟩ := KL_frac hK
  have hrel : ∑ i : Fin 2, polyL (![f, -g] i) * ![polyL g / polyL f, 1] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, mul_one]
    field_simp
    ring
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨s, hsalg, hne, hsrel⟩ := relation_alg ![polyL g / polyL f, 1]
    (Fin.forall_fin_two.2 ⟨hA, fun n => (algL.one_mem : (1 : LaurentSeries ℂ) ∈ algL) n⟩)
    ![f, -g] hrel ⟨0, by simpa using hf0⟩
  rw [Fin.sum_univ_two] at hsrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one] at hsrel
  have hs0 : polyL (s 0) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hsrel
    obtain ⟨i, hi⟩ := hne
    have h1 : s 1 = 0 := polyL_injective (hsrel.trans (map_zero polyL).symm)
    have h0' : s 0 = 0 := polyL_injective (h0.trans (map_zero polyL).symm)
    fin_cases i <;> simp_all
  have : polyL g / polyL f = -polyL (s 1) / polyL (s 0) := by
    rw [eq_div_iff hs0]; linear_combination hsrel
  show polyL g / polyL f ∈ K0L
  rw [this]
  exact div_mem (neg_mem (polyL_mem_K0L (hsalg 1))) (polyL_mem_K0L (hsalg 0))

/-- `𝔸((t))` and `K` are linearly disjoint over `K₀`. -/
theorem ld_L : (asIF K0L algF K0L_le_algF).LinearDisjoint (asIF K0L KL K0L_le_KL) := by
  apply linearDisjoint_of_fin
  intro r x hxA hxi
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨B, hB, hB0, hBg⟩ := Concrete.clear_denoms polyL.range Finset.univ
    (fun i => (g i : LaurentSeries ℂ)) (fun i => by
      obtain ⟨p, q, hq, h⟩ := KL_frac (g i).2
      exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hq, h⟩)
  choose p hp using fun i => hBg i (Finset.mem_univ _)
  have hrel : ∑ i, polyL (p i) * x i = 0 := by
    simp only [hp]
    have : ∑ i, B * (g i : LaurentSeries ℂ) * x i = B * ∑ i, g i • x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_assoc]; rfl
    rw [this, hg, mul_zero]
  by_contra hgi
  have hpi : p i ≠ 0 := by
    intro h0; apply hgi
    have : B * (g i : LaurentSeries ℂ) = 0 := by rw [← hp i, h0, map_zero]
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_left hB0)
  obtain ⟨s, hsalg, ⟨i1, hi1⟩, hsrel⟩ := relation_alg x (fun j => hxA j) p hrel ⟨i, hpi⟩
  rw [Fintype.linearIndependent_iff] at hxi
  have h3 := hxi (fun j => ⟨polyL (s j), polyL_mem_K0L (hsalg j)⟩) hsrel i1
  have h5 : polyL (s i1) = 0 := congrArg Subtype.val h3
  exact hi1 (polyL_injective (h5.trans (map_zero polyL).symm))

instance : CharZero (LaurentSeries ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective

theorem indep_K_of_K0 {ι : Type*} (w : ι → LaurentSeries ℂ) (hw : ∀ a, w a ∈ algL)
    (h : AlgebraicIndependent K0L w) : AlgebraicIndependent KL w :=
  constants_alg_of_ld K0L_le_algF K0L_le_KL ld_L w hw h

theorem indep_K0_of_K {ι : Type*} {w : ι → LaurentSeries ℂ} (h : AlgebraicIndependent KL w) :
    AlgebraicIndependent K0L w := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hinj : Function.Injective (Subfield.inclusion K0L_le_KL) := 
    (Subfield.inclusion K0L_le_KL).injective
  refine MvPolynomial.map_injective _ hinj ?_
  rw [map_zero]
  refine h _ ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [MvPolynomial.aeval_def] at hp
  exact hp

theorem card_le_trdeg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {ι : Type} (y : ι → Ω)
    (t : Finset ι) (ht : AlgebraicIndepOn k y (t : Set ι)) :
    (t.card : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range y)) := by
  let I := IntermediateField.adjoin k (Set.range y)
  let x : ↥(t : Set ι) → I := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := AlgebraicIndependent.of_comp I.val ht
  have := hx.cardinalMk_le_trdeg
  simpa using this

theorem trdeg_eq_card {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {ι : Type} (y : ι → Ω)
    (s : Finset ι) (hind : AlgebraicIndepOn k y (s : Set ι))
    (halg : ∀ ℓ ∈ IntermediateField.adjoin k (Set.range y),
      IsAlgebraic (Algebra.adjoin k (y '' (s : Set ι))) ℓ) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range y)) = s.card := by
  set I := IntermediateField.adjoin k (Set.range y) with hI
  let x : ↥(s : Set ι) → I := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := AlgebraicIndependent.of_comp I.val hind
  have hb : IsTranscendenceBasis k x := by
    rw [hx.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun a => ?_⟩
    set R := Algebra.adjoin k (Set.range x)
    have hmap : R.map I.val = Algebra.adjoin k (y '' (s : Set ι)) := by
      rw [AlgHom.map_adjoin]; congr 1
      ext z; simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    have h : IsAlgebraic (R.map I.val) (I.val a) := by rw [hmap]; exact halg a a.2
    let e := Subalgebra.equivMapOfInjective R I.val Subtype.val_injective
    exact (isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv I.val.toRingHom Subtype.val_injective
      (by ext r; rfl)).1 h
  rw [← hb.cardinalMk_eq_trdeg]; simp

/-- **Lemma constants**, middle clause: for `y_i ∈ 𝔸((t))`, `trdeg_K K(y) = trdeg_{K₀} K₀(y)`. -/
theorem constants_trdeg {c : ℕ} (y : Fin c → LaurentSeries ℂ) (hy : ∀ i, y i ∈ algL) :
    Algebra.trdeg KL (IntermediateField.adjoin KL (Set.range y)) =
      Algebra.trdeg K0L (IntermediateField.adjoin K0L (Set.range y)) := by
  obtain ⟨s, hs, hsalg⟩ := exists_trBasis_finset (k := K0L) y
  obtain ⟨s', hs', hs'alg⟩ := exists_trBasis_finset (k := KL) y
  have h1 : (s.card : Cardinal) ≤ s'.card := by
    have := card_le_trdeg (k := KL) y s (indep_K_of_K0 _ (fun a => hy a) hs)
    rwa [trdeg_eq_card y s' hs' hs'alg] at this
  have h2 : (s'.card : Cardinal) ≤ s.card := by
    have := card_le_trdeg (k := K0L) y s' (indep_K0_of_K hs')
    rwa [trdeg_eq_card y s hs hsalg] at this
  rw [trdeg_eq_card y s' hs' hs'alg, trdeg_eq_card y s hs hsalg]
  exact le_antisymm h2 h1

end SemialgMoments.ThmE

end
