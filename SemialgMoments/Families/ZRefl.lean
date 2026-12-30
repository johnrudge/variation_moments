module

public import SemialgMoments.Families.KrullInter
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A normal finite extension is reflexive

**`ZRefl.refl`**: let `S` be a noetherian normal domain, finite and torsion-free over a noetherian
normal domain `P`, with fraction fields `L ⊇ K`. If `ℓ ∈ L` has `φ ℓ ∈ P` for every `K`-linear
`φ : L → K` with `φ(S) ⊆ P`, then `ℓ ∈ S`. (Krull for `S`, going-down, and freeness of `S` over the
DVRs `P_{P'}`.)
-/

@[expose] public section
noncomputable section

namespace ZRefl

variable {P S K L : Type*} [CommRing P] [IsDomain P] [CommRing S] [IsDomain S] [Algebra P S]
  [Field K] [Algebra P K] [IsFractionRing P K] [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra K L] [Algebra P L] [IsScalarTower P K L] [IsScalarTower P S L]

/-- `φ` lies in the dual lattice of `S`. -/
def InDual (S : Type*) [CommRing S] [Algebra S L] (φ : L →ₗ[K] K) : Prop :=
  ∀ s : S, ∃ p : P, algebraMap P K p = φ (algebraMap S L s)

omit [IsScalarTower P K L] [IsScalarTower P S L] in
theorem memLoc_add (𝔓 : Ideal S) [𝔓.IsPrime] {x y : L} (hx : KrullInter.MemLoc 𝔓 x)
    (hy : KrullInter.MemLoc 𝔓 y) : KrullInter.MemLoc 𝔓 (x + y) := by
  obtain ⟨a, s, hs, hx⟩ := hx
  obtain ⟨a', s', hs', hy⟩ := hy
  refine ⟨a * s' + a' * s, s * s', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs hs', ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]; ring

/-- The contraction of a height-one prime has height one. -/
theorem height_comap_eq_one [IsNoetherianRing P] [IsNoetherianRing S] [IsIntegrallyClosed P] [Algebra.IsIntegral P S]
    [FaithfulSMul P S] (𝔓 : Ideal S) [𝔓.IsPrime] (h1 : 𝔓.height = 1) :
    (𝔓.comap (algebraMap P S)).height = 1 := by
  set P' := 𝔓.comap (algebraMap P S)
  haveI : 𝔓.LiesOver P' := ⟨rfl⟩
  have hle : P'.height ≤ 1 := by
    rw [← h1, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P' 𝔓]; exact le_self_add
  have hne : P' ≠ ⊥ := by
    have h𝔓 : 𝔓 ≠ ⊥ := fun h => by
      rw [← Ideal.height_eq_zero_iff_eq_bot] at h; rw [h] at h1; exact zero_ne_one h1
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔓
    exact Ideal.under_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  have h0 : P'.height ≠ 0 := fun h => hne (Ideal.height_eq_zero_iff_eq_bot.1 h)
  -- `ℕ∞` arithmetic
  rcases (show P'.height = 0 ∨ P'.height = 1 by
    revert hle h0; generalize P'.height = n; intro hle h0
    match n with
    | ⊤ => exact absurd hle (by decide)
    | (n : ℕ) =>
      have : n ≤ 1 := by exact_mod_cast hle
      interval_cases n <;> simp) with h | h
  · exact absurd h h0
  · exact h

/-- Finitely many elements with denominators outside `P'` have a common denominator. -/
theorem common_denom {ι : Type*} (P' : Ideal P) [P'.IsPrime] (t : Finset ι) (y : ι → K)
    (h : ∀ g ∈ t, ∃ d a : P, d ∉ P' ∧ algebraMap P K d * y g = algebraMap P K a) :
    ∃ D : P, D ∉ P' ∧ ∀ g ∈ t, ∃ a : P, algebraMap P K D * y g = algebraMap P K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, fun h1 => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1),
      fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g0 t hg0 ih =>
    obtain ⟨D, hD, hDt⟩ := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
    obtain ⟨d, a, hd, hda⟩ := h g0 (Finset.mem_insert_self _ _)
    refine ⟨D * d, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hD hd, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨D * a, by rw [map_mul, map_mul, mul_assoc, hda]⟩
    · obtain ⟨a', ha'⟩ := hDt g hg
      exact ⟨a' * d, by rw [map_mul, map_mul, mul_right_comm, ha']⟩

/-- **Reflexivity.** -/
theorem refl [IsNoetherianRing P] [IsNoetherianRing S] [IsIntegrallyClosed P] [IsIntegrallyClosed S]
    [Algebra.IsIntegral P S] [FaithfulSMul P S] [Module.Finite P S] (ℓ : L)
    (hℓ : ∀ φ : L →ₗ[K] K, InDual (P := P) S φ → ∃ p : P, algebraMap P K p = φ ℓ) :
    ∃ s : S, algebraMap S L s = ℓ := by
  classical
  apply KrullInter.mem_of_forall_height_one (A := S) (K := L) ℓ
  intro 𝔓 h𝔓 h1
  set P' := 𝔓.comap (algebraMap P S) with hP'
  haveI hP'p : P'.IsPrime := Ideal.comap_isPrime (algebraMap P S) 𝔓
  have hP'1 : P'.height = 1 := height_comap_eq_one 𝔓 h1
  have hle : P'.primeCompl ≤ nonZeroDivisors P := P'.primeCompl_le_nonZeroDivisors
  let R : Subalgebra P K := Localization.subalgebra.ofField K P'.primeCompl hle
  have memR : ∀ x : K, x ∈ R ↔ ∃ (a d : P) (_ : d ∈ P'.primeCompl),
      x = algebraMap P K a * (algebraMap P K d)⁻¹ := fun x => Iff.rfl
  have memR' : ∀ x : K, x ∈ R → ∃ d a : P, d ∉ P' ∧ algebraMap P K d * x = algebraMap P K a := by
    intro x hx
    obtain ⟨a, d, hd, rfl⟩ := (memR x).1 hx
    have hd0 : algebraMap P K d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle hd)
    exact ⟨d, a, hd, by field_simp⟩
  -- `R` is a PID
  haveI := KrullInter.dvr_of_height_one P' hP'1
  haveI : IsLocalization P'.primeCompl R := Localization.subalgebra.isLocalization_ofField K _ hle
  let e : Localization.AtPrime P' ≃ₐ[P] R := IsLocalization.algEquiv P'.primeCompl _ _
  haveI : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  -- the lattice `M`
  let M : Submodule R L := Submodule.span R (Set.range (algebraMap S L))
  have smulR : ∀ (r : R) (x : L), r • x = algebraMap K L r * x := fun r x => by
    rw [Subalgebra.smul_def, Algebra.smul_def]
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := P) (M := S)
  have hspan : ∀ s : S, algebraMap S L s ∈ Submodule.span R (algebraMap S L '' (t : Set S)) := by
    intro s
    have hs : s ∈ Submodule.span P (t : Set S) := by rw [ht]; trivial
    induction hs using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul p x _ hx =>
      have : algebraMap S L (p • x) = (algebraMap P R p) • algebraMap S L x := by
        rw [smulR, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply P K L]
        rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  have hMfg : M.FG := by
    refine ⟨t.image (algebraMap S L), le_antisymm ?_ ?_⟩
    · rw [Finset.coe_image]; exact Submodule.span_mono (Set.image_subset_range _ _)
    · rw [Finset.coe_image]; exact Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hspan s)
  haveI : Module.Finite R M := Module.Finite.iff_fg.2 hMfg
  haveI : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R K L
  let b := Module.Free.chooseBasis R M
  let ι := Module.Free.ChooseBasisIndex R M
  let v : ι → L := fun i => (b i : L)
  have hliR : LinearIndependent R v := b.linearIndependent.map' M.subtype M.ker_subtype
  have hli : LinearIndependent K v := (LinearIndependent.iff_fractionRing R K).1 hliR
  have hvM : ∀ m : M, (m : L) = ∑ i, (b.repr m i) • v i := by
    intro m
    have h := congrArg Subtype.val (b.sum_repr m)
    rw [Submodule.coe_sum] at h
    rw [← h]; rfl
  set W : Submodule K L := Submodule.span K (Set.range v)
  have hMW : ∀ m : M, (m : L) ∈ W := by
    intro m; rw [hvM m]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSM : ∀ s : S, algebraMap S L s ∈ M := fun s => Submodule.subset_span ⟨s, rfl⟩
  -- Claim 1: `ℓ ∈ W`.
  have hP'ne : P' ≠ ⊥ := fun h => by
    rw [h, Ideal.height_bot] at hP'1; exact zero_ne_one hP'1
  have h1W : ℓ ∈ W := by
    by_contra hW
    obtain ⟨f, hf, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hW inferInstance
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP'ne
    have hpK : algebraMap P K p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective P K)).2 hp0
    set c := (algebraMap P K p * f ℓ)⁻¹
    obtain ⟨q, hq⟩ := hℓ (c • f) (fun s => ⟨0, by
      have : f (algebraMap S L s) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (hMW ⟨_, hSM s⟩)
        rw [hfW] at this; exact this
      simp [this]⟩)
    have : algebraMap P K (q * p) = 1 := by
      rw [map_mul, hq, LinearMap.smul_apply, smul_eq_mul]
      simp only [c]; field_simp
    have hu : IsUnit p := IsUnit.of_mul_eq_one q
      ((IsFractionRing.injective P K) (by rw [mul_comm, this, map_one]))
    exact (Ideal.IsPrime.ne_top ‹_›) (Ideal.eq_top_of_isUnit_mem _ hp hu)
  -- Claim 2: dual basis functionals.
  let bW := Module.Basis.span hli
  have hφ : ∀ i, ∃ φ : L →ₗ[K] K, ∀ j, φ (v j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (bW.coord i)
    refine ⟨g, fun j => ?_⟩
    have h := LinearMap.congr_fun hg (bW j)
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h, Finsupp.single_apply]
  choose φ hφ using hφ
  have hφM : ∀ i (m : M), φ i m = (b.repr m i : K) := by
    intro i m
    rw [hvM m, map_sum]
    simp_rw [Subalgebra.smul_def, map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  -- Claim 3: `φ i ℓ ∈ R`.
  have h3 : ∀ i, φ i ℓ ∈ R := by
    intro i
    obtain ⟨D, hD, hDt⟩ := common_denom P' t (fun g => φ i (algebraMap S L g))
      (fun g _ => memR' _ (by rw [hφM i ⟨_, hSM g⟩]; exact (b.repr _ i).2))
    obtain ⟨q, hq⟩ := hℓ (algebraMap P K D • φ i) (by
      intro s
      have hs : s ∈ Submodule.span P (t : Set S) := by rw [ht]; trivial
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha⟩ := hDt x hx
        exact ⟨a, by rw [LinearMap.smul_apply, smul_eq_mul, ha]⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨a', ha'⟩ := hy
        exact ⟨a + a', by rw [map_add, ha, ha', map_add, map_add]⟩
      | smul p x _ hx =>
        obtain ⟨a, ha⟩ := hx
        refine ⟨p * a, ?_⟩
        have e : algebraMap S L (p • x) = (algebraMap P K p) • algebraMap S L x := by
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
            IsScalarTower.algebraMap_apply P K L, Algebra.smul_def]
        rw [map_mul, e, map_smul, ← ha, smul_eq_mul])
    have hD0 : algebraMap P K D ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle hD)
    refine (memR _).2 ⟨q, D, hD, ?_⟩
    rw [hq, LinearMap.smul_apply, smul_eq_mul]; field_simp
  -- Claim 4: `ℓ ∈ M`.
  have h4 : ℓ ∈ M := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1W
    have hci : ∀ i, φ i ℓ = c i := by
      intro i
      rw [← hc, map_sum]
      simp_rw [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']; simp
    rw [← hc]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have : c i • v i = (⟨c i, hci i ▸ h3 i⟩ : R) • v i := by rw [Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ (b i).2
  -- Claim 5: `M ⊆ S_𝔓`.
  have h5 : ∀ x ∈ M, KrullInter.MemLoc 𝔓 x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨s, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | zero => exact ⟨0, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h),
        by simp⟩
    | add x y _ _ hx hy => exact memLoc_add 𝔓 hx hy
    | smul r x _ hx =>
      obtain ⟨a', s', hs', hx'⟩ := hx
      obtain ⟨d, a, hd, hda⟩ := memR' r r.2
      refine ⟨algebraMap P S a * a', algebraMap P S d * s',
        fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hd hs', ?_⟩
      rw [smulR, map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, ← hx', IsScalarTower.algebraMap_apply P K L,
        IsScalarTower.algebraMap_apply P K L a, ← hda, map_mul]
      ring
  exact h5 ℓ h4

end ZRefl
