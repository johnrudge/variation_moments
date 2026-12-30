module

public import SemialgMoments.Families.SACyl
public import SemialgMoments.Families.CxMap
public import SemialgMoments.Families.LevelStep

/-!
# Semialgebraic level-preserving triangulations and semialgebraic Hardt

Stage S8. **`LTPs n`**: the level-preserving triangulation of `LTP n` can be taken on a complex in
some `ℝᵐ` with a semialgebraic triangulation. Base case from `ltp_zero'`; the step is `ltp_succ`
with the semialgebraic bookkeeping (`cyl_rtri_of_Z_sa`, transport along `OmH` and along the linear
equivalence `eC : ℝᵐ × ℝ ≃ ℝᵐ⁺¹`). **`hardt_sa`**: the Hardt trivialisation over `(0, b)` is
semialgebraic jointly in `(t, y)`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- `ℝᵐ × ℝ ≃ ℝᵐ⁺¹`, `(x, t) ↦ (t, x)`. -/
def eC (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  ((LinearEquiv.prodComm ℝ (Fin m → ℝ) ℝ).trans
    (Fin.consLinearEquiv ℝ fun _ : Fin (m + 1) => ℝ)).toContinuousLinearEquiv

theorem eC_apply (m : ℕ) (z : (Fin m → ℝ) × ℝ) : eC m z = Fin.cons z.2 z.1 := rfl

theorem eC_symm_apply (m : ℕ) (y : Fin (m + 1) → ℝ) : (eC m).symm y = (Fin.tail y, y 0) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, eC_apply]
  exact (Fin.cons_self_tail y).symm

theorem sa_eC_symm (m : ℕ) : SA U ((eC m).symm : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) := by
  have : ((eC m).symm : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) = fun y => (Fin.tail y, y 0) :=
    funext (eC_symm_apply m)
  rw [this]; unfold Fin.tail; sadef

theorem sa_eC (m : ℕ) : SA U (eC m : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ)) := by
  have : (eC m : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ)) = fun z => Fin.cons z.2 z.1 :=
    funext (eC_apply m)
  rw [this]; sadef

theorem sa_space_prod {m : ℕ} {Q : Geometry.SimplicialComplex ℝ ((Fin m → ℝ) × ℝ)}
    (hQ : Q.faces.Finite) : SA U fun z => z ∈ Q.space := by
  have h := (sa_space (cxMap_faces_finite (e := eC m) hQ)).comp (sa_eC m)
  rw [space_cxMap] at h
  convert h using 2 with z
  simp

variable {m n : ℕ} {ι : Type*} {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}

/-- `cyl_rtri_of_Z` with a semialgebraic triangulation. -/
theorem cyl_rtri_of_Z_sa {Ψ : (Fin m → ℝ) → (Fin n → ℝ)} (hΨsa : SAOn K.space Ψ)
    {Z : Set ((Fin n → ℝ) × ℝ)} (hZsa : SA U fun z => z ∈ Z) (hK : K.faces.Finite) (hΨc : ContinuousOn Ψ K.space)
    (hΨi : InjOn Ψ K.space) {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {ρ : (Fin n → ℝ) → ℝ} (hρ : ∀ x ∈ K.space, ρ (Ψ x) = ℓ x)
    (hZ : IsClosed Z) (hfib : ∀ p ∈ K.space, {y | (Ψ p, y) ∈ Z}.Finite)
    {B : ℝ} (hB0 : 0 ≤ B) (hZB : ∀ w ∈ Z, |w.2| ≤ B) (kf : Finset (Fin m → ℝ) → ℕ)
    (hk : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, KEq (P := Zrel Z) (kf σ) (Ψ p))
    (hc : ∀ σ ∈ K.faces, ∀ j < kf σ, ContinuousOn (fun p => fr (Zrel Z) j (Ψ p)) (openSimplex σ))
    {S : Set ((Fin n → ℝ) × ℝ)} (hS : IsClosed S) (hbox : ∀ w ∈ S, ∃ x ∈ K.space, w.1 = Ψ x ∧ |w.2| ≤ B)
    {T : ι → Set ((Fin n → ℝ) × ℝ)}
    (hSf : ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ S} ⊆ {y | (Ψ p, y) ∈ Z})
    (hTf : ∀ i, ∀ p ∈ K.space, frontier {y | (Ψ p, y) ∈ T i} ⊆ {y | (Ψ p, y) ∈ Z})
    (hSg : ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ S ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ S))
    (hTg : ∀ i, ∀ σ ∈ K.faces, ∀ j < kf σ, ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Ψ p, fr (Zrel Z) j (Ψ p)) ∈ T i ↔ (Ψ q, fr (Zrel Z) j (Ψ q)) ∈ T i))
    (hSm : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ S ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ S))
    (hTm : ∀ i, ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kf σ + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ,
      ((Ψ p, midb Z (kf σ) B c (Ψ p)) ∈ T i ↔ (Ψ q, midb Z (kf σ) B c (Ψ q)) ∈ T i)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ ((Fin m → ℝ) × ℝ)) (Θ : (Fin m → ℝ) × ℝ → (Fin n → ℝ) × ℝ),
      RTri Q (ℓ.comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ)) (fun w => ρ w.1) S T Θ ∧
        SAOn Q.space Θ := by
  obtain ⟨F, hR, hG, hB⟩ := cyl_hyps hK hΨc hZ hfib hB0 hZB kf hk hc hSf hTf hSg hTg hSm hTm
  obtain ⟨Q, hQK, hQ⟩ := cyl_rtri' hK hΨc hΨi hρ hR hS hbox hG hB
  refine ⟨Q, _, hQ, saOn_cyl hK hΨsa hR (fun σ hσ c => ?_) (sa_space_prod hQ.fin) hQK⟩
  have hfr := sa_frN (sa_Zrel hZsa) (c - 1)
  have hsub : openSimplex σ ⊆ K.space := fun p hp => openSimplex_sub_space hσ hp
  exact (hΨsa.mono (sa_openSimplex σ) hsub).comp (SA.saOn hfr (by sadef)) (mapsTo_univ _ _)

/-- **Semialgebraic level-preserving triangulation** of `S ∩ {0 ≤ x₀ ≤ ε}`. -/
def LTPs (n : ℕ) : Prop :=
  ∀ (S : Set (Fin (n + 1) → ℝ)) {ι : Type} [Finite ι] (T : ι → Set (Fin (n + 1) → ℝ)),
    IsCompact S → SA U (fun x => x ∈ S) → (∀ i, SA U fun x => x ∈ T i) →
    ∃ ε > 0, ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ))
      (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (Φ : (Fin m → ℝ) → (Fin (n + 1) → ℝ)),
      RTri K ℓ (fun x => x 0) (S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε}) T Φ ∧ SAOn K.space Φ

/-- `ℝ ≃ ℝ¹`. -/
def e1L : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

theorem ltps_zero : LTPs 0 := by
  intro S ι _ T hS hSsa hT
  obtain ⟨ε, hε, K, hK⟩ := ltp_zero' S T hS hSsa hT
  refine ⟨ε, hε, 1, cxMap K e1L, _, _, hK.cxMap e1L, ?_⟩
  have he : ((e1 : ℝ → Fin 1 → ℝ) ∘ e1L.symm) = fun x => fun _ => x 0 := by
    funext x i
    simp only [Function.comp, e1L]
    rw [Subsingleton.elim i 0]; rfl
  rw [he]
  refine SA.saOn (by sadef) (sa_space (cxMap_faces_finite hK.fin))

theorem ltps_succ {n : ℕ} (hL : LTPs n) : LTPs (n + 1) := by
  intro S ι _ T hS hSsa hT
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  -- the controlling polynomial
  set A : Option ι → Set (Fin (n + 2) → ℝ) := fun o => o.elim S T
  have hA : ∀ o, SA U fun x => x ∈ A o := by
    rintro (_ | i)
    · exact hSsa
    · exact hT i
  obtain ⟨H, q₀, hq₀, hH0, hHf, hHq⟩ := level_poly A hA
  set b := q₀.totalDegree + 1
  -- the base
  set S' : Set ((Fin (n + 1) → ℝ) × ℝ) := OmH b ⁻¹' S
  have hS' : IsCompact S' := by
    have : S' = (OmH b).symm '' S := by rw [Homeomorph.image_symm]
    rw [this]; exact hS.image (OmH b).symm.continuous
  set C := Prod.fst '' S'
  have hC : IsCompact C := hS'.image continuous_fst
  obtain ⟨ε₀, hε₀, hgood⟩ := good_eps hq₀ hH0 (Nat.lt_succ_self _) hC
  -- the root set
  set Z := Zs b ε₀ S T
  have hZc : IsClosed Z := isClosed_closure
  have hZsa : SA U fun z => z ∈ Z := sa_Zs b ε₀ hSsa hT
  have hZS : Z ⊆ S' := (Zs_subset b ε₀ hS.isClosed T).trans inter_subset_left
  have hZH : Z ⊆ {z | MvPolynomial.eval (Om b z.1 z.2) H = 0} :=
    Zs_subset_zero hH0 b ε₀ (hHf none) (hHq none) (fun i => hHf (some i))
      (fun i => hHq (some i))
  obtain ⟨B₁, hB₁⟩ := hS'.isBounded.exists_norm_le
  set B := max B₁ 0
  have hSB : ∀ w ∈ S', |w.2| ≤ B := fun w hw => by
    rw [← Real.norm_eq_abs]
    exact ((norm_snd_le w).trans (hB₁ w hw)).trans (le_max_left _ _)
  -- base cells
  set 𝒜 : Set (Set ((Fin (n + 1) → ℝ) × ℝ)) := insert S' (range fun i => OmH b ⁻¹' T i)
  have h𝒜 : 𝒜.Finite := (finite_range _).insert _
  have hO := sa_Om (n := n) b
  have h𝒜sa : ∀ A ∈ 𝒜, SA U fun p => p ∈ A := by
    rintro A (rfl | ⟨i, rfl⟩)
    · show SA U fun p : (Fin (n + 1) → ℝ) × ℝ => Om b p.1 p.2 ∈ S; sadef
    · have := hT i
      show SA U fun p : (Fin (n + 1) → ℝ) × ℝ => Om b p.1 p.2 ∈ T i; sadef
  obtain ⟨𝒟, h𝒟f, h𝒟sa, h𝒟cov, kD, hkD, hcD, hgD, hmD⟩ := base_cells hZsa 𝒜 h𝒜 h𝒜sa B
  -- the triangulation of the base
  set Cb := C ∩ {x : Fin (n + 1) → ℝ | x 0 ≤ ε₀}
  have hCb : IsCompact Cb := hC.inter_right (isClosed_le (continuous_apply 0) continuous_const)
  have hCsa : SA U fun x => x ∈ Cb := by
    have h' : (fun x => x ∈ Cb) = fun x : Fin (n + 1) → ℝ => (∃ t, Om b x t ∈ S) ∧ x 0 ≤ ε₀ := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨⟨z.2, hz⟩, h⟩
      · rintro ⟨⟨t, ht⟩, h⟩; exact ⟨⟨(x, t), ht, rfl⟩, h⟩
    rw [h']; sadef
  haveI : Finite 𝒟 := h𝒟f.to_subtype
  obtain ⟨ε', hε', m', K, ℓ, Φ, hRb, hΦsa⟩ :=
    hL Cb (fun D : 𝒟 => (D : Set (Fin (n + 1) → ℝ))) hCb hCsa (fun D => h𝒟sa D D.2)
  set ε := min ε₀ ε'
  have hε : 0 < ε := lt_min hε₀ hε'
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hbase : Cb ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε'} = C ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε} := by
    ext x; simp only [Cb, mem_inter_iff, Set.mem_ofPred_eq, ε, le_min_iff]; tauto
  rw [hbase] at hRb
  have hΦ : ∀ p ∈ K.space, Φ p ∈ C ∧ 0 ≤ Φ p 0 ∧ Φ p 0 ≤ ε := fun p hp => by
    have := hRb.img ▸ mem_image_of_mem Φ hp
    exact ⟨this.1, this.2.1, this.2.2⟩
  haveI : Nonempty (Fin (n + 1) → ℝ) := ⟨0⟩
  choose! Dσ hDσ hΦD using simplex_in_cell hRb h𝒟cov
  -- fibres over the base
  have hSl : ∀ x : Fin (n + 1) → ℝ, 0 ≤ x 0 → x 0 ≤ ε → ∀ y,
      (x, y) ∈ Sl b ε S ↔ (x, y) ∈ S' := fun x h1 h2 y => ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
  have hTl : ∀ i, ∀ x : Fin (n + 1) → ℝ, 0 ≤ x 0 → x 0 ≤ ε → ∀ y,
      (x, y) ∈ Tl b ε S (T i) ↔ (x, y) ∈ OmH b ⁻¹' T i ∧ (x, y) ∈ S' :=
    fun i x h1 h2 y => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h1, h2⟩⟩
  have hS'𝒜 : S' ∈ 𝒜 := mem_insert _ _
  have hT𝒜 : ∀ i, OmH b ⁻¹' T i ∈ 𝒜 := fun i => mem_insert_of_mem _ ⟨i, rfl⟩
  have hsp : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, 0 ≤ Φ p 0 ∧ Φ p 0 ≤ ε := fun σ hσ p hp =>
    (hΦ p (openSimplex_sub_space hσ hp)).2
  have hfib : ∀ p ∈ K.space, {y | (Φ p, y) ∈ Z}.Finite := fun p hp => by
    obtain ⟨hC', h1, h2⟩ := hΦ p hp
    have hab : |Φ p 0| ≤ ε₀ := abs_le.2 ⟨le_trans (neg_nonpos.2 hε₀.le) h1, h2.trans hεle⟩
    have hfin : {t | MvPolynomial.eval (Om b (Φ p) t) H = 0}.Finite := hgood (Φ p) hC' hab
    refine hfin.subset fun y hy => ?_
    have h3 : (Φ p, y) ∈ {z : (Fin (n + 1) → ℝ) × ℝ | MvPolynomial.eval (Om b z.1 z.2) H = 0} :=
      hZH hy
    exact h3
  have hZB : ∀ w ∈ Z, |w.2| ≤ B := fun w hw => hSB w (hZS hw)
  have hk : ∀ σ ∈ K.faces, ∀ p ∈ openSimplex σ, KEq (P := Zrel Z) (kD (Dσ σ)) (Φ p) :=
    fun σ hσ p hp => hkD _ (hDσ σ hσ) _ (hΦD σ hσ p hp)
  have hc : ∀ σ ∈ K.faces, ∀ j < kD (Dσ σ),
      ContinuousOn (fun p => fr (Zrel Z) j (Φ p)) (openSimplex σ) :=
    fun σ hσ j hj => (hcD _ (hDσ σ hσ) j hj).comp
      (hRb.cont.mono fun p hp => openSimplex_sub_space hσ hp) fun p hp => hΦD σ hσ p hp
  have hbox : ∀ w ∈ Sl b ε S, ∃ x ∈ K.space, w.1 = Φ x ∧ |w.2| ≤ B := fun w hw => by
    have hw1 : w.1 ∈ C ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε} := ⟨⟨w, hw.1, rfl⟩, hw.2⟩
    rw [← hRb.img] at hw1
    obtain ⟨x, hx, hxe⟩ := hw1
    exact ⟨x, hx, hxe.symm, hSB w hw.1⟩
  have hSf : ∀ p ∈ K.space, frontier {y | (Φ p, y) ∈ Sl b ε S} ⊆ {y | (Φ p, y) ∈ Z} :=
    fun p hp y hy => by
      obtain ⟨-, h1, h2⟩ := hΦ p hp
      have he : {y | (Φ p, y) ∈ Sl b ε S} = {y | (Φ p, y) ∈ Sl b ε₀ S} := by
        ext y'; exact ⟨fun h => ⟨h.1, h1, h2.trans hεle⟩, fun h => ⟨h.1, h1, h2⟩⟩
      rw [he] at hy
      exact subset_closure (Or.inl (show (Φ p, y) ∈ fibFr (Sl b ε₀ S) from hy))
  have hTf : ∀ i, ∀ p ∈ K.space, frontier {y | (Φ p, y) ∈ Tl b ε S (T i)} ⊆
      {y | (Φ p, y) ∈ Z} := fun i p hp y hy => by
    obtain ⟨-, h1, h2⟩ := hΦ p hp
    have he : {y | (Φ p, y) ∈ Tl b ε S (T i)} = {y | (Φ p, y) ∈ Tl b ε₀ S (T i)} := by
      ext y'
      exact ⟨fun h => ⟨h.1, h.2.1, h1, h2.trans hεle⟩, fun h => ⟨h.1, h.2.1, h1, h2⟩⟩
    rw [he] at hy
    exact subset_closure (Or.inr (mem_iUnion.2 ⟨i,
      (show (Φ p, y) ∈ fibFr (Tl b ε₀ S (T i)) from hy)⟩))
  have hSg : ∀ σ ∈ K.faces, ∀ j < kD (Dσ σ), ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Φ p, fr (Zrel Z) j (Φ p)) ∈ Sl b ε S ↔ (Φ q, fr (Zrel Z) j (Φ q)) ∈ Sl b ε S) := by
    intro σ hσ j hj p hp q hq
    obtain ⟨hp1, hp2⟩ := hsp σ hσ p hp
    obtain ⟨hq1, hq2⟩ := hsp σ hσ q hq
    rw [hSl _ hp1 hp2, hSl _ hq1 hq2]
    exact hgD S' hS'𝒜 _ (hDσ σ hσ) j hj _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq)
  have hTg : ∀ i, ∀ σ ∈ K.faces, ∀ j < kD (Dσ σ), ∀ p ∈ openSimplex σ, ∀ q ∈ openSimplex σ,
      ((Φ p, fr (Zrel Z) j (Φ p)) ∈ Tl b ε S (T i) ↔
        (Φ q, fr (Zrel Z) j (Φ q)) ∈ Tl b ε S (T i)) := by
    intro i σ hσ j hj p hp q hq
    obtain ⟨hp1, hp2⟩ := hsp σ hσ p hp
    obtain ⟨hq1, hq2⟩ := hsp σ hσ q hq
    rw [hTl i _ hp1 hp2, hTl i _ hq1 hq2]
    exact and_congr (hgD _ (hT𝒜 i) _ (hDσ σ hσ) j hj _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq))
      (hgD S' hS'𝒜 _ (hDσ σ hσ) j hj _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq))
  have hSm : ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kD (Dσ σ) + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ, ((Φ p, midb Z (kD (Dσ σ)) B c (Φ p)) ∈ Sl b ε S ↔
        (Φ q, midb Z (kD (Dσ σ)) B c (Φ q)) ∈ Sl b ε S) := by
    intro σ hσ c hc p hp q hq
    obtain ⟨hp1, hp2⟩ := hsp σ hσ p hp
    obtain ⟨hq1, hq2⟩ := hsp σ hσ q hq
    rw [hSl _ hp1 hp2, hSl _ hq1 hq2]
    exact hmD S' hS'𝒜 _ (hDσ σ hσ) c hc _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq)
  have hTm : ∀ i, ∀ σ ∈ K.faces, ∀ c ∈ Finset.Icc 1 (kD (Dσ σ) + 1), ∀ p ∈ openSimplex σ,
      ∀ q ∈ openSimplex σ, ((Φ p, midb Z (kD (Dσ σ)) B c (Φ p)) ∈ Tl b ε S (T i) ↔
        (Φ q, midb Z (kD (Dσ σ)) B c (Φ q)) ∈ Tl b ε S (T i)) := by
    intro i σ hσ c hc p hp q hq
    obtain ⟨hp1, hp2⟩ := hsp σ hσ p hp
    obtain ⟨hq1, hq2⟩ := hsp σ hσ q hq
    rw [hTl i _ hp1 hp2, hTl i _ hq1 hq2]
    exact and_congr (hmD _ (hT𝒜 i) _ (hDσ σ hσ) c hc _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq))
      (hmD S' hS'𝒜 _ (hDσ σ hσ) c hc _ (hΦD σ hσ p hp) _ (hΦD σ hσ q hq))
  obtain ⟨Q, Θ, hR, hΘsa⟩ := cyl_rtri_of_Z_sa (Ψ := Φ) (ρ := fun x => x 0) (Z := Z) (B := B)
    (S := Sl b ε S) (T := fun i => Tl b ε S (T i)) hΦsa hZsa hRb.fin hRb.cont hRb.inj hRb.pres hZc
    hfib
    (le_max_right _ _) hZB (fun σ => kD (Dσ σ)) hk hc (isClosed_Sl b ε hS.isClosed) hbox hSf hTf
    hSg hTg hSm hTm
  -- transport back along the shear
  have hR' := hR.map (OmH b).continuous (OmH b).injective (ρ' := fun x => x 0)
    (fun y _ => OmH_zero b y) (T' := T) (fun i y hy => ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩)
  have himg : OmH b '' Sl b ε S = S ∩ {x | 0 ≤ x 0 ∧ x 0 ≤ ε} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, h1, h2⟩, rfl⟩
      exact ⟨hz, by rw [OmH_zero]; exact h1, by rw [OmH_zero]; exact h2⟩
    · rintro ⟨hx, h1, h2⟩
      have he : OmH b ((OmH b).symm x) = x := (OmH b).apply_symm_apply x
      have h0 : ((OmH b).symm x).1 0 = x 0 := by rw [← OmH_zero b, he]
      refine ⟨(OmH b).symm x, ⟨show OmH b _ ∈ S by rw [he]; exact hx, ?_, ?_⟩, he⟩
      · rw [h0]; exact h1
      · rw [h0]; exact h2
  rw [himg] at hR'
  have hΘ' : SAOn Q.space (OmH b ∘ Θ) := by
    refine hΘsa.comp (SA.saOn ?_ (by sadef)) (mapsTo_univ _ _)
    have : (OmH b : (Fin (n + 1) → ℝ) × ℝ → (Fin (n + 2) → ℝ)) = fun z => Om b z.1 z.2 :=
      funext fun z => OmH_apply b z
    rw [this]; exact hO
  refine ⟨ε, hε, m' + 1, cxMap Q (eC m'), _, _, hR'.cxMap (eC m'), ?_⟩
  rw [space_cxMap]
  refine (SA.saOn (sa_eC_symm m') ?_).comp hΘ' ?_
  · have hQ := sa_space (cxMap_faces_finite (e := eC m') hR.fin)
    rw [space_cxMap] at hQ; exact hQ
  · rintro _ ⟨z, hz, rfl⟩; simpa using hz

/-- **Semialgebraic level-preserving triangulation** in every dimension. -/
theorem ltps_all (n : ℕ) : LTPs n := by
  induction n with
  | zero => exact ltps_zero
  | succ n ih => exact ltps_succ ih

/-- **Semialgebraic Hardt triviality over `(0, b)`.** As `hardt`, with the trivialisation
semialgebraic jointly in `(t, y)`. -/
theorem hardt_sa {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hS : IsCompact S) (hSsa : SA U fun x => x ∈ S)
    (hT : ∀ i, SA U fun x => x ∈ T i) :
    ∃ b > 0, ∃ H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      SAOn {z : ℝ × (Fin (n + 1) → ℝ) | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < z.2 0 ∧ z.2 0 < b}
        (fun z => H z.1 z.2) ∧
      ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) => H z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < z.2 0 ∧ z.2 0 < b} ∧
      ∀ y ∈ S, 0 < y 0 → y 0 < b → H (y 0) y = y ∧
        ∀ t, 0 < t → t < b → H t y ∈ S ∧ H t y 0 = t ∧ H (y 0) (H t y) = y ∧
          ∀ i, (H t y ∈ T i ↔ y ∈ T i) := by
  obtain ⟨ε, hε, m, K, ℓ, Φ, hR, hΦ⟩ := ltps_all n S T hS hSsa hT
  obtain ⟨b, hb, H, hHsa, hHc, hH⟩ := hardt_of_rtri_sa hR hΦ (by sadef)
  set S' := S ∩ {x : Fin (n + 1) → ℝ | 0 ≤ x 0 ∧ x 0 ≤ ε}
  have hS'S : S' ⊆ S := inter_subset_left
  have hSS' : ∀ y ∈ S, 0 < y 0 → y 0 ≤ ε → y ∈ S' := fun y hy h1 h2 => ⟨hy, h1.le, h2⟩
  have hsub : {z : ℝ × (Fin (n + 1) → ℝ) | 0 < z.1 ∧ z.1 < min b ε ∧ z.2 ∈ S ∧ 0 < z.2 0 ∧
      z.2 0 < min b ε} ⊆ {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S' ∧ 0 < z.2 0 ∧ z.2 0 < b} :=
    fun z hz => ⟨hz.1, hz.2.1.trans_le (min_le_left _ _),
      hSS' _ hz.2.2.1 hz.2.2.2.1 (hz.2.2.2.2.le.trans (min_le_right _ _)), hz.2.2.2.1,
      hz.2.2.2.2.trans_le (min_le_left _ _)⟩
  refine ⟨min b ε, lt_min hb hε, H, hHsa.mono (by sadef) hsub, hHc.mono hsub,
    fun y hy hy0 hyb => ?_⟩
  have hyS' := hSS' y hy hy0 (hyb.le.trans (min_le_right _ _))
  obtain ⟨h1, h2⟩ := hH y hyS' hy0 (hyb.trans_le (min_le_left _ _))
  refine ⟨h1, fun t ht htb => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h2 t ht (htb.trans_le (min_le_left _ _))
  exact ⟨hS'S h3, h4, h5, h6⟩

end SemialgMoments.Families.OMin
