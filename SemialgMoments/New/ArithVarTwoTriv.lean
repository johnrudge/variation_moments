module

public import SemialgMoments.New.ArithVarTwoMain

/-!
# Trivialisation of the branch locus and the end points along the ray

`exists_trivialisation`: given a family of curves and a chain as in `ChainOK`, there is a shear
isotopy `h_r` (`0 < r < ε`) of `ℂ`, the identity at the base point `rs`, carrying the zeros of
`B(rs, ·)` onto the zeros of `B(r, ·)` and the end points at `rs` onto those at `r`; the end
points are semialgebraic functions `k₀`, `k₁` of `r`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem exists_trivialisation {P D : KZ.Qbar[X][X][X]} {B E₀ E₁ : KZ.Qbar[X][X]} {r₂ : ℝ}
    (hr₂ : 0 < r₂) (hfam : FamOK P D B r₂) {c : ℝ → I → ℂ × ℂ}
    (hc : ChainOK P B E₀ E₁ r₂ c) :
    ∃ (ε rs : ℝ) (h hinv : ℝ → ℂ → ℂ) (lam : ℂ) (Nd : Finset ℝ) (k₀ k₁ : ℝ → ℂ),
      0 < ε ∧ ε ≤ r₂ ∧ 0 < rs ∧ rs < ε ∧ Geo.SA ∅ (fun _ : ℝ => rs) ∧
      Geo.SA ∅ (fun q : ℝ × ℂ => h q.1 q.2) ∧
      ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℂ => hinv q.1 q.2) (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ioo 0 ε, ∀ w, hinv r (h r w) = w ∧ h r (hinv r w) = w) ∧
      (∀ w, h rs w = w) ∧
      (∀ r ∈ Ioo 0 ε, ∃ L : NNReal, LipschitzWith L (h r)) ∧
      (∀ r ∈ Ioo 0 ε, ∀ p q : ℂ,
        (∀ ν ∈ Nd, ¬ (min (lam * p).re (lam * q).re < ν ∧ ν < max (lam * p).re (lam * q).re)) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → h r (p + t * (q - p)) = h r p + t * (h r q - h r p)) ∧
      Geo.SA ∅ k₀ ∧ Geo.SA ∅ k₁ ∧
      (∀ r ∈ Ioo 0 ε, (c r 0).1 = k₀ r ∧ (c r 1).1 = k₁ r ∧ h r (k₀ rs) = k₀ r ∧
        h r (k₁ rs) = k₁ r) ∧
      ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) (h r x) = 0 ↔ bev B (rs : ℂ) x = 0 := by
  classical
  obtain ⟨hcc, -, hE₀, hE₁, hend⟩ := hc
  obtain ⟨ε₁, hε₁, hε₁r₂, M, hcont, hroots⟩ :=
    exists_roots_enum B hr₂ (fun r hr => (hfam r hr).1)
  -- continuity of the end points
  have hxe : ∀ τ : I, ∀ r ∈ Ioo (0 : ℝ) r₂, ContinuousAt (fun r => (c r τ).1) r := by
    intro τ r hr
    have h1 : ContinuousWithinAt (fun q : ℝ × I => c q.1 q.2) (Ioc 0 r₂ ×ˢ univ) (r, τ) :=
      hcc _ ⟨Ioo_subset_Ioc_self hr, mem_univ _⟩
    have h2 : ContinuousAt (fun q : ℝ × I => c q.1 q.2) (r, τ) :=
      h1.continuousAt (prod_mem_nhds (Ioc_mem_nhds hr.1 hr.2) univ_mem)
    have h3 : ContinuousAt (fun r : ℝ => (r, τ)) r := by fun_prop
    exact (ContinuousAt.comp (g := fun q : ℝ × I => c q.1 q.2) (f := fun r : ℝ => (r, τ)) (x := r) h2 h3).fst
  obtain ⟨k₀, hk₀, hk₀e⟩ := exists_sa_of_root hE₀ hr₂ (hxe 0)
    (fun r hr => (hend r (Ioo_subset_Ioc_self hr)).1)
  obtain ⟨k₁, hk₁, hk₁e⟩ := exists_sa_of_root hE₁ hr₂ (hxe 1)
    (fun r hr => (hend r (Ioo_subset_Ioc_self hr)).2)
  obtain ⟨ε₂, hε₂, hε₂e⟩ := eventually_Ioo_of_nhdsGT (hk₀e.and hk₁e)
  set ε₃ := min ε₂ ε₁ with hε₃
  have hε₃0 : 0 < ε₃ := lt_min hε₂ hε₁
  have hε₃1 : ε₃ ≤ ε₁ := min_le_right _ _
  have hε₃2 : ε₃ ≤ ε₂ := min_le_left _ _
  -- the configuration
  set z : Fin (M + 2) → ℝ → ℂ := fun a =>
    if (a : ℕ) < M then sigma B a else if (a : ℕ) = M then k₀ else k₁ with hzdef
  have hz : ∀ a, Geo.SA ∅ (z a) := by
    intro a
    simp only [hzdef]
    split_ifs
    exacts [sa_sigma B a, hk₀, hk₁]
  have hzc : ∀ a, ContinuousOn (z a) (Ioo 0 ε₃) := by
    intro a
    simp only [hzdef]
    split_ifs with h1 h2
    · exact (hcont a h1).mono (Ioo_subset_Ioo_right hε₃1)
    · refine ContinuousOn.congr (f := fun r => (c r 0).1) ?_ fun r hr => ?_
      · exact fun r hr => (hxe 0 r ⟨hr.1, hr.2.trans_le (hε₃1.trans hε₁r₂)⟩).continuousWithinAt
      · exact ((hε₂e r ⟨hr.1, hr.2.trans_le hε₃2⟩).1).symm
    · refine ContinuousOn.congr (f := fun r => (c r 1).1) ?_ fun r hr => ?_
      · exact fun r hr => (hxe 1 r ⟨hr.1, hr.2.trans_le (hε₃1.trans hε₁r₂)⟩).continuousWithinAt
      · exact ((hε₂e r ⟨hr.1, hr.2.trans_le hε₃2⟩).2).symm
  have hdich : ∀ a b, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ r ∈ Ioo 0 ε, z a r = z b r) ∨ (∀ r ∈ Ioo 0 ε, z a r ≠ z b r) := by
    intro a b
    have ha := hz a
    have hb := hz b
    have hp : Geo.SA ∅ (fun r => z a r = z b r) := by sadef
    obtain ⟨δ, hδ, -, hδp⟩ := germ_dichotomy hp one_pos
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    rcases hδp with h | h
    · exact Or.inl fun r hr => h r ⟨hr.1, hr.2.trans_le hε.2⟩
    · exact Or.inr fun r hr => h r ⟨hr.1, hr.2.trans_le hε.2⟩
  obtain ⟨ε₄, hall, hε₄⟩ := ((eventually_all.2 fun a => eventually_all.2 fun b => hdich a b).and
    (Ioc_mem_nhdsGT hε₃0)).exists
  obtain ⟨ε, rs, h, hinv, lam, Nd, hε, hεle, hrs, hrsε, hrsSA, hhSA, -, hhc, hinvc, hhinv, hz',
    hid, hlip, -, haff⟩ :=
    exists_shear z hz hε₄.1 (fun a => (hzc a).mono (Ioo_subset_Ioo_right hε₄.2)) hall
  have hε3 : ε ≤ ε₃ := hεle.trans hε₄.2
  have hrsI : rs ∈ Ioo 0 ε := ⟨hrs, hrsε⟩
  have hsig : ∀ r ∈ Ioo 0 ε, ∀ k < M, h r (sigma B k rs) = sigma B k r := by
    intro r hr k hk
    have := hz' r hr ⟨k, by omega⟩
    simpa [hzdef, hk] using this
  have hroot : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) x = 0 ↔ ∃ k < M, x = sigma B k r := by
    intro r hr
    have hr1 : r ∈ Ioo 0 ε₁ := ⟨hr.1, hr.2.trans_le (hε3.trans hε₃1)⟩
    have hrr : r ∈ Ioc 0 r₂ := ⟨hr1.1, (hr1.2.trans_le hε₁r₂).le⟩
    exact (roots_eq_sigma (rootsAt_finite (hfam r hrr).1).1 (hroots r hr1).1
      (hroots r hr1).2).1
  refine ⟨ε, rs, h, hinv, lam, Nd, k₀, k₁, hε, hε3.trans (hε₃1.trans hε₁r₂), hrs, hrsε, hrsSA,
    hhSA, hhc, hinvc, hhinv, hid, hlip, haff, hk₀, hk₁, fun r hr => ?_, fun r hr x => ?_⟩
  · have hr2 : r ∈ Ioo 0 ε₂ := ⟨hr.1, hr.2.trans_le (hε3.trans hε₃2)⟩
    refine ⟨(hε₂e r hr2).1, (hε₂e r hr2).2, ?_, ?_⟩
    · have := hz' r hr ⟨M, by omega⟩
      simpa [hzdef] using this
    · have := hz' r hr ⟨M + 1, by omega⟩
      simpa [hzdef] using this
  · rw [hroot r hr, hroot rs hrsI]
    constructor
    · rintro ⟨k, hk, e⟩
      refine ⟨k, hk, ?_⟩
      rw [← hsig r hr k hk] at e
      have := congrArg (hinv r) e
      rwa [(hhinv r hr _).1, (hhinv r hr _).1] at this
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, hsig r hr k hk⟩

end SemialgMoments.ArithVar.Two
