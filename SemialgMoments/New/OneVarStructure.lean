module

public import SemialgMoments.New.OneVarStructureInterval
public import SemialgMoments.New.OneVarStructureSA
public import SemialgMoments.New.OneVarStructureAlg
public import SemialgMoments.AlgThm

/-!
# Milestone B1: every one-variable semialgebraic pair has an arc decomposition

* `raw_of_sa`: a semialgebraic pair `f, g : ℝ → ℂ` with all `f^m g` integrable satisfies the
  hypotheses `Raw f g F` for a finite set `F`.
* `arcMoments_real`: its moments are arc moments.
* `exists_arcDecompQ`: **B1.**  For every `SemialgPair` with all `N i ≤ 1` there is an
  `ArcDecompQ` of its moment sequence.
-/

open MeasureTheory Metric Set Filter Topology Polynomial
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.OneVar

open Monodromy

theorem sa_re {f : ℝ → ℂ} (hf : Geo.SA ∅ f) : Geo.SA ∅ (fun x => (f x).re) := by sadef
theorem sa_im {f : ℝ → ℂ} (hf : Geo.SA ∅ f) : Geo.SA ∅ (fun x => (f x).im) := by sadef

theorem cxAn_of_re_im {f : ℝ → ℂ} {x : ℝ} (h1 : CxAn (fun y => ((f y).re : ℂ)) x)
    (h2 : CxAn (fun y => ((f y).im : ℂ)) x) : CxAn f x :=
  (h1.add (h2.mul (cxAn_const Complex.I x))).congr
    (Eventually.of_forall fun y => Complex.re_add_im (f y))

theorem endMero1_of_re_im {f : ℝ → ℂ} {T : ℕ → ℝ → ℝ}
    (hT : ∀ N k u, T (N * k) u = T N (u ^ k))
    (h1 : EndMero1 (fun y => ((f y).re : ℂ)) T) (h2 : EndMero1 (fun y => ((f y).im : ℂ)) T) :
    EndMero1 f T := by
  have := EndMero1.add_mul_I hT h1 h2
  have e : (fun x => ((f x).re : ℂ) + (f x).im * Complex.I) = f :=
    funext fun x => Complex.re_add_im (f x)
  rwa [e] at this

theorem endMero1_sa {h : ℝ → ℝ} (hh : Geo.SA ∅ h) :
    (∀ c : ℝ, EndMero1 (fun x => (h x : ℂ)) (fun N u => c + u ^ N)) ∧
    (∀ c : ℝ, EndMero1 (fun x => (h x : ℂ)) (fun N u => c - u ^ N)) ∧
      EndMero1 (fun x => (h x : ℂ)) (fun N u => (u ^ N)⁻¹) ∧
      EndMero1 (fun x => (h x : ℂ)) (fun N u => -(u ^ N)⁻¹) := by
  obtain ⟨⟨P, hP, -, hroot⟩, hfin⟩ := sa_structure hh
  refine endMero1_all hP hroot ?_
  have : {x : ℝ | CxAn (fun x => (h x : ℂ)) x} ∈ cofinite :=
    Filter.mem_of_superset hfin.compl_mem_cofinite fun x hx => by simpa using hx
  exact Eventually.mono this fun x hx => CxAn.continuousAt hx

theorem endMero_sa {f g : ℝ → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g) :
    (∀ c : ℝ, EndMero f g (fun N u => c + u ^ N)) ∧
    (∀ c : ℝ, EndMero f g (fun N u => c - u ^ N)) ∧
      EndMero f g (fun N u => (u ^ N)⁻¹) ∧ EndMero f g (fun N u => -(u ^ N)⁻¹) := by
  obtain ⟨a1, a2, a3, a4⟩ := endMero1_sa (sa_re hf)
  obtain ⟨b1, b2, b3, b4⟩ := endMero1_sa (sa_im hf)
  obtain ⟨c1, c2, c3, c4⟩ := endMero1_sa (sa_re hg)
  obtain ⟨d1, d2, d3, d4⟩ := endMero1_sa (sa_im hg)
  have T1 : ∀ c : ℝ, ∀ N k u, (fun N (u : ℝ) => c + u ^ N) (N * k) u
      = (fun N (u : ℝ) => c + u ^ N) N (u ^ k) := fun c N k u => by
    simp only [← pow_mul, mul_comm]
  have T2 : ∀ c : ℝ, ∀ N k u, (fun N (u : ℝ) => c - u ^ N) (N * k) u
      = (fun N (u : ℝ) => c - u ^ N) N (u ^ k) := fun c N k u => by
    simp only [← pow_mul, mul_comm]
  have T3 : ∀ N k u, (fun N (u : ℝ) => (u ^ N)⁻¹) (N * k) u
      = (fun N (u : ℝ) => (u ^ N)⁻¹) N (u ^ k) := fun N k u => by
    simp only [← pow_mul, mul_comm]
  have T4 : ∀ N k u, (fun N (u : ℝ) => -(u ^ N)⁻¹) (N * k) u
      = (fun N (u : ℝ) => -(u ^ N)⁻¹) N (u ^ k) := fun N k u => by
    simp only [← pow_mul, mul_comm]
  exact ⟨fun c => endMero_of (T1 c) (endMero1_of_re_im (T1 c) (a1 c) (b1 c))
      (endMero1_of_re_im (T1 c) (c1 c) (d1 c)),
    fun c => endMero_of (T2 c) (endMero1_of_re_im (T2 c) (a2 c) (b2 c))
      (endMero1_of_re_im (T2 c) (c2 c) (d2 c)),
    endMero_of T3 (endMero1_of_re_im T3 a3 b3) (endMero1_of_re_im T3 c3 d3),
    endMero_of T4 (endMero1_of_re_im T4 a4 b4) (endMero1_of_re_im T4 c4 d4)⟩

/-- A semialgebraic pair on the line satisfies `Raw` off a finite set. -/
theorem raw_of_sa {f g : ℝ → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) : ∃ F : Set ℝ, Raw f g F := by
  have hw : Geo.SA ∅ (fun x : ℝ => g x / deriv f x) := by
    have hd := sa_deriv hf
    sadef
  obtain ⟨rf1, ff1⟩ := sa_structure (sa_re hf)
  obtain ⟨rf2, ff2⟩ := sa_structure (sa_im hf)
  obtain ⟨rg1, fg1⟩ := sa_structure (sa_re hg)
  obtain ⟨rg2, fg2⟩ := sa_structure (sa_im hg)
  obtain ⟨rw1, fw1⟩ := sa_structure (sa_re hw)
  obtain ⟨rw2, fw2⟩ := sa_structure (sa_im hw)
  obtain ⟨e1, e2, e3, e4⟩ := endMero_sa hf hg
  set F : Set ℝ := {0} ∪ ({x : ℝ | ¬ CxAn (fun x => ((f x).re : ℂ)) x} ∪
    {x : ℝ | ¬ CxAn (fun x => ((f x).im : ℂ)) x} ∪
    {x : ℝ | ¬ CxAn (fun x => ((g x).re : ℂ)) x} ∪
    {x : ℝ | ¬ CxAn (fun x => ((g x).im : ℂ)) x} ∪
    {x : ℝ | ¬ CxAn (fun x => (((g x / deriv f x).re : ℝ) : ℂ)) x} ∪
    {x : ℝ | ¬ CxAn (fun x => (((g x / deriv f x).im : ℝ) : ℂ)) x}) with hF
  have hmem : ∀ x ∉ F, CxAn (fun x => ((f x).re : ℂ)) x ∧ CxAn (fun x => ((f x).im : ℂ)) x ∧
      CxAn (fun x => ((g x).re : ℂ)) x ∧ CxAn (fun x => ((g x).im : ℂ)) x ∧
      CxAn (fun x => (((g x / deriv f x).re : ℝ) : ℂ)) x ∧
      CxAn (fun x => (((g x / deriv f x).im : ℝ) : ℂ)) x := by
    intro x hx
    simp only [hF, mem_union, mem_ofPred_eq, not_or, not_not] at hx
    tauto
  refine ⟨F, ⟨?_, Or.inl rfl, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hint,
    fun x hx hdx => ?_, e1, e2, e3, e4⟩⟩
  · exact (Set.finite_singleton 0).union
      (((((ff1.union ff2).union fg1).union fg2).union fw1).union fw2)
  · obtain ⟨h1, h2, -⟩ := hmem x hx
    exact cxAn_of_re_im h1 h2
  · obtain ⟨-, -, h1, h2, -⟩ := hmem x hx
    exact cxAn_of_re_im h1 h2
  · obtain ⟨-, -, -, -, h1, h2⟩ := hmem x hx
    exact cxAn_of_re_im (f := fun y => g y / deriv f y) h1 h2
  · obtain ⟨h1, h2, -, -, h3, h4⟩ := hmem x hx
    obtain ⟨p, hq, hsep, hev⟩ := exists_curve (f1 := fun x => (f x).re) (f2 := fun x => (f x).im)
      (w1 := fun x => (g x / deriv f x).re) (w2 := fun x => (g x / deriv f x).im) (x0 := x)
      h1 h2 h3 h4 rf1 rf2 rw1 rw2 (by
        intro hc
        apply hdx
        have hc' : f =ᶠ[𝓝 x] fun _ => f x := by
          filter_upwards [hc] with y hy
          rw [← Complex.re_add_im (f y), ← Complex.re_add_im (f x)]; exact hy
        rw [hc'.deriv_eq, deriv_const])
    refine ⟨p, hq, finite_compl_regular hsep, hev.mono fun y hy => ?_⟩
    simpa only [Complex.re_add_im] using hy

/-- **The moments of a semialgebraic pair on the line are arc moments.** -/
theorem arcMoments_real {f g : ℝ → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) :
    ArcMoments (fun m => ∫ x, f x ^ m * g x) := by
  obtain ⟨F, R⟩ := raw_of_sa hf hg hint
  exact R.arcMoments

theorem arcMoments_fin : ∀ {n : ℕ}, n ≤ 1 → ∀ {f g : (Fin n → ℝ) → ℂ}, SemialgFun f →
    SemialgFun g → (∀ m : ℕ, Integrable fun x => f x ^ m * g x) →
    ArcMoments (fun m => ∫ x, f x ^ m * g x)
  | 0, _, f, g, _, _, _ => by
    refine (ArcMoments.point (g 0) (f 0)).congr fun m => ?_
    rw [integral_fin_zero, mul_comm]
  | 1, _, f, g, hf, hg, hint => by
    have mp := (volume_preserving_funUnique (Fin 1) ℝ).symm
    set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm with he
    have hsa : ∀ {h : (Fin 1 → ℝ) → ℂ}, SemialgFun h → Geo.SA ∅ (fun x : ℝ => h (e x)) := by
      intro h hh
      refine (semialgFun_iff.1 hh).comp (Geo.SA.pi fun i => ?_)
      exact Geo.SA.self
    have h1 := arcMoments_real (hsa hf) (hsa hg) (fun m =>
      (mp.integrable_comp_emb e.measurableEmbedding).2 (hint m))
    refine h1.congr fun m => ?_
    exact (mp.integral_comp' (fun y => f y ^ m * g y)).symm
  | n + 2, h, _, _, _, _, _ => absurd h (by omega)

/-- **Milestone B1.**  Every semialgebraic pair in dimensions `≤ 1` has an arc decomposition of
its moment series, with curves over `ℚ̄` and rational single-valued part. -/
theorem exists_arcDecompQ (P : SemialgPair) (h : ∀ i, P.N i ≤ 1) :
    ∃ (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (p : Fin K → ℂ[X][X])
      (R : ℂ → ℂ) (S₀ : Set ℂ), ArcDecompQ P.moment r φ ρ a b p R S₀ := by
  have h1 : ArcMoments P.moment :=
    (ArcMoments.sum Finset.univ fun i _ =>
      arcMoments_fin (h i) (P.semialg_f i) (P.semialg_g i) (P.integrable i)).congr fun m => rfl
  exact h1.exists_arcDecompQ

end SemialgMoments.OneVar
