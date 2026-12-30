module

public import SemialgMoments.New.ArithVarTwoTriv

/-!
# Transport of a chain to the standard representative

`per_eq_transport`: with a trivialisation `h_r` as in `exists_trivialisation`, a homotopy `H₀`
(avoiding the branch locus at `rs`) from the chain at `rs` to a path `π`, and a lift `θ` of
`h_r ∘ π` to the curve at `r` starting at the start of the chain, the period of the chain at `r`
equals the period along `(h_r ∘ π, θ)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem onCurve_of_fam {P D : KZ.Qbar[X][X][X]} {B : KZ.Qbar[X][X]} {r₂ r : ℝ}
    (hfam : FamOK P D B r₂) (hr : r ∈ Ioc 0 r₂) {x w : ℂ} (hB : bev B (r : ℂ) x ≠ 0)
    (hP : ev3 P r x w = 0) : OnCurve (spec3 P r) (x, w) :=
  ⟨((hfam r hr).2 x hB).1, hP⟩

theorem per_eq_transport {P N D : KZ.Qbar[X][X][X]} {B E₀ E₁ : KZ.Qbar[X][X]} {r₂ ε rs r : ℝ}
    (hfam : FamOK P D B r₂) {c : ℝ → I → ℂ × ℂ} (hc : ChainOK P B E₀ E₁ r₂ c)
    (hεr₂ : ε ≤ r₂) (hrs : rs ∈ Ioo 0 ε) (hr : r ∈ Ioo 0 ε) {h hinv : ℝ → ℂ → ℂ}
    (hhc : ContinuousOn (fun q : ℝ × ℂ => h q.1 q.2) (Ioo 0 ε ×ˢ univ))
    (hinvc : ContinuousOn (fun q : ℝ × ℂ => hinv q.1 q.2) (Ioo 0 ε ×ˢ univ))
    (hhinv : ∀ r ∈ Ioo 0 ε, ∀ w, hinv r (h r w) = w ∧ h r (hinv r w) = w)
    (hid : ∀ w, h rs w = w) {k₀ k₁ : ℝ → ℂ}
    (hend : ∀ r ∈ Ioo 0 ε, (c r 0).1 = k₀ r ∧ (c r 1).1 = k₁ r ∧ h r (k₀ rs) = k₀ r ∧
      h r (k₁ rs) = k₁ r)
    (hB : ∀ r ∈ Ioo 0 ε, ∀ x : ℂ, bev B (r : ℂ) (h r x) = 0 ↔ bev B (rs : ℂ) x = 0)
    {π : I → ℂ} (H₀ : I × I → ℂ) (hH₀ : Continuous H₀) (hH0 : ∀ t, H₀ (0, t) = (c rs t).1)
    (hH1 : ∀ t, H₀ (1, t) = π t) (hHs0 : ∀ s, H₀ (s, 0) = (c rs 0).1)
    (hHs1 : ∀ s, H₀ (s, 1) = (c rs 1).1) (hHU : ∀ q, bev B (rs : ℂ) (H₀ q) ≠ 0)
    {θ : I → ℂ} (hθ : Continuous θ) (hθr : ∀ t, ev3 P r (h r (π t)) (θ t) = 0)
    (hθ0 : θ 0 = (c r 0).2) :
    per (spec3 P r) (Rfun N D r) (c r) =
      per (spec3 P r) (Rfun N D r) (fun t => (h r (π t), θ t)) := by
  obtain ⟨hcc, hon, -, -, -⟩ := hc
  have hIoc : ∀ r' ∈ Ioo 0 ε, r' ∈ Ioc 0 r₂ := fun r' h' => ⟨h'.1, (h'.2.trans_le hεr₂).le⟩
  have hrr := hIoc r hr
  have hcont_c : ∀ r' ∈ Ioo 0 ε, Continuous (c r') := fun r' h' =>
    hcc.comp_continuous (f := fun t : I => (r', t)) (by fun_prop) fun _ => ⟨hIoc r' h', mem_univ _⟩
  have hhr : Continuous (h r) :=
    hhc.comp_continuous (f := fun w : ℂ => (r, w)) (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  have hπ : Continuous π := by
    have : π = fun t => H₀ (1, t) := funext fun t => (hH1 t).symm
    rw [this]; fun_prop
  have hinvrs : ∀ w, hinv rs w = w := fun w => by
    have := (hhinv rs hrs w).1; rwa [hid] at this
  -- the avoided set
  set G : Set ℂ := {x | bev B (r : ℂ) x ≠ 0} with hGdef
  have hG : ∀ x ∈ G, x ∈ Regular (spec3 P r) ∧ ∀ w, (spec (spec3 P r) x).eval w = 0 →
      AnalyticAt ℂ (fun q : ℂ × ℂ => Rfun N D r q.1 q.2) (x, w) := by
    intro x hx
    refine ⟨((hfam r hrr).2 x hx).1, fun w hw => ?_⟩
    exact analyticAt_rfun N D r (q := (x, w)) (((hfam r hrr).2 x hx).2 w hw)
  -- the two homotopies
  set ρ : I × I → ℝ := fun q => r + (q.1 : ℝ) * (rs - r) with hρdef
  have hρ : Continuous ρ := by fun_prop
  have hρI : ∀ q, ρ q ∈ Ioo 0 ε := fun q => mem_Ioo_of_interp hr hrs q.1.2.1 q.1.2.2
  have hC : Continuous (fun q : I × I => c (ρ q) q.2) :=
    hcc.comp_continuous (f := fun q : I × I => (ρ q, q.2)) (hρ.prodMk continuous_snd)
      fun q => ⟨hIoc _ (hρI q), mem_univ _⟩
  have hInv : Continuous (fun q : I × I => hinv (ρ q) (c (ρ q) q.2).1) :=
    hinvc.comp_continuous (f := fun q : I × I => (ρ q, (c (ρ q) q.2).1)) (hρ.prodMk hC.fst)
      fun q => ⟨hρI q, mem_univ _⟩
  set A : I × I → ℂ := fun q => h r (hinv (ρ q) (c (ρ q) q.2).1) with hAdef
  set Bh : I × I → ℂ := fun q => h r (H₀ q) with hBdef
  have hA : Continuous A := hhr.comp hInv
  have hBc : Continuous Bh := hhr.comp hH₀
  have hρ0 : ∀ t : I, ρ (0, t) = r := fun t => by simp [hρdef]
  have hρ1 : ∀ t : I, ρ (1, t) = rs := fun t => by simp [hρdef]
  have hAB : ∀ t, A (1, t) = Bh (0, t) := fun t => by
    simp only [hAdef, hBdef, hρ1, hinvrs, hH0]
  obtain ⟨HH, hHH, hHH0, hHH1, hHHv⟩ := concat_homotopy A Bh hA hBc hAB
  -- values at the ends
  have hAend : ∀ s : I, A (s, 0) = (c r 0).1 ∧ A (s, 1) = (c r 1).1 := by
    intro s
    have hρs := hρI (s, 0)
    have hρs' : ρ (s, 1) = ρ (s, 0) := rfl
    obtain ⟨e0, e1, e2, e3⟩ := hend _ hρs
    obtain ⟨f0, f1, f2, f3⟩ := hend r hr
    simp only [hAdef, hρs']
    rw [e0, e1, ← e2, ← e3, (hhinv _ hρs _).1, (hhinv _ hρs _).1, f2, f3, f0, f1]
    exact ⟨rfl, rfl⟩
  have hBend : ∀ s : I, Bh (s, 0) = (c r 0).1 ∧ Bh (s, 1) = (c r 1).1 := by
    intro s
    obtain ⟨e0, e1, e2, e3⟩ := hend _ hrs
    obtain ⟨f0, f1, f2, f3⟩ := hend r hr
    simp only [hBdef, hHs0, hHs1, e0, e1, f2, f3, f0, f1, and_self]
  have hHHend : ∀ s : I, HH (s, 0) = (c r 0).1 ∧ HH (s, 1) = (c r 1).1 := by
    intro s
    refine ⟨?_, ?_⟩
    · rcases hHHv s 0 with ⟨s', e⟩ | ⟨s', e⟩
      · rw [e]; exact (hAend s').1
      · rw [e]; exact (hBend s').1
    · rcases hHHv s 1 with ⟨s', e⟩ | ⟨s', e⟩
      · rw [e]; exact (hAend s').2
      · rw [e]; exact (hBend s').2
  have hHHG : ∀ q, HH q ∈ G := by
    rintro ⟨s, t⟩
    simp only [hGdef, mem_ofPred_eq]
    rcases hHHv s t with ⟨s', e⟩ | ⟨s', e⟩
    · rw [e, hAdef]
      simp only
      rw [Ne, hB r hr]
      have hρs := hρI (s', t)
      rw [← hB _ hρs, (hhinv _ hρs _).2]
      exact (hon _ (hIoc _ hρs) t).2
    · rw [e, hBdef]
      simp only
      rw [Ne, hB r hr]
      exact hHU _
  have hc0 : (c r 0).1 = h r (π 0) := by
    obtain ⟨f0, -, f2, -⟩ := hend r hr
    obtain ⟨e0, -, -, -⟩ := hend rs hrs
    rw [← hH1, hHs0, e0, f2, f0]
  refine per_eq_of_homotopy (hcont_c r hr) ((hhr.comp hπ).prodMk hθ)
    (fun t => onCurve_of_fam hfam hrr (hon r hrr t).2 (hon r hrr t).1)
    (fun t => onCurve_of_fam hfam hrr (by
      rw [Ne, hB r hr, ← hH1]; exact hHU _) (hθr t))
    (Prod.ext hc0 hθ0.symm) G hG HH hHH ?_ ?_ (fun s => (hHHend s).1) (fun s => (hHHend s).2) hHHG
  · intro t
    rw [hHH0, hAdef]
    simp only [hρ0]
    exact (hhinv r hr _).2
  · intro t
    rw [hHH1, hBdef]
    simp only [hH1]

end SemialgMoments.ArithVar.Two
