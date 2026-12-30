module

public import SemialgMoments.Families.Mono
public import SemialgMoments.Families.ThmDFull

/-!
# Corollary mono with one exponent `e` for all of `V` and `W`

`cor_mono` gives an exponent `e` for each finite family of branches. Here `e` depends only on
the puncture and the base point: by Lemma lattice `V` is finite dimensional, so the differences
`γ G - G` of continuations along loops are combinations of finitely many of them, and every
branch at a point near the puncture is a combination of a fixed finite family of branches.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex Problem26
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic

namespace SemialgMoments.MG

/-! ### Continuations along paths and loops -/

section Paths

variable {S : Set ℂ} {t₀ : ℂ}

theorem isContinuation_finsum {γ : I → ℂ} {ι : Type*} (s : Finset ι) {F : ι → I → ℂ → ℂ}
    (h : ∀ i ∈ s, IsContinuation γ (F i)) :
    IsContinuation γ (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Monodromy.isContinuation_const (γ := γ) (f := 0) fun t => analyticAt_const
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- A continuation along `δ` ends at the continuation along `δ₀` of the continuation of the
initial germ along the loop `δ δ₀⁻¹`. -/
theorem end_via_loop {y : ℂ} (δ δ₀ : Path t₀ y) (hδ : ∀ t, δ t ∉ S) (hδ₀ : ∀ t, δ₀ t ∉ S)
    (φ : O S t₀) {F H : I → ℂ → ℂ} (hF : IsContinuation δ F) (hF0 : F 0 =ᶠ[𝓝 t₀] rep φ)
    (hH : IsContinuation δ₀ H)
    (hH0 : H 0 =ᶠ[𝓝 t₀] rep (contMap (⟨δ.trans δ₀.symm, fun t => by
      rw [Path.trans_apply]; split_ifs
      · exact hδ _
      · exact hδ₀ _⟩ : Loop S t₀) φ)) :
    F 1 =ᶠ[𝓝 y] H 1 := by
  set γ : Loop S t₀ := ⟨δ.trans δ₀.symm, fun t => by
      rw [Path.trans_apply]; split_ifs
      · exact hδ _
      · exact hδ₀ _⟩ with hγ
  obtain ⟨G, hG, hG0⟩ := (rep_cont φ).2 t₀ γ.1 γ.2
  have hG1 : rep (contMap γ φ) =ᶠ[𝓝 t₀] G 1 := rep_contMap_of γ φ hG hG0
  let φ₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  let φ₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have e₁ : (γ.1 : I → ℂ) ∘ φ₁ = δ := by
    funext t
    simp only [hγ, Function.comp_apply, Path.trans_apply, φ₁]
    rw [dite_eq_left (by linarith [t.2.2])]
    congr 1
    ext; simp only; ring
  have e₂ : (γ.1 : I → ℂ) ∘ φ₂ = δ₀.symm := by
    funext t
    simp only [hγ, Function.comp_apply, Path.trans_apply, φ₂]
    split_ifs with ht
    · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
      have : t = 0 := Subtype.ext h0
      subst this
      have : (⟨2 * ((1 + ((0 : I) : ℝ)) / 2), by simp⟩ : I) = 1 := Subtype.ext (by simp)
      rw [this, δ.target]; simp
    · congr 1
      ext; simp only; ring
  have h₁ : IsContinuation δ (G ∘ φ₁) := (hG.comp hφ₁).congr_path e₁
  have h₂ : IsContinuation δ₀.symm (G ∘ φ₂) := (hG.comp hφ₂).congr_path e₂
  have hσ : (δ₀ : I → ℂ) ∘ σ = δ₀.symm := by funext t; rfl
  have h₃ : IsContinuation δ₀.symm (H ∘ σ) := (hH.comp continuous_symm).congr_path hσ
  -- the first half ends at `F 1`
  have hA : (G ∘ φ₁) 1 =ᶠ[𝓝 (δ 1)] F 1 := by
    refine h₁.eventuallyEq δ.continuous hF (t₀ := 0) ?_ 1
    have : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
    simp only [Function.comp_apply, this, δ.source]
    exact hG0.trans hF0.symm
  -- the second half starts at `H 1`
  have hB : (G ∘ φ₂) 0 =ᶠ[𝓝 (δ₀.symm 0)] (H ∘ σ) 0 := by
    refine h₂.eventuallyEq δ₀.symm.continuous h₃ (t₀ := 1) ?_ 0
    have h1 : φ₂ 1 = 1 := Subtype.ext (by simp [φ₂])
    have hs1 : δ₀.symm 1 = t₀ := by simp
    simp only [Function.comp_apply, h1, symm_one, hs1]
    exact hG1.symm.trans hH0.symm
  have hmid : φ₂ 0 = φ₁ 1 := Subtype.ext (by simp [φ₁, φ₂])
  have hs0 : δ₀.symm 0 = y := by simp
  simp only [Function.comp_apply, hmid, symm_zero, hs0] at hA hB
  rw [δ.target] at hA
  exact hA.symm.trans hB

/-- The continuation along `γ δ₀` of the initial germ ends at the continuation along `δ₀` of
the continuation along the loop `γ`. -/
theorem end_trans {y : ℂ} (γ : Loop S t₀) (δ₀ : Path t₀ y) (φ : O S t₀) {H : I → ℂ → ℂ}
    (hH : IsContinuation δ₀ H) (hH0 : H 0 =ᶠ[𝓝 t₀] rep (contMap γ φ)) :
    IsContinuation (γ.1.trans δ₀) (transFam (contFam γ φ) H) ∧
      transFam (contFam γ φ) H 0 =ᶠ[𝓝 t₀] rep φ ∧ transFam (contFam γ φ) H 1 = H 1 := by
  obtain ⟨h₁, h₁0⟩ := contFam_spec γ φ
  have hj : contFam γ φ 1 =ᶠ[𝓝 t₀] H 0 := (rep_contMap_of γ φ h₁ h₁0).symm.trans hH0.symm
  refine ⟨h₁.trans' hH hj, ?_, transFam_one _ _⟩
  rw [transFam_zero]; exact h₁0

end Paths

/-! ### A finite family of loops -/

section Loops

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem smul_ιN (c : ℂ) (y : NRτ) : c • ιN y = ιN (polyN hS (Polynomial.C c) * y) := by
  rw [Algebra.smul_def, algebraMap_FN, map_mul]

theorem of_smul_ιN (γ : Loop S (τ : ℂ)) (y : NRτ) :
    FreeGroup.of γ • ιN y = ιN (contEquivN hS γ y) := by
  rw [smul_of, contFieldN_algebraMap]

theorem germ_NR (y : NRτ) : (((y : O S (τ : ℂ)) : Germ (𝓝 (τ : ℂ)) ℂ)) =
    ((rep (y : O S (τ : ℂ)) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := (rep_coe _).symm

/-- **Finitely many loops suffice** (from `dim V < ∞`): there is a finite set `L` of loops such
that for every loop `γ`, `γ G - G` is a combination of the `k G - G`, `k ∈ L`. -/
theorem exists_loops (x : NRτ)
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : Γ S (τ : ℂ) => g • ιN x))) :
    ∃ L : Finset (Loop S (τ : ℂ)), ∀ γ : Loop S (τ : ℂ), ∃ c : Loop S (τ : ℂ) → ℂ,
      rep (contMap γ (x : O S (τ : ℂ))) =ᶠ[𝓝 (τ : ℂ)] fun z =>
        rep (x : O S (τ : ℂ)) z + ∑ k ∈ L, c k *
          (rep (contMap k (x : O S (τ : ℂ))) z - rep (x : O S (τ : ℂ)) z) := by
  classical
  set f : Loop S (τ : ℂ) → FNτ := fun γ => FreeGroup.of γ • ιN x - ιN x with hf
  set V := Submodule.span ℂ (Set.range fun g : Γ S (τ : ℂ) => g • ιN x) with hV
  have hx1 : ιN x ∈ V := by
    have := Submodule.subset_span (R := ℂ) (s := Set.range fun g : Γ S (τ : ℂ) => g • ιN x)
      ⟨(1 : Γ S (τ : ℂ)), one_smul _ _⟩
    exact this
  have hfV : ∀ γ, f γ ∈ V := fun γ =>
    V.sub_mem (Submodule.subset_span ⟨FreeGroup.of γ, rfl⟩) hx1
  have hle : Submodule.span ℂ (Set.range f) ≤ V :=
    Submodule.span_le.2 (by rintro _ ⟨γ, rfl⟩; exact hfV γ)
  haveI := Submodule.finiteDimensional_of_le hle
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional _).2 this
  have hmem : ∀ y ∈ t, y ∈ Submodule.span ℂ (f '' Set.univ) := fun y hy => by
    rw [Set.image_univ, ← ht]; exact Submodule.subset_span hy
  choose T _ c hc using fun (y : t) => (Submodule.mem_span_image_iff_exists_fun ℂ).1 (hmem y y.2)
  set L : Finset (Loop S (τ : ℂ)) := Finset.univ.biUnion T with hL
  have hspan : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (f '' (L : Set _)) := by
    rw [← ht, Submodule.span_le]
    intro y hy
    rw [show y = ((⟨y, hy⟩ : t) : FNτ) from rfl, ← hc ⟨y, hy⟩]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    exact Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_univ _, i.2⟩
  refine ⟨L, fun γ => ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1
    (hspan (Submodule.subset_span ⟨γ, rfl⟩))
  refine ⟨a, ?_⟩
  have hfk : ∀ k, a k • f k = ιN (polyN hS (Polynomial.C (a k)) * (contEquivN hS k x - x)) := by
    intro k
    simp only [hf, of_smul_ιN, ← map_sub, smul_ιN]
  have key : ιN (contEquivN hS γ x - x) =
      ιN (∑ k ∈ L, polyN hS (Polynomial.C (a k)) * (contEquivN hS k x - x)) := by
    rw [map_sum]
    simp_rw [← hfk]
    rw [ha]
    simp only [hf, of_smul_ιN, map_sub]
  have hNR := IsFractionRing.injective NRτ FNτ key
  set ψ : NRτ →+* Germ (𝓝 (τ : ℂ)) ℂ := (O S (τ : ℂ)).subtype.comp (NR (τ : ℂ) hS).subtype
    with hψ
  have hψa : ∀ y : NRτ, ψ y = ((rep (y : O S (τ : ℂ)) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) :=
    fun y => (rep_coe _).symm
  have hO := congrArg ψ hNR
  simp only [map_sub, map_sum, map_mul] at hO
  apply Germ.coe_eq.1
  have hpoly : ∀ k, ψ (polyN hS (Polynomial.C (a k)))
      = ((fun _ : ℂ => a k : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := fun k => by
    rw [hψa]
    exact Germ.coe_eq.2 (rep_polyO_C (a k))
  have hcont : ∀ k : Loop S (τ : ℂ), ψ (contEquivN hS k x) =
      ((rep (contMap k (x : O S (τ : ℂ))) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ) := fun k =>
    (rep_coe _).symm
  simp only [hpoly, hcont, hψa x] at hO
  have hfun : (fun z => rep (x : O S (τ : ℂ)) z + ∑ k ∈ L, a k *
      (rep (contMap k (x : O S (τ : ℂ))) z - rep (x : O S (τ : ℂ)) z)) =
      rep (x : O S (τ : ℂ)) + ∑ k ∈ L, (fun _ : ℂ => a k) *
        (rep (contMap k (x : O S (τ : ℂ))) - rep (x : O S (τ : ℂ))) := by
    funext z; simp [Finset.sum_apply]
  rw [hfun]
  have hR := map_sum (Germ.coeRingHom (𝓝 (τ : ℂ)) (R := ℂ))
    (fun k => (fun _ : ℂ => a k) * (rep (contMap k (x : O S (τ : ℂ))) - rep (x : O S (τ : ℂ)))) L
  rw [Germ.coe_add, show ((∑ k ∈ L, (fun _ : ℂ => a k) *
      (rep (contMap k (x : O S (τ : ℂ))) - rep (x : O S (τ : ℂ))) : ℂ → ℂ) : Germ (𝓝 (τ : ℂ)) ℂ)
      = Germ.coeRingHom (𝓝 (τ : ℂ)) (R := ℂ) (∑ k ∈ L, (fun _ : ℂ => a k) *
      (rep (contMap k (x : O S (τ : ℂ))) - rep (x : O S (τ : ℂ)))) from rfl, hR]
  have hcr : ∀ g : ℂ → ℂ, Germ.coeRingHom (𝓝 (τ : ℂ)) (R := ℂ) g = (g : Germ (𝓝 (τ : ℂ)) ℂ) :=
    fun g => rfl
  simp only [hcr, Germ.coe_mul, Germ.coe_sub]
  rw [← hO]
  ring

end Loops

/-! ### One exponent for the whole of `V` and `W` -/

section Unif

variable {S : Set ℂ} {t₀ : ℂ}

/-- **Corollary mono with a uniform exponent.** Suppose the differences `γ G - G` are
combinations of finitely many `k G - G`, `k ∈ L` (true when `dim V < ∞`). Then at a puncture
with chart `E`, for every base point `E w₀` of the half plane `Re w < c` there is `e > 0` such that
every element `Σ a_i u_i` of `V` (any finite family of branches) is killed by `(T^e - 1)^{n+1}`,
and by `(T^e - 1)^n` when it lies in `W` (`Σ a_i = 0`). Here `n = q + 1`. -/
theorem cor_mono_unif (hSc : S.Countable) (ht₀ : t₀ ∉ S) {E : ℂ → ℂ} (hEc : Continuous E)
    {φ : O S t₀} {q : ℕ} (hN : NilsAtDeg (q + 1) φ E) (hD : DiffAtDeg q φ E)
    (L : Finset (Loop S t₀))
    (hL : ∀ γ : Loop S t₀, ∃ c : Loop S t₀ → ℂ, rep (contMap γ φ) =ᶠ[𝓝 t₀] fun z =>
        rep φ z + ∑ k ∈ L, c k * (rep (contMap k φ) z - rep φ z)) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∃ e : ℕ, 0 < e ∧
      ∀ {ι : Type} (s : Finset ι) (δ : ι → Path t₀ (E w₀)), (∀ i t, δ i t ∉ S) →
      ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) → (∀ i, F i 0 =ᶠ[𝓝 t₀] rep φ) →
      ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
        (∀ i, (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
        (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
        (∑ i ∈ s, a i = 0 →
          ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  classical
  obtain ⟨c, hcS, hmain⟩ := cor_mono hN hD
  refine ⟨c, hcS, fun w₀ hw₀ => ?_⟩
  have hE : E w₀ ∉ S := hcS w₀ hw₀
  have hpc := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ) (by
    rw [Complex.rank_real_complex]; norm_num) hSc
  obtain ⟨δ₀, hδ₀⟩ := hpc.joinedIn t₀ ht₀ (E w₀) hE
  have hδ₀' : ∀ t, δ₀ t ∉ S := hδ₀
  obtain ⟨F₀, hF₀, hF₀0⟩ := (rep_cont φ).2 (E w₀) δ₀ hδ₀'
  have hHex : ∀ γ : Loop S t₀, ∃ H : I → ℂ → ℂ, IsContinuation δ₀ H ∧
      H 0 =ᶠ[𝓝 t₀] rep (contMap γ φ) := fun γ => (rep_cont (contMap γ φ)).2 (E w₀) δ₀ hδ₀'
  choose H hH hH0 using hHex
  -- the fixed family: `δ₀` and the paths `k δ₀`, `k ∈ L`
  let δf : Option (Loop S t₀) → Path t₀ (E w₀) := fun o => o.elim δ₀ (fun k => k.1.trans δ₀)
  let Ff : Option (Loop S t₀) → I → ℂ → ℂ :=
    fun o => o.elim F₀ (fun k => transFam (contFam k φ) (H k))
  have hδf : ∀ o t, δf o t ∉ S := by
    rintro (_ | k) t
    · exact hδ₀' t
    · show (k.1.trans δ₀) t ∉ S
      rw [Path.trans_apply]; split_ifs
      · exact k.2 _
      · exact hδ₀' _
  have hFf : ∀ o, IsContinuation (δf o) (Ff o) := by
    rintro (_ | k)
    · exact hF₀
    · exact (end_trans k δ₀ φ (hH k) (hH0 k)).1
  have hFf0 : ∀ o, Ff o 0 =ᶠ[𝓝 t₀] rep φ := by
    rintro (_ | k)
    · exact hF₀0
    · exact (end_trans k δ₀ φ (hH k) (hH0 k)).2.1
  obtain ⟨u₀, hu₀, e, he, hkill⟩ := hmain w₀ hw₀ (Finset.insertNone L) δf hδf Ff hFf hFf0
  refine ⟨e, he, fun s δ hδ F hF hF0 u hu hue a => ?_⟩
  have hHc : IsPreconnected {w : ℂ | w.re < c} := (convex_halfSpace_re_lt c).isPreconnected
  have hw₀m : w₀ ∈ {w : ℂ | w.re < c} := hw₀
  have hu0 : (Ff none 1 ∘ E) =ᶠ[𝓝 w₀] u₀ none := (hu₀ none).2
  have huk : ∀ k, (H k 1 ∘ E) =ᶠ[𝓝 w₀] u₀ (some k) := fun k => by
    have := (hu₀ (some k)).2
    simp only [Ff, Option.elim, transFam_one] at this
    exact this
  -- every branch is a combination of the fixed family
  have hcomb : ∀ i, ∃ b : Loop S t₀ → ℂ, Set.EqOn (u i)
      (fun w => u₀ none w + ∑ k ∈ L, b k * (u₀ (some k) w - u₀ none w)) {w | w.re < c} := by
    intro i
    set γ : Loop S t₀ := ⟨(δ i).trans δ₀.symm, fun t => by
      rw [Path.trans_apply]; split_ifs
      · exact hδ i _
      · exact hδ₀' _⟩ with hγ
    obtain ⟨b, hb⟩ := hL γ
    refine ⟨b, ?_⟩
    have h1 : F i 1 =ᶠ[𝓝 (E w₀)] H γ 1 :=
      end_via_loop (δ i) δ₀ (hδ i) hδ₀' φ (hF i) (hF0 i) (hH γ) (hH0 γ)
    set C : I → ℂ → ℂ := fun t => F₀ t + ∑ k ∈ L, b k • (H k t + -F₀ t) with hCdef
    have hC : IsContinuation δ₀ C :=
      hF₀.add (isContinuation_finsum L fun k _ => ((hH k).add hF₀.neg).const_smul (b k))
    have hC0 : C 0 =ᶠ[𝓝 (δ₀ 0)] H γ 0 := by
      rw [δ₀.source]
      have hall : ∀ᶠ z in 𝓝 t₀, ∀ k ∈ L, H k 0 z = rep (contMap k φ) z :=
        (Filter.eventually_all_finset L).2 fun k _ => hH0 k
      filter_upwards [hall, hF₀0, hb, hH0 γ] with z h1 h2 h3 h4
      simp only [hCdef, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [h4, h3, h2]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h1 k hk]; ring
    have hC1 := hC.eventuallyEq δ₀.continuous (hH γ) (t₀ := 0) hC0 1
    rw [δ₀.target] at hC1
    have hFC : (F i 1 ∘ E) =ᶠ[𝓝 w₀] (C 1 ∘ E) :=
      (h1.trans hC1.symm).comp_tendsto hEc.continuousAt
    have hloc : u i =ᶠ[𝓝 w₀]
        (fun w => u₀ none w + ∑ k ∈ L, b k * (u₀ (some k) w - u₀ none w)) := by
      have hall : ∀ᶠ w in 𝓝 w₀, ∀ k ∈ L, H k 1 (E w) = u₀ (some k) w :=
        (Filter.eventually_all_finset L).2 fun k _ => huk k
      filter_upwards [hue i, hFC, hu0, hall] with w h1 h2 h3 h4
      simp only [Function.comp_apply] at h1 h2 h3
      rw [← h1, h2]
      simp only [hCdef, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      simp only [Ff, Option.elim] at h3
      rw [h3]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h4 k hk]; ring
    have hRA : AnalyticOnNhd ℂ
        (fun w => u₀ none w + ∑ k ∈ L, b k * (u₀ (some k) w - u₀ none w)) {w | w.re < c} :=
      fun w hw => ((hu₀ none).1 w hw).add (by
        have := Finset.analyticAt_sum L (f := fun k w => b k * (u₀ (some k) w - u₀ none w))
          (c := w) fun k _ =>
            analyticAt_const.mul (((hu₀ (some k)).1 w hw).sub ((hu₀ none).1 w hw))
        rwa [Finset.sum_fn] at this)
    exact (hu i).eqOn_of_preconnected_of_eventuallyEq hRA hHc hw₀m hloc
  choose b hb using hcomb
  set β : Option (Loop S t₀) → ℂ := fun o => o.elim (∑ i ∈ s, a i * (1 - ∑ k ∈ L, b i k))
    (fun k => ∑ i ∈ s, a i * b i k) with hβ
  have hid : ∀ z : ℂ, z.re < c →
      ∑ i ∈ s, a i * u i z = ∑ o ∈ Finset.insertNone L, β o * u₀ o z := by
    intro z hz
    rw [Finset.sum_insertNone]
    simp only [hβ, Option.elim]
    rw [Finset.sum_congr rfl fun i _ => by rw [hb i hz]]
    have e1 : ∀ i ∈ s, a i * (u₀ none z + ∑ k ∈ L, b i k * (u₀ (some k) z - u₀ none z)) =
        a i * u₀ none z - ∑ k ∈ L, a i * b i k * u₀ none z +
          ∑ k ∈ L, a i * b i k * u₀ (some k) z := by
      intro i _
      have : ∑ k ∈ L, a i * b i k * u₀ (some k) z - ∑ k ∈ L, a i * b i k * u₀ none z =
          ∑ k ∈ L, a i * (b i k * (u₀ (some k) z - u₀ none z)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [mul_add, Finset.mul_sum, ← this]; ring
    have e2 : ∀ i ∈ s, a i * (1 - ∑ k ∈ L, b i k) * u₀ none z =
        a i * u₀ none z - ∑ k ∈ L, a i * b i k * u₀ none z := by
      intro i _
      rw [mul_sub, mul_one, sub_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
      Finset.sum_comm (s := s) (t := L) (f := fun i k => a i * b i k * u₀ (some k) z)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  have hβsum : ∑ o ∈ Finset.insertNone L, β o = ∑ i ∈ s, a i := by
    rw [Finset.sum_insertNone]
    simp only [hβ, Option.elim, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := L) (t := s)]
    ring
  refine ⟨fun w hw => ?_, fun ha w hw => ?_⟩
  · rw [kSum_congr hid hw]; exact (hkill β).1 w hw
  · rw [kSum_congr hid hw]; exact (hkill β).2 (hβsum.trans ha) w hw

end Unif

/-! ### For a presentation -/

section Pres

open SemialgMoments.PSEval

/-- Lemma mg(1) and the degree bounds of Corollary mono on the same `Σ`. -/
theorem mono_pres_NR {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      0 < ρ₀ ∧ (∀ t : ℂ, ‖t‖ < ρ₀ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) ∧
      ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        (∃ φ : NR t₀ hS, rep (φ : O S t₀) =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) ∧
        ∀ φ : O S t₀, rep φ =ᶠ[𝓝 t₀] (fun z => ∑' m, M m * z ^ m) →
          (∀ p ∈ S, NilsAtDeg (q + 1) φ (chartAt p) ∧ DiffAtDeg q φ (chartAt p)) ∧
          NilsAtDeg (q + 1) φ chartInf ∧ DiffAtDeg q φ chartInf := by
  obtain ⟨S, B, hS, h0S, hSa, hB, hseed⟩ := pres_branch hM
  obtain ⟨ρ, hρ, hG⟩ := pres_hasSum hM
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseed)
  have hcl : IsClosed (S \ {0}) := (hS.subset Set.sdiff_subset).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 (by simp)
  have hfar : ∀ p ∈ S, p ≠ 0 → r ≤ ‖p‖ := by
    intro p hp hp0
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [mem_ball, dist_zero_right] using hlt) ⟨hp, hp0⟩
  refine ⟨S, hS, min (min ρ ε) r, h0S, hSa, lt_min (lt_min hρ hε) hr,
    fun t ht => hG t (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
  intro t₀ ht₀ ht₀ρ
  have h1 : ‖t₀‖ < ρ := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖t₀‖ < ε := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖t₀‖ < r := lt_of_lt_of_le ht₀ρ (min_le_right _ _)
  have hnS : t₀ ∉ S := fun h => absurd (hfar t₀ h ht₀) (not_le.2 h3)
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGB : B t₀ G := hεs (by simpa [dist_zero_right] using h2) ht₀
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 h1)
  have hcont : Cont S t₀ G := by
    refine ⟨hGa, fun x δ hδ => ?_⟩
    obtain ⟨F, hF, hF0, -⟩ := hB.exists_continuation δ.continuous (fun t => hδ t)
      (by rw [δ.source]; exact hGa) (by rw [δ.source]; exact hGB)
    exact ⟨F, hF, by rw [hF0]⟩
  let φ₀ : O S t₀ := ⟨(G : Germ (𝓝 t₀) ℂ), G, hcont, rfl⟩
  have hrep : rep φ₀ =ᶠ[𝓝 t₀] G := Germ.coe_eq.1 (rep_coe φ₀)
  have hpt : ∀ p ∈ S, p ≠ 0 → ‖t₀‖ < ‖p‖ := fun p hp hp0 => lt_of_lt_of_le h3 (hfar p hp hp0)
  have hN : NilsCond S φ₀ :=
    ⟨fun p hp => nilsAt_chartAt hM hS hB hρ hG h1 hGB hp (hSa p hp) (hpt p hp) φ₀ hrep,
    nilsAt_chartInf hM hS hB hρ hG h1 hGB φ₀ hrep⟩
  refine ⟨hnS, ⟨⟨φ₀, hN⟩, hrep⟩, fun φ hφ => ?_⟩
  exact ⟨fun p hp => ⟨nilsAtDeg_chartAt hM hS hB hρ hG h1 hGB hp (hSa p hp) (hpt p hp) φ hφ,
      diffAtDeg_chartAt hM hS hB hρ hG h1 hGB hp (hSa p hp) (hpt p hp) φ hφ⟩,
    nilsAtDeg_chartInf hM hS hB hρ hG h1 hGB φ hφ,
    diffAtDeg_chartInf hM hS hB hρ hG h1 hGB φ hφ⟩

/-- **Corollary mono.** Let `n = q + 1 ≥ 1` and let `M` have a presentation of dimension at most
`n`. There are a finite set `Σ ∋ 0` of algebraic numbers, a base point `τ > 0` with `(0, τ]`
free of `Σ`, and the germ `x` of `G` at `τ`, such that at every `p ∈ Σ` and at `∞` (chart `E`),
for every base point `E w₀` near the puncture there is one `e > 0` with `(T^e - 1)^{n+1} V = 0`
and `(T^e - 1)^n W = 0`: every finite combination `Σ a_i u_i` of branches of `G` at `E w₀` is
killed by `(T^e - 1)^{n+1}`, and by `(T^e - 1)^n` when `Σ a_i = 0`. Here `T` is the translation
`w ↦ w + 2πi` of the logarithmic coordinate. -/
theorem cor_mono_full {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (x : NR (τ : ℂ) hS),
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧ 0 < τ ∧ RayFree S τ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] (fun z => ∑' m, M m * z ^ m) ∧
      ∀ E : ℂ → ℂ, ((∃ p ∈ S, E = chartAt p) ∨ E = chartInf) →
      ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∃ e : ℕ, 0 < e ∧
        ∀ {ι : Type} (s : Finset ι) (δ : ι → Path (τ : ℂ) (E w₀)), (∀ i t, δ i t ∉ S) →
        ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) →
        (∀ i, F i 0 =ᶠ[𝓝 (τ : ℂ)] rep (x : O S (τ : ℂ))) →
        ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
          (∀ i, (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
          (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
          (∑ i ∈ s, a i = 0 →
            ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  obtain ⟨S, hS, ρ₀, h0S, hSa, hρ₀, hG, hall⟩ := mono_pres_NR hM
  set τ : ℝ := ρ₀ / 2 with hτdef
  have hτ : 0 < τ := by positivity
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hτρ₀ : ‖(τ : ℂ)‖ < ρ₀ := by rw [hτn]; linarith
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hray : RayFree S τ := by
    intro r hr hrτ
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hrn : ‖(r : ℂ)‖ < ρ₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
    exact (hall r hr0 hrn).1
  obtain ⟨hτS, ⟨φ, hφ⟩, hdeg⟩ := hall τ hτ0 hτρ₀
  set ρ : ℝ := 3 * ρ₀ / 4 with hρdef
  have hρ : ‖(τ : ℂ)‖ < ρ := by rw [hτn]; linarith
  have hCR : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ hρ :=
    ⟨absConv_of_hasSum ((norm_nonneg _).trans hρ.le) (by linarith) hG, φ,
      hφ.trans (Eventually.of_forall fun t => (eval_mk M t).symm)⟩
  set x := sumN hS hρ ⟨_, hCR⟩ with hxdef
  have hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] (fun z => ∑' m, M m * z ^ m) :=
    (sumN_spec hS hρ ⟨_, hCR⟩).trans (Eventually.of_forall fun t => eval_mk M t)
  have hQ := ArithVar.VarN.RayTop.latticeHyp S hS τ hτ hray h0S hSa (q + 1) M hM ρ hρ hCR
  have hfd := fd_span_C_of_Q _ hQ
  obtain ⟨L, hL⟩ := exists_loops hS x hfd
  obtain ⟨hNp, hNi, hDi⟩ := hdeg (x : O S (τ : ℂ)) hx
  refine ⟨S, hS, τ, x, h0S, hSa, hτ, hray, hx, fun E hE => ?_⟩
  rcases hE with ⟨p, hp, rfl⟩ | rfl
  · exact cor_mono_unif hS.countable hτS (differentiable_chartAt p).continuous (hNp p hp).1
      (hNp p hp).2 L hL
  · exact cor_mono_unif hS.countable hτS differentiable_chartInf.continuous hNi hDi L hL

end Pres

end SemialgMoments.MG

end
