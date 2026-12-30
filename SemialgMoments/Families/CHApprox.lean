module

public import SemialgMoments.Families.CHFaces
public import SemialgMoments.Families.TriGen

/-!
# Finite generation of face-adapted homology of the fibres (`FinCF`) and Lemma lattice

A relation in the abstract face-adapted relative homology of `F_s` (`CHFaces`) is a concrete
relation `cl Z = ∂ e + d + δ` between continuous chains. It is approximated through a
semialgebraic chart by `apx` (piecewise linear interpolation on a grid, read in the chart, then
precomposed with the clamp to the cube). The clamp makes `apx` blind to values off the cube,
keeps faces and *globally* degenerate cubes, and the result is semialgebraic.

* **`approx_main`**: a semialgebraic face-adapted relative cycle `Z` whose restriction is a
  relative boundary is homologous (`HomCF`) to a semialgebraic degenerate relative cycle.
* **`finCF`**: `FinCF 𝔇 s` holds for every `s ∈ ℂ`.
* **`latticeHyp`**: **Lemma lattice**, unconditionally.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp SemialgMoments.Families.Bern

local notation "Uℝ" => (Set.univ : Set ℝ)

/-! ## Interpolation of degenerate cubes -/

theorem hint_degen_insertNth {M : Type*} [AddCommGroup M] [Module ℝ M] {N p : ℕ} (n : ℕ)
    (hn : 0 < n) (E : (Fin N → ℂ) → M) {c : Cub (p + 1) N} {i : Fin (p + 1)}
    (hc : ∀ x t, c (Function.update x i t) = c x) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (x : Fin p → ℝ) : hint n E c (Fin.insertNth i e x) = hint n E (face i 0 c) x := by
  simp only [hint]
  rw [← (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i).sum_comp, Fintype.sum_prod_type]
  have hE : ∀ p' : Fin (n + 1) × (Fin p → Fin (n + 1)),
      (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i) p' = Fin.insertNth i p'.1 p'.2 := fun _ => rfl
  have hcg : ∀ (ν : Fin (n + 1)) (k : Fin p → Fin (n + 1)),
      c (gp n (Fin.insertNth i ν k)) = face i 0 c (gp n k) := by
    intro ν k
    rw [gp_insertNth, ← Fin.update_insertNth (α := fun _ => ℝ) i 0 _ (gp n k), hc]
    rfl
  simp only [hE, Wh_insertNth, hcg, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul,
    sum_hat n hn he]
  exact one_smul _ _

theorem hint_update_of_degen {M : Type*} [AddCommGroup M] [Module ℝ M] {N p : ℕ} (n : ℕ)
    (hn : 0 < n) (E : (Fin N → ℂ) → M) {c : Cub (p + 1) N} {i : Fin (p + 1)}
    (hc : ∀ x t, c (Function.update x i t) = c x) {y : Fin (p + 1) → ℝ} (hy : y ∈ cube (p + 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hint n E c (Function.update y i t) = hint n E c y := by
  have h1 : y = Fin.insertNth i (y i) (Fin.removeNth i y) := Fin.eq_insertNth_iff.2 ⟨rfl, rfl⟩
  have h2 : Function.update y i t = Fin.insertNth i t (Fin.removeNth i y) :=
    Fin.eq_insertNth_iff.2 ⟨by simp, by
      funext j; simp [Fin.removeNth, Function.update, Fin.succAbove_ne]⟩
  rw [h2, hint_degen_insertNth n hn E hc ht]
  conv_rhs => rw [h1]
  rw [hint_degen_insertNth n hn E hc ⟨hy.1 i, hy.2 i⟩]

/-! ## The clamp on concrete cubes -/

/-- The clamp of a real number. -/
def clamp1 (t : ℝ) : ℝ := ((Set.projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ)

theorem clamp1_mem (t : ℝ) : clamp1 t ∈ Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).2

theorem clampR_apply {q : ℕ} (x : Fin q → ℝ) (i : Fin q) : clampR x i = clamp1 (x i) := rfl

theorem clampR_update {q : ℕ} (x : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    clampR (Function.update x j t) = Function.update (clampR x) j (clamp1 t) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [clampR_apply]
  · simp [clampR_apply, hi]

theorem clampR_insertNth {q : ℕ} (i : Fin (q + 1)) (b : Bool) (x : Fin q → ℝ) :
    clampR (Fin.insertNth i (ev b) x) = Fin.insertNth i (ev b) (clampR x) := by
  have h := clampI_insertNth i (CubHom.ev b) x
  rw [evI] at h
  have h2 := coe_insertNth i (CubHom.ev b) (clampI x)
  rw [evI] at h2
  funext m
  simp only [clampR]
  rw [h]
  exact congrFun h2 m

theorem sa_clampR {q : ℕ} : SA ∅ (clampR (q := q)) := by
  have : clampR (q := q) = fun x : Fin q → ℝ => fun i => max 0 (min 1 (x i)) := by
    funext x i
    simp [clampR_apply, clamp1, Set.coe_projIcc]
  rw [this]
  exact SA.pi fun i => by sadef

theorem contTail (q : ℕ) : Continuous fun v : Fin (q + 1) → ℝ => Fin.tail v :=
  continuous_pi fun i => continuous_apply i.succ

/-! ## The approximation -/

section Apx

variable {𝔇 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)} {V : Type} [Fintype V] {kp : Set ℝ}

/-- **The approximation of a cube.** -/
def apx (C : Chart 𝔇 S V kp) (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) :
    Cub p 𝔇.N :=
  (C.Ψ ∘ Gh n vtx c) ∘ clampR

variable (C : Chart 𝔇 S V kp) {n : ℕ} {vtx : (Fin 𝔇.N → ℂ) → V}

theorem face_apx (hn : 0 < n) {p : ℕ} (c : Cub (p + 1) 𝔇.N) (i : Fin (p + 1)) (b : Bool) :
    face i (ev b) (apx C n vtx c) = apx C n vtx (face i (ev b) c) := by
  funext x
  simp only [apx, face, Function.comp]
  rw [clampR_insertNth]
  exact congrArg C.Ψ (congrFun (face_Gh n hn vtx c i b) (clampR x))

theorem apx_cl (hn : 0 < n) {p : ℕ} (c : Cub p 𝔇.N) :
    apx C n vtx (c ∘ clampR) = apx C n vtx c := by
  have : Gh n vtx (c ∘ clampR) = Gh n vtx c := by
    funext y v
    rw [Gh_apply, Gh_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, clampR_of_mem (gp_mem_cube n hn k)]
  simp only [apx, this]

theorem apx_mem (hn : 0 < n) {p : ℕ} {c : Cub p 𝔇.N} (h : Star C n vtx c) (x : Fin p → ℝ) :
    apx C n vtx c x ∈ S ∧ ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) →
      𝔇.z (c (clampR x)) i = ε → 𝔇.z (apx C n vtx c x) i = ε :=
  (psiGh_props hn h).2 _ (clampR_mem_cube x)

theorem apx_cont (hn : 0 < n) {p : ℕ} {c : Cub p 𝔇.N} (h : Star C n vtx c) :
    Continuous (apx C n vtx c) :=
  (psiGh_props hn h).1.comp_continuous continuous_clampR clampR_mem_cube

theorem apx_degen (hn : 0 < n) {p : ℕ} {c : Cub p 𝔇.N} (hc : Degen c) :
    Degen (apx C n vtx c) := by
  obtain ⟨j, hj⟩ := hc
  cases p with
  | zero => exact j.elim0
  | succ p =>
    refine ⟨j, fun x t => ?_⟩
    simp only [apx, Function.comp]
    rw [clampR_update]
    exact congrArg C.Ψ (hint_update_of_degen n hn _ hj (clampR_mem_cube x) (clamp1_mem t))

theorem sa_apx (C : Chart 𝔇 S V Uℝ) {p : ℕ} (c : Cub p 𝔇.N) : SA Uℝ (apx C n vtx c) :=
  (C.sa.comp (sa_Gh n vtx c).of_empty).comp sa_clampR.of_empty

theorem mem_DF_of {s : ℂ} {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.F s) {j : Fin (𝔇.q + 1)} {ε : ℂ}
    (hε : ε = 0 ∨ ε = 1) (h : 𝔇.z y j = ε) : y ∈ 𝔇.D ∩ 𝔇.F s :=
  ⟨⟨hy.1, j, by rw [h]; exact hε⟩, hy⟩

theorem apx_inFace (hn : 0 < n) {s : ℂ} (hSF : S ⊆ 𝔇.F s) {p : ℕ} {c : Cub p 𝔇.N}
    (h : Star C n vtx c) (hc : InFace 𝔇 c) :
    InFace 𝔇 (apx C n vtx c) ∧ ∀ x, apx C n vtx c x ∈ 𝔇.D ∩ 𝔇.F s := by
  obtain ⟨j, ε, hε, hz⟩ := hc
  have key : ∀ x, 𝔇.z (apx C n vtx c x) j = ε := fun x =>
    (apx_mem C hn h x).2 j ε hε (hz _ (clampR_mem_cube x))
  exact ⟨⟨j, ε, hε, fun x _ => key x⟩, fun x => mem_DF_of (hSF (apx_mem C hn h x).1) hε (key x)⟩

theorem opC_cl_apx (hn : 0 < n) {p : ℕ} (X : Chain p 𝔇.N) :
    opC (apx C n vtx) (cl X) = opC (apx C n vtx) X := by
  simp only [opC, cl, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext c
  exact apx_cl C hn c

end Apx

/-! ## Homotopies which are the identity on the cube -/

section EqOn

variable {𝔇 : CubeDatum}

theorem homCF_opC_eqOn_succ {p : ℕ} {S T : Set (Fin 𝔇.N → ℂ)} {Y : Chain (p + 1) 𝔇.N}
    (G : ∀ {p : ℕ}, Cub p 𝔇.N → Cub p 𝔇.N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) 𝔇.N) (i : Fin (p + 1)) (b : Bool),
      face i (ev b) (G c) = G (face i (ev b) c))
    (hY : SuppInC Y S) (hbY : SuppInC (bdry Y) T) (hbF : ∀ c ∈ (bdry Y).support, InFace 𝔇 c)
    (hGY : ∀ c ∈ Y.support, EqOn (G c) c (cube (p + 1)))
    (hGb : ∀ c ∈ (bdry Y).support, EqOn (G c) c (cube p)) :
    HomCF 𝔇 S T Y (opC G Y) := by
  have heq : ∀ {r : ℕ} (c : Cub r 𝔇.N), EqOn (G c) c (cube r) →
      EqOn (homCube G id c) (c ∘ Fin.tail) (cube (r + 1)) := fun c hc v hv => by
    simp only [homCube, id, Function.comp]
    rw [hc (tail_mem_cube hv), ← add_smul, sub_add_cancel, one_smul]
  refine ⟨homChain G id Y, homChain G id (bdry Y), fun c' hc' => ?_, fun c' hc' => ?_,
    fun c' hc' => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
    have h := heq c (hGY c hc)
    refine ⟨((hY c hc).1.comp (contTail _).continuousOn fun v hv => tail_mem_cube hv).congr h,
      fun v hv => ?_⟩
    rw [h hv]; exact (hY c hc).2 _ (tail_mem_cube hv)
  · obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
    have h := heq c (hGb c hc)
    refine ⟨((hbY c hc).1.comp (contTail _).continuousOn fun v hv => tail_mem_cube hv).congr h,
      fun v hv => ?_⟩
    rw [h hv]; exact (hbY c hc).2 _ (tail_mem_cube hv)
  · obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
    have h := heq c (hGb c hc)
    obtain ⟨j, ε, hε, hz⟩ := hbF c hc
    exact Or.inl ⟨j, ε, hε, fun v hv => by rw [h hv]; exact hz _ (tail_mem_cube hv)⟩
  · rw [bdry_homChain G hG id Y, push_id, push_id]; abel

theorem homCF_opC_eqOn_zero {S T : Set (Fin 𝔇.N → ℂ)} {Y : Chain 0 𝔇.N}
    (G : Cub 0 𝔇.N → Cub 0 𝔇.N) (hGY : ∀ c ∈ Y.support, EqOn (G c) c (cube 0)) :
    HomCF 𝔇 S T Y (opC G Y) := by
  have h0 : ∀ x : Fin 0 → ℝ, x ∈ cube 0 := fun x => ⟨fun i => i.elim0, fun i => i.elim0⟩
  have : opC G Y = Y := by
    simp only [opC, Finsupp.mapDomain.addMonoidHom_apply]
    rw [Finsupp.mapDomain_congr (g := id) fun c hc => funext fun x => hGY c hc (h0 x),
      Finsupp.mapDomain_id]
  rw [this]; exact HomCF.refl S T Y

end EqOn

/-! ## The main approximation -/

variable {𝔇 : CubeDatum} {s : ℂ}

/-- **Approximation of a face-adapted relative boundary.** -/
theorem approx_main {q : ℕ} {Z : Chain q 𝔇.N} (hZr : RelCycC q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s))
    (hZf : BdryInFaces 𝔇 q Z) (h : Φ 𝔇 s Z ∈ CubHom.relBndK (PF 𝔇 s) q) :
    ∃ W : Chain q 𝔇.N, RelCycC q W (𝔇.F s) (𝔇.D ∩ 𝔇.F s) ∧ (∀ c ∈ W.support, SA Uℝ c) ∧
      BdryInFaces 𝔇 q W ∧ (∀ c ∈ W.support, Degen c) ∧
      HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z W := by
  have hZc : SuppInC Z (𝔇.F s) := hZr.supp
  obtain ⟨e, d, δ, hcl, he, hd, hδ⟩ := bridge_relK (fun c hc => hZc c hc) h
  have heC : SuppInC e (𝔇.F s) := fun c hc => ⟨(he c hc).1.continuousOn, fun x _ => (he c hc).2 x⟩
  have hdC : SuppInC d (𝔇.F s) :=
    fun c hc => ⟨(hd c hc).1.continuousOn, fun x _ => ((hd c hc).2.1 x).2⟩
  have hδC : SuppInC δ (𝔇.F s) :=
    fun c hc => ⟨(hδ c hc).1.continuousOn, fun x _ => (hδ c hc).2.1 x⟩
  set K := chainImg Z ∪ chainImg e ∪ chainImg d ∪ chainImg δ with hK
  have hKc : IsCompact K := (((isCompact_chainImg hZc).union (isCompact_chainImg heC)).union
    (isCompact_chainImg hdC)).union (isCompact_chainImg hδC)
  have hKF : K ⊆ 𝔇.F s := union_subset (union_subset (union_subset (chainImg_sub hZc)
    (chainImg_sub heC)) (chainImg_sub hdC)) (chainImg_sub hδC)
  obtain ⟨M, hM⟩ := exists_SCg hKc hKF
  obtain ⟨V, hV, ⟨C⟩⟩ := exists_chartg 𝔇 s M
  have hSF : SCg 𝔇 s M ⊆ 𝔇.F s := SCg_sub_F M
  have hx0 : ∀ r : ℕ, (fun _ => (0 : ℝ)) ∈ cube r := fun r => ⟨fun _ => le_rfl, fun _ => zero_le_one⟩
  rcases isEmpty_or_nonempty V with hVe | hVne
  · have hZ0 : Z = 0 := by
      ext c
      by_contra hc
      obtain ⟨-, h1⟩ := C.simplex _
        (hM (Or.inl (Or.inl (Or.inl (mem_chainImg (Finsupp.mem_support_iff.2 hc) (hx0 q))))))
      simp at h1
    refine ⟨0, relCycC_zero, fun c hc => by simp at hc, bdryInFaces_zero 𝔇,
      fun c hc => by simp at hc, ?_⟩
    rw [hZ0]; exact HomCF.refl _ _ _
  -- the star condition for all cubes involved, lifted to degree `q + 1`
  set s1 : Finset (Cub (q + 1) 𝔇.N) :=
    e.support ∪ (Z.support ∪ d.support ∪ δ.support).image (fun c => c ∘ Fin.tail) with hs1
  set Zs : Chain (q + 1) 𝔇.N := ∑ c ∈ s1, Finsupp.single c 1 with hZs
  have hZs_supp : ∀ c, c ∈ Zs.support ↔ c ∈ s1 := by
    intro c
    simp [hZs, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hZsC : SuppInC Zs (SCg 𝔇 s M) := by
    intro c hc
    rcases Finset.mem_union.1 ((hZs_supp c).1 hc) with hce | hci
    · exact ⟨(he c hce).1.continuousOn,
        fun x hx => hM (Or.inl (Or.inl (Or.inr (mem_chainImg hce hx))))⟩
    · obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 hci
      have hcont : ContinuousOn c0 (cube q) ∧ ∀ y ∈ cube q, c0 y ∈ SCg 𝔇 s M := by
        rcases Finset.mem_union.1 hc0 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h2 | h2
          · exact ⟨(hZc c0 h2).1,
              fun y hy => hM (Or.inl (Or.inl (Or.inl (mem_chainImg h2 hy))))⟩
          · exact ⟨(hdC c0 h2).1, fun y hy => hM (Or.inl (Or.inr (mem_chainImg h2 hy)))⟩
        · exact ⟨(hδC c0 h1).1, fun y hy => hM (Or.inr (mem_chainImg h1 hy))⟩
      exact ⟨hcont.1.comp (contTail q).continuousOn (fun v hv => tail_mem_cube hv),
        fun v hv => hcont.2 _ (tail_mem_cube hv)⟩
  obtain ⟨n, vtx, hn, hst⟩ := exists_starC (C := C) hZsC
  have hface0 : ∀ c : Cub q 𝔇.N, face 0 (ev false) (c ∘ Fin.tail) = c := fun c => by
    funext x
    simp only [face, Function.comp]
    rw [Fin.insertNth_zero', Fin.tail_cons]
  have hstL : ∀ c ∈ Z.support ∪ d.support ∪ δ.support, Star C n vtx c := fun c hc => by
    have := (hst _ ((hZs_supp _).2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hc)))).face hn 0 false
    rwa [hface0] at this
  have hstZ : ∀ c ∈ Z.support, Star C n vtx c := fun c hc => hstL c (by simp [hc])
  have hstd : ∀ c ∈ d.support, Star C n vtx c := fun c hc => hstL c (by simp [hc])
  have hstδ : ∀ c ∈ δ.support, Star C n vtx c := fun c hc => hstL c (by simp [hc])
  have hste : ∀ c ∈ e.support, Star C n vtx c :=
    fun c hc => hst c ((hZs_supp c).2 (Finset.mem_union_left _ hc))
  have hstb : ∀ {p : ℕ} {X : Chain (p + 1) 𝔇.N}, (∀ c ∈ X.support, Star C n vtx c) →
      ∀ c ∈ (bdry X).support, Star C n vtx c := fun hX c hc => by
    obtain ⟨c0, hc0, i, b, rfl⟩ := mem_support_bdry hc
    exact (hX c0 hc0).face hn i b
  have hdF : ∀ c ∈ d.support, InFace 𝔇 c := fun c hc => by
    obtain ⟨-, -, j, b, hj⟩ := hd c hc
    exact ⟨j, fv b, fv_cases b, fun x _ => hj x⟩
  -- the relation, approximated
  have hbA : ∀ {p : ℕ} (X : Chain (p + 1) 𝔇.N),
      bdry (opC (apx C n vtx) X) = opC (apx C n vtx) (bdry X) :=
    fun X => bdry_opC (fun c => apx C n vtx c) (fun c i b => face_apx C hn c i b) X
  have hrel : opC (apx C n vtx) Z = bdry (opC (apx C n vtx) e) + opC (apx C n vtx) d +
      opC (apx C n vtx) δ := by
    have := congrArg (opC (apx C n vtx)) hcl
    rwa [opC_cl_apx C hn, map_add, map_add, ← hbA] at this
  have hsuppA : ∀ {p : ℕ} {X : Chain p 𝔇.N}, (∀ c ∈ X.support, Star C n vtx c) →
      SuppInC (opC (apx C n vtx) X) (𝔇.F s) := fun hX c' hc' => by
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc'
    exact ⟨(apx_cont C hn (hX c hc)).continuousOn, fun x _ => hSF (apx_mem C hn (hX c hc) x).1⟩
  have hfaceA : ∀ {p : ℕ} {X : Chain p 𝔇.N}, (∀ c ∈ X.support, Star C n vtx c) →
      (∀ c ∈ X.support, InFace 𝔇 c) → ∀ c' ∈ (opC (apx C n vtx) X).support,
        InFace 𝔇 c' ∧ ContinuousOn c' (cube p) ∧ ∀ x ∈ cube p, c' x ∈ 𝔇.D ∩ 𝔇.F s :=
    fun hX hXf c' hc' => by
      obtain ⟨c, hc, rfl⟩ := mem_support_opC hc'
      have h2 := apx_inFace C hn hSF (hX c hc) (hXf c hc)
      exact ⟨h2.1, (apx_cont C hn (hX c hc)).continuousOn, fun x _ => h2.2 x⟩
  have h4 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (opC (apx C n vtx) Z) (opC (apx C n vtx) δ) := by
    refine ⟨opC (apx C n vtx) e, opC (apx C n vtx) d, hsuppA hste,
      fun c' hc' => ⟨(hfaceA hstd hdF c' hc').2.1, (hfaceA hstd hdF c' hc').2.2⟩,
      fun c' hc' => Or.inl (hfaceA hstd hdF c' hc').1, ?_⟩
    rw [hrel]; abel
  have hWsa : ∀ c ∈ (opC (apx C n vtx) δ).support, SA Uℝ c := fun c' hc' => by
    obtain ⟨c, -, rfl⟩ := mem_support_opC hc'
    exact sa_apx C c
  have hWd : ∀ c ∈ (opC (apx C n vtx) δ).support, Degen c := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc'
    exact apx_degen C hn (hδ c hc).2.2
  have hWc : SuppInC (opC (apx C n vtx) δ) (𝔇.F s) := hsuppA hstδ
  have hinv : ∀ {p : ℕ} (c : Cub p 𝔇.N), Star C n vtx c →
      EqOn ((C.Ψ ∘ C.L) ∘ c) c (cube p) := fun c hc x hx => C.inv _ (hc.2.1 x hx)
  have hpsiS : ∀ {p : ℕ} {X : Chain p 𝔇.N}, (∀ c ∈ X.support, Star C n vtx c) →
      SuppInC (opC (fun c => C.Ψ ∘ Gh n vtx c) X) (𝔇.F s) := fun hX c' hc' => by
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc'
    obtain ⟨hcont, hpt⟩ := psiGh_props hn (hX c hc)
    exact ⟨hcont, fun x hx => hSF (hpt x hx).1⟩
  have hcomp : ∀ {p : ℕ} (X : Chain p 𝔇.N), opC (fun c => c ∘ clampR)
      (opC (fun c => C.Ψ ∘ Gh n vtx c) X) = opC (apx C n vtx) X := fun X => by
    simp only [opC, Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    rfl
  cases q with
  | zero =>
    refine ⟨_, hWc, hWsa, trivial, hWd, ?_⟩
    have h1 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z (TrivChains.push (C.Ψ ∘ C.L) Z) :=
      homCF_opC_eqOn_zero (fun c => (C.Ψ ∘ C.L) ∘ c) fun c hc => hinv c (hstZ c hc)
    have h2 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push (C.Ψ ∘ C.L) Z)
        (opC (fun c => C.Ψ ∘ Gh n vtx c) Z) := by
      refine ⟨homChainW C.L (Gh n vtx) C.Ψ Z, 0, fun c'' hc'' => ?_, suppInC_zero _,
        allGood_zero, ?_⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        obtain ⟨hcont, hpt⟩ := homCubeW_props hn (hstZ c' hc')
        exact ⟨hcont, fun v hv => hSF (hpt v hv).1⟩
      · rw [bdry_homChainW0, add_zero]
    have h3 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (opC (fun c => C.Ψ ∘ Gh n vtx c) Z)
        (opC (apx C n vtx) Z) := by
      rw [← hcomp]
      exact homCF_opC_eqOn_zero (fun c => c ∘ clampR) fun c _ x hx => by
        simp only [Function.comp, clampR_of_mem hx]
    exact h1.trans (h2.trans (h3.trans h4))
  | succ p =>
    have hZb : SuppInC (bdry Z) (𝔇.D ∩ 𝔇.F s) := hZr.2
    have hstbZ := hstb hstZ
    have hbW : bdry (opC (apx C n vtx) δ) =
        opC (apx C n vtx) (bdry Z) - opC (apx C n vtx) (bdry d) := by
      have hδe : opC (apx C n vtx) δ = opC (apx C n vtx) Z - bdry (opC (apx C n vtx) e) -
          opC (apx C n vtx) d := by rw [hrel]; abel
      rw [hδe, map_sub, map_sub, bdry_bdry, sub_zero, hbA, hbA]
    have hbdF : ∀ c ∈ (bdry d).support, InFace 𝔇 c := fun c hc => by
      obtain ⟨c0, hc0, i, b, rfl⟩ := mem_support_bdry hc
      obtain ⟨-, -, j, b', hj⟩ := hd c0 hc0
      exact ⟨j, fv b', fv_cases b', fun x _ => hj _⟩
    have hWb : ∀ c ∈ (bdry (opC (apx C n vtx) δ)).support,
        InFace 𝔇 c ∧ ContinuousOn c (cube p) ∧ ∀ x ∈ cube p, c x ∈ 𝔇.D ∩ 𝔇.F s := by
      intro c hc
      rw [hbW] at hc
      rcases Finset.mem_union.1 (Finsupp.support_sub hc) with h1 | h1
      · exact hfaceA hstbZ hZf c h1
      · exact hfaceA (hstb hstd) hbdF c h1
    refine ⟨_, ⟨hWc, fun c hc => (hWb c hc).2⟩, hWsa, fun c hc => (hWb c hc).1, hWd, ?_⟩
    have h1 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z (TrivChains.push (C.Ψ ∘ C.L) Z) :=
      homCF_opC_eqOn_succ (fun c => (C.Ψ ∘ C.L) ∘ c) (fun c i b => rfl) hZc hZb hZf
        (fun c hc => hinv c (hstZ c hc)) (fun c hc => hinv c (hstbZ c hc))
    have h2 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push (C.Ψ ∘ C.L) Z)
        (opC (fun c => C.Ψ ∘ Gh n vtx c) Z) := by
      refine ⟨homChainW C.L (Gh n vtx) C.Ψ Z, homChainW C.L (Gh n vtx) C.Ψ (bdry Z),
        fun c'' hc'' => ?_, fun c'' hc'' => ?_, fun c'' hc'' => ?_, ?_⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        obtain ⟨hcont, hpt⟩ := homCubeW_props hn (hstZ c' hc')
        exact ⟨hcont, fun v hv => hSF (hpt v hv).1⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        obtain ⟨hcont, hpt⟩ := homCubeW_props hn (hstbZ c' hc')
        obtain ⟨j, ε, hε, hz⟩ := hZf c' hc'
        exact ⟨hcont, fun v hv => mem_DF_of (hSF (hpt v hv).1) hε
          ((hpt v hv).2 j ε hε (hz _ (tail_mem_cube hv)))⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        obtain ⟨-, hpt⟩ := homCubeW_props hn (hstbZ c' hc')
        obtain ⟨j, ε, hε, hz⟩ := hZf c' hc'
        exact Or.inl ⟨j, ε, hε, fun v hv => (hpt v hv).2 j ε hε (hz _ (tail_mem_cube hv))⟩
      · rw [bdry_homChainW C.L (Gh n vtx) (fun c i b => face_Gh n hn vtx c i b) C.Ψ]; abel
    have hbpsi : bdry (opC (fun c => C.Ψ ∘ Gh n vtx c) Z) =
        opC (fun c => C.Ψ ∘ Gh n vtx c) (bdry Z) :=
      bdry_opC (fun c => C.Ψ ∘ Gh n vtx c) (fun c i b => by
        funext x; exact congrArg C.Ψ (congrFun (face_Gh n hn vtx c i b) x)) Z
    have hpsiF : ∀ c'' ∈ (bdry (opC (fun c => C.Ψ ∘ Gh n vtx c) Z)).support,
        InFace 𝔇 c'' ∧ ContinuousOn c'' (cube p) ∧ ∀ x ∈ cube p, c'' x ∈ 𝔇.D ∩ 𝔇.F s := by
      intro c'' hc''
      rw [hbpsi] at hc''
      obtain ⟨c', hc', rfl⟩ := mem_support_opC hc''
      obtain ⟨hcont, hpt⟩ := psiGh_props hn (hstbZ c' hc')
      obtain ⟨j, ε, hε, hz⟩ := hZf c' hc'
      have key : ∀ x ∈ cube p, 𝔇.z ((C.Ψ ∘ Gh n vtx c') x) j = ε :=
        fun x hx => (hpt x hx).2 j ε hε (hz x hx)
      exact ⟨⟨j, ε, hε, key⟩, hcont, fun x hx => mem_DF_of (hSF (hpt x hx).1) hε (key x hx)⟩
    have h3 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (opC (fun c => C.Ψ ∘ Gh n vtx c) Z)
        (opC (apx C n vtx) Z) := by
      rw [← hcomp]
      refine homCF_opC_eqOn_succ (fun c => c ∘ clampR) (fun c i b => ?_) (hpsiS hstZ)
        (fun c hc => ⟨(hpsiF c hc).2.1, (hpsiF c hc).2.2⟩) (fun c hc => (hpsiF c hc).1)
        (fun c _ x hx => by simp only [Function.comp, clampR_of_mem hx])
        (fun c _ x hx => by simp only [Function.comp, clampR_of_mem hx])
      funext x
      simp only [face, Function.comp]
      rw [clampR_insertNth]
    exact h1.trans (h2.trans (h3.trans h4))

/-! ## `FinCF` and Lemma lattice -/

theorem Φ_relCycK_of {q : ℕ} {Z : Chain q 𝔇.N} (hr : RelCycC q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s))
    (hf : BdryInFaces 𝔇 q Z) : Φ 𝔇 s Z ∈ CubHom.relCycK (PF 𝔇 s) q := by
  cases q with
  | zero => exact Submodule.mem_top
  | succ p =>
    exact Φ_relCycK (fun c hc => hr.supp c hc) fun c hc =>
      ⟨⟨(hr.2 c hc).1, fun x hx => ((hr.2 c hc).2 x hx).2⟩, hf c hc⟩

variable (𝔇 s) in
/-- **Finite generation of face-adapted homology of the fibres, for every `s`.** -/
theorem finCF : FinCF 𝔇 s := by
  obtain ⟨S0, -, hS0⟩ := fgRelF 𝔇 s 𝔇.q
  set M₀ : Set (CubHom.Ch 𝔇.q ↥(𝔇.F s)) := Φ 𝔇 s '' {Z | SAF 𝔇 s Z} with hM₀
  have hM : M₀ ⊆ ((Submodule.span ℤ ↑S0 ⊔ CubHom.relBndK (PF 𝔇 s) 𝔇.q :
      Submodule ℤ (CubHom.Ch 𝔇.q ↥(𝔇.F s))) : Set (CubHom.Ch 𝔇.q ↥(𝔇.F s))) := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact hS0 (Φ_relCycK_of hZ.1 hZ.2.2)
  obtain ⟨T, hTM, hT⟩ := CubHom.fg_select (B := CubHom.relBndK (PF 𝔇 s) 𝔇.q) (S := S0)
    (M₀ := M₀) hM
  have hpre : ∀ τ ∈ T, ∃ Z, SAF 𝔇 s Z ∧ Φ 𝔇 s Z = τ := fun τ hτ => hTM hτ
  choose! Gc hGc hGcΦ using hpre
  refine ⟨T.card, fun i => Gc (T.equivFin.symm i), fun i => hGc _ (T.equivFin.symm i).2,
    fun Z hZ => ?_⟩
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT ⟨Z, hZ, rfl⟩)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  set X := ∑ τ ∈ T, r τ • Gc τ with hX
  have hXs : SAF 𝔇 s X := Finset.sum_induction _ (SAF 𝔇 s) (fun _ _ h h' => h.add h') SAF.zero
    fun τ hτ => (hGc τ hτ).zsmul (r τ)
  have hZ' : SAF 𝔇 s (Z - X) := by
    have : Z - X = Z + (-1 : ℤ) • X := by rw [neg_one_zsmul, sub_eq_add_neg]
    rw [this]; exact hZ.add (hXs.zsmul _)
  have hΦ : Φ 𝔇 s (Z - X) ∈ CubHom.relBndK (PF 𝔇 s) 𝔇.q := by
    have e1 : Φ 𝔇 s X = y := by
      rw [hX, map_sum, ← hr]
      exact Finset.sum_congr rfl fun τ hτ => by rw [map_zsmul, hGcΦ τ hτ]
    rw [map_sub, e1, ← hyβ, add_sub_cancel_left]
    exact hβ
  obtain ⟨W, hWr, hWsa, hWf, hWd, hH⟩ := approx_main hZ'.1 hZ'.2.2 hΦ
  refine ⟨1, one_ne_zero, fun i => r (T.equivFin.symm i), W, ⟨hWr, hWsa, hWf⟩, hWd, ?_⟩
  have hsum : ∑ i, r (T.equivFin.symm i) • Gc (T.equivFin.symm i) = X := by
    rw [Equiv.sum_comp T.equivFin.symm (fun τ : T => r τ • Gc τ)]
    exact Finset.sum_coe_sort T (fun τ => r τ • Gc τ)
  obtain ⟨e, d, he, hd, hg, heq⟩ := hH
  exact ⟨e, d, he, hd, hg, by rw [one_smul, hsum, ← heq]; abel⟩

/-- **Lemma lattice** (`lem:lattice`), unconditionally. -/
theorem latticeHyp : ThmE.Analytic.LatticeHyp :=
  latticeHyp_of_finCF fun 𝔇 => ⟨∅, countable_empty, fun s _ => finCF 𝔇 s⟩

end SemialgMoments.ArithVar.VarN.RayTop
