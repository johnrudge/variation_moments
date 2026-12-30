module

public import SemialgMoments.Families.SimpApprox

/-!
# Simplicial approximation through a semialgebraic chart, II

**`approx_chart`**: a smooth relative cycle `Z₁` of `(S, D ∩ F_s)`, `S ⊆ F_s`, whose boundary is grid
face-adapted at level `k`, is `HomCFK k`-homologous in `(F_s, D ∩ F_s)` to `Z₃ = Ψ ∘ hint(vtx ∘ Z₁)`,
a relative cycle by cubes semialgebraic over `∅` whose boundary is grid face-adapted at level `k`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp SemialgMoments.Families.Bern

variable {𝔇 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)} {V : Type} [Fintype V] {kp : Set ℝ} {C : Chart 𝔇 S V kp}

theorem continuous_tail' {p : ℕ} : Continuous (fun v : Fin (p + 1) → ℝ => Fin.tail v) :=
  contDiff_tail.continuous

theorem psiGh_props {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p : ℕ} {c : Cub p 𝔇.N}
    (h : Star C n vtx c) :
    ContinuousOn (C.Ψ ∘ Gh n vtx c) (cube p) ∧ ∀ x ∈ cube p, (C.Ψ ∘ Gh n vtx c) x ∈ S ∧
      ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z (c x) i = ε →
        𝔇.z ((C.Ψ ∘ Gh n vtx c) x) i = ε := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨C.contΨ.comp (continuous_Gh n vtx c).continuousOn fun x hx => by
    simpa using (comb_mem hn h hx h1).1, fun x hx => ?_⟩
  have := comb_mem hn h hx h1
  simp only [sub_self, zero_smul, one_smul, zero_add] at this
  exact ⟨this.2.1, this.2.2⟩

theorem homCubeW_props {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p : ℕ} {c : Cub p 𝔇.N}
    (h : Star C n vtx c) :
    ContinuousOn (homCubeW C.L (Gh n vtx) C.Ψ c) (cube (p + 1)) ∧
      ∀ v ∈ cube (p + 1), homCubeW C.L (Gh n vtx) C.Ψ c v ∈ S ∧
        ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z (c (Fin.tail v)) i = ε →
          𝔇.z (homCubeW C.L (Gh n vtx) C.Ψ c v) i = ε := by
  refine ⟨?_, fun v hv => (comb_mem hn h (tail_mem_cube hv) ⟨hv.1 0, hv.2 0⟩).2⟩
  have hLc : ContinuousOn (fun v : Fin (p + 1) → ℝ => C.L (c (Fin.tail v))) (cube (p + 1)) :=
    (C.contL.comp h.1 fun x hx => h.2.1 x hx).comp continuous_tail'.continuousOn
      fun v hv => tail_mem_cube hv
  have hin : ContinuousOn (fun v : Fin (p + 1) → ℝ =>
      (1 - v 0) • C.L (c (Fin.tail v)) + v 0 • Gh n vtx c (Fin.tail v)) (cube (p + 1)) :=
    ((continuousOn_const.sub (continuous_apply 0).continuousOn).smul hLc).add
      ((continuous_apply 0).continuousOn.smul
        ((continuous_Gh n vtx c).comp continuous_tail').continuousOn)
  exact C.contΨ.comp hin fun v hv => (comb_mem hn h (tail_mem_cube hv) ⟨hv.1 0, hv.2 0⟩).1

theorem gridInFace_psiGh {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p k : ℕ}
    {c : Cub p 𝔇.N} (h : Star C n vtx c) (hg : GridInFace 𝔇 k c) :
    GridInFace 𝔇 k (C.Ψ ∘ Gh n vtx c) := fun j hj => by
  obtain ⟨i, ε, hε, hc⟩ := hg j hj
  exact ⟨i, ε, hε, fun x hx => ((psiGh_props hn h).2 _ (cell_mem_cube hj hx)).2 i ε hε (hc x hx)⟩

theorem gridInFace_homCubeW {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p k : ℕ}
    {c : Cub p 𝔇.N} (h : Star C n vtx c) (hg : GridInFace 𝔇 k c) :
    GridInFace 𝔇 k (homCubeW C.L (Gh n vtx) C.Ψ c) := fun j hj => by
  obtain ⟨i, ε, hε, hc⟩ := hg (Fin.tail j) fun m => hj m.succ
  refine ⟨i, ε, hε, fun x hx => ?_⟩
  have htail : Fin.tail (cell k j x) = cell k (Fin.tail j) (Fin.tail x) := rfl
  exact ((homCubeW_props hn h).2 _ (cell_mem_cube hj hx)).2 i ε hε (by
    rw [htail]; exact hc _ (tail_mem_cube hx))

/-- **Simplicial approximation through a chart.** -/
theorem approx_chart (C : Chart 𝔇 S V kp) [Nonempty V] {s : ℂ} (hSF : S ⊆ 𝔇.F s) {q : ℕ} {Z₁ : Chain q 𝔇.N}
    (hZ : SuppIn Z₁ S) (hZr : RelCycle q Z₁ (𝔇.D ∩ 𝔇.F s)) {k : ℕ} (hg : BdryGrid 𝔇 k q Z₁) :
    ∃ Z₃ : Chain q 𝔇.N, (∀ c ∈ Z₃.support, SA kp c) ∧ RelCycC q Z₃ (𝔇.F s) (𝔇.D ∩ 𝔇.F s) ∧
      BdryGrid 𝔇 k q Z₃ ∧ HomCFK 𝔇 k (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z₁ Z₃ := by
  obtain ⟨n, vtx, hn, hst⟩ := exists_star (C := C) hZ
  have hsa : ∀ c' ∈ (opC (fun c => C.Ψ ∘ Gh n vtx c) Z₁).support, SA kp c' := fun c' hc' => by
    obtain ⟨c, -, rfl⟩ := mem_support_opC hc'
    exact C.sa.comp (sa_Gh n vtx c).of_empty
  have hsupp3 : SuppInC (opC (fun c => C.Ψ ∘ Gh n vtx c) Z₁) (𝔇.F s) := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc'
    exact ⟨(psiGh_props hn (hst c hc)).1, fun x hx => hSF ((psiGh_props hn (hst c hc)).2 x hx).1⟩
  have he : SuppInC (homChainW C.L (Gh n vtx) C.Ψ Z₁) (𝔇.F s) := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := mem_support_homChainW hc'
    exact ⟨(homCubeW_props hn (hst c hc)).1,
      fun v hv => hSF ((homCubeW_props hn (hst c hc)).2 v hv).1⟩
  cases q with
  | zero =>
    have hpush : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push (C.Ψ ∘ C.L) Z₁) Z₁ :=
      (homCF_push_of_eqOn_smooth (T := 𝔇.D ∩ 𝔇.F s ∩ S) hZ trivial (fun y hy => hy.2)
        (fun y hy => C.inv y hy)).mono hSF (fun y hy => hy.1)
    refine ⟨_, hsa, hsupp3, trivial, ?_⟩
    refine (hpush.symm.toK k).trans ⟨homChainW C.L (Gh n vtx) C.Ψ Z₁, 0, he, suppInC_zero _,
      fun c hc => by simp at hc, ?_⟩
    rw [bdry_homChainW0, add_zero]
  | succ p =>
    have hZrS : RelCycle (p + 1) Z₁ (𝔇.D ∩ 𝔇.F s ∩ S) := fun c' hc' => by
      refine ⟨(hZr c' hc').1, fun x hx => ⟨(hZr c' hc').2 x hx, ?_⟩⟩
      obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
      exact (hst c hc).2.1 _ (insertNth_mem_cube i (ev_mem b) hx)
    have hpush : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push (C.Ψ ∘ C.L) Z₁) Z₁ :=
      (homCF_push_of_eqOn_smooth hZ hZrS (fun y hy => hy.2)
        (fun y hy => C.inv y hy)).mono hSF (fun y hy => hy.1)
    have hstB : ∀ c' ∈ (bdry Z₁).support, Star C n vtx c' := fun c' hc' => by
      obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
      exact (hst c hc).face hn i b
    have hbd : bdry (opC (fun c => C.Ψ ∘ Gh n vtx c) Z₁) =
        opC (fun c => C.Ψ ∘ Gh n vtx c) (bdry Z₁) :=
      bdry_opC (fun c => C.Ψ ∘ Gh n vtx c) (fun c i b => by
        funext x; exact congrArg C.Ψ (congrFun (face_Gh n hn vtx c i b) x)) Z₁
    -- a point of `D` stays in `D`
    have hD : ∀ {y y' : Fin 𝔇.N → ℂ}, y ∈ 𝔇.D ∩ 𝔇.F s → y' ∈ S →
        (∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y i = ε → 𝔇.z y' i = ε) →
        y' ∈ 𝔇.D ∩ 𝔇.F s := fun {y y'} hy hy' hf => by
      have hF := hSF hy'
      obtain ⟨-, i, hi⟩ := hy.1
      refine ⟨⟨hF.1, i, ?_⟩, hF⟩
      rcases hi with hi | hi
      · exact Or.inl (hf i 0 (Or.inl rfl) hi)
      · exact Or.inr (hf i 1 (Or.inr rfl) hi)
    refine ⟨_, hsa, ⟨hsupp3, ?_⟩, ?_, ?_⟩
    · rw [hbd]
      intro c'' hc''
      obtain ⟨c', hc', rfl⟩ := mem_support_opC hc''
      obtain ⟨hcont, hpt⟩ := psiGh_props hn (hstB c' hc')
      exact ⟨hcont, fun x hx => hD ((hZr c' hc').2 x hx) (hpt x hx).1 (hpt x hx).2⟩
    · intro c'' hc''
      rw [hbd] at hc''
      obtain ⟨c', hc', rfl⟩ := mem_support_opC hc''
      exact gridInFace_psiGh hn (hstB c' hc') (hg c' hc')
    · refine (hpush.symm.toK k).trans ⟨homChainW C.L (Gh n vtx) C.Ψ Z₁,
        homChainW C.L (Gh n vtx) C.Ψ (bdry Z₁), he, fun c'' hc'' => ?_, fun c'' hc'' => ?_, ?_⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        obtain ⟨hcont, hpt⟩ := homCubeW_props hn (hstB c' hc')
        exact ⟨hcont, fun v hv =>
          hD ((hZr c' hc').2 _ (tail_mem_cube hv)) (hpt v hv).1 (hpt v hv).2⟩
      · obtain ⟨c', hc', rfl⟩ := mem_support_homChainW hc''
        exact Or.inl (gridInFace_homCubeW hn (hstB c' hc') (hg c' hc'))
      · rw [bdry_homChainW C.L (Gh n vtx) (fun c i b => face_Gh n hn vtx c i b) C.Ψ]
        abel

end SemialgMoments.ArithVar.VarN.RayTop
