module

public import SemialgMoments.Families.SingClass

/-!
# Period functionals descend to singular homology

A **period functional** on smooth `q`-chains in `S` (`PerFun`) is additive, vanishes on smooth
boundaries in `S`, on smooth chains in `D ∩ S` and on smooth degenerate chains, is invariant under
subdivision, and only sees the values of a smooth cube on `[0,1]^q`. (Stokes' theorem, and the
vanishing of the form on the faces, as in Appendix A.1 of the manuscript.)

* `P_homStep`: the smooth homotopy step leaves a period functional unchanged.
* `cubeEq_*`: the operators used are blind to values off the cube.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {N q : ℕ}

/-! ## Blindness to values off the cube -/

/-- The clamped cube, a canonical representative of the values on `[0,1]^q`. -/
def nu (c : Cub q N) : Cub q N := c ∘ clampR

theorem nu_eq_of_eqOn {c c' : Cub q N} (h : EqOn c c' (cube q)) : nu c = nu c' :=
  funext fun x => h (clampR_mem_cube x)

theorem eqOn_nu (c : Cub q N) : EqOn (nu c) c (cube q) := fun x hx => by
  simp only [nu, Function.comp_apply, clampR_of_mem hx]

/-- An operator on cubes which only sees the values on the cube. -/
def CubeRespect (f : Cub q N → Cub q N) : Prop := ∀ c c' : Cub q N, EqOn c c' (cube q) → f c = f c'

theorem nu_comp_aff (c : Cub q N) (ε : Fin q → Bool) : nu (nu c ∘ aff ε) = nu (c ∘ aff ε) :=
  nu_eq_of_eqOn fun x hx => by
    simp only [nu, Function.comp_apply, clampR_of_mem (aff_mem_cube ε hx)]

theorem mapDomain_nu_Sd (Z : Chain q N) :
    Finsupp.mapDomain nu (Sd Z) = Finsupp.mapDomain nu (Sd (Finsupp.mapDomain nu Z)) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Finsupp.mapDomain_add, ha, hb, Finsupp.mapDomain_add, map_add,
      Finsupp.mapDomain_add]
  | single c n =>
    rw [Finsupp.mapDomain_single, Sd_single, Sd_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_smul, sdCube, sdCube, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, nu_comp_aff]

theorem mapDomain_nu_Sd_iter (k : ℕ) {Z₁ Z₂ : Chain q N}
    (h : Finsupp.mapDomain nu Z₁ = Finsupp.mapDomain nu Z₂) :
    Finsupp.mapDomain nu (Sd^[k] Z₁) = Finsupp.mapDomain nu (Sd^[k] Z₂) := by
  induction k generalizing Z₁ Z₂ with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (by rw [mapDomain_nu_Sd, h, ← mapDomain_nu_Sd])

theorem mapDomain_respect {f : Cub q N → Cub q N} (hf : CubeRespect f) {Z₁ Z₂ : Chain q N}
    (h : Finsupp.mapDomain nu Z₁ = Finsupp.mapDomain nu Z₂) :
    Finsupp.mapDomain f Z₁ = Finsupp.mapDomain f Z₂ := by
  have hf' : f = f ∘ nu := funext fun c => hf _ _ (eqOn_nu c).symm
  rw [hf', Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, h]

theorem mapDomain_nu_clS (Z : Chain q N) :
    Finsupp.mapDomain nu (clS Z) = Finsupp.mapDomain nu Z := by
  show Finsupp.mapDomain nu (Finsupp.mapDomain nu Z) = _
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext c
  exact nu_eq_of_eqOn (eqOn_nu c)

theorem cubeRespect_bern (n : ℕ) (hn : 0 < n) (g : Cub q N → Cub q N) (hg : CubeRespect g) :
    CubeRespect fun c => bern n (g c) := fun c c' h => by
  simp only [hg c c' h]

theorem cubeRespect_post (f : (Fin N → ℂ) → (Fin N → ℂ)) {g : Cub q N → Cub q N}
    (hg : ∀ c c' : Cub q N, EqOn c c' (cube q) → EqOn (g c) (g c') (cube q)) :
    ∀ c c' : Cub q N, EqOn c c' (cube q) → EqOn (f ∘ g c) (f ∘ g c') (cube q) :=
  fun c c' h x hx => by simp only [Function.comp_apply, hg c c' h hx]

theorem bern_eq_of_eqOn (n : ℕ) (hn : 0 < n) {c c' : Cub q N} (h : EqOn c c' (cube q)) :
    bern n c = bern n c' := by
  funext x
  simp only [bern]
  exact Finset.sum_congr rfl fun k _ => by rw [h (gp_mem_cube n hn k)]

/-! ## Period functionals -/

variable {𝔇 : CubeDatum}

variable (𝔇) in
/-- **A period functional** on smooth `q`-chains in `S`. -/
structure PerFun (S : Set (Fin 𝔇.N → ℂ)) (q : ℕ) (M : Type*) [AddCommGroup M] where
  P : Chain q 𝔇.N →+ M
  bdry0 : ∀ e : Chain (q + 1) 𝔇.N, SuppIn e S → P (bdry e) = 0
  face0 : ∀ d : Chain q 𝔇.N, SuppIn d (𝔇.D ∩ S) → P d = 0
  degen0 : ∀ δ : Chain q 𝔇.N, SuppIn δ S → (∀ c ∈ δ.support, Degen c) → P δ = 0
  sd : ∀ Z : Chain q 𝔇.N, SuppIn Z S → P (Sd Z) = P Z
  congr : ∀ c c' : Cub q 𝔇.N, ContDiff ℝ (⊤ : ℕ∞) c → ContDiff ℝ (⊤ : ℕ∞) c' →
    (∀ x ∈ cube q, c x ∈ S) → EqOn c c' (cube q) →
    P (Finsupp.single c 1) = P (Finsupp.single c' 1)

variable {S V : Set (Fin 𝔇.N → ℂ)} {M : Type*} [AddCommGroup M]

theorem PerFun.sd_iter (P : PerFun 𝔇 S q M) (k : ℕ) {Z : Chain q 𝔇.N} (hZ : SuppIn Z S) :
    P.P (Sd^[k] Z) = P.P Z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', P.sd _ (suppIn_Sd_iter k hZ), ih]

theorem P_sum_single (P : Chain q 𝔇.N →+ M) (Z : Chain q 𝔇.N) :
    P Z = ∑ c ∈ Z.support, Z c • P (Finsupp.single c 1) := by
  rw [sum_single_supportS Z P]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← map_zsmul, Finsupp.smul_single_one]

/-- Push-forward by a map which fixes the values does not change the period. -/
theorem PerFun.push_eq (P : PerFun 𝔇 S q M) {Z : Chain q 𝔇.N} (hZ : SuppIn Z S)
    {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hfs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf : ∀ c ∈ Z.support, ∀ x ∈ cube q, f (c x) = c x) : P.P (TrivChains.push f Z) = P.P Z := by
  classical
  rw [show TrivChains.push f Z = ∑ c ∈ Z.support, Finsupp.single (f ∘ c) (Z c) by
    conv_lhs => rw [← Finsupp.sum_single Z]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => push_single f c (Z c), map_sum, P_sum_single P.P Z]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finsupp.smul_single_one, map_zsmul]
  congr 1
  exact (P.congr c (f ∘ c) (hZ c hc).1 (hfs.comp (hZ c hc).1) (hZ c hc).2
    fun x hx => (hf c hc x hx).symm).symm

theorem contDiff_homCube {G : Cub q 𝔇.N → Cub q 𝔇.N} {π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hπ : ContDiff ℝ (⊤ : ℕ∞) π) {c : Cub q 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hGc : ContDiff ℝ (⊤ : ℕ∞) (G c)) : ContDiff ℝ (⊤ : ℕ∞) (homCube G π c) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 1) → ℝ => v 0 := contDiff_apply ℝ ℝ 0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 1) → ℝ => Fin.tail v :=
    contDiff_pi.2 fun m => contDiff_apply ℝ ℝ m.succ
  exact hπ.comp (((contDiff_const.sub h1).smul (hc.comp h2)).add (h1.smul (hGc.comp h2)))

/-- **The smooth homotopy step** leaves the period unchanged. -/
theorem P_homStep {p : ℕ} (P : PerFun 𝔇 S (p + 1) M) (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y)
    (G : ∀ {p : ℕ}, Cub p 𝔇.N → Cub p 𝔇.N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) 𝔇.N) (i : Fin (p + 1)) (b : Bool),
      face i (TrivChains.ev b) (G c) = G (face i (TrivChains.ev b) c))
    (hGs : ∀ {r : ℕ} (c : Cub r 𝔇.N), ContDiff ℝ (⊤ : ℕ∞) c → ContDiff ℝ (⊤ : ℕ∞) (G c))
    {W : Chain (p + 1) 𝔇.N} {d δ : Chain p 𝔇.N}
    (hW : SuppIn W S) (hbd : bdry W = d + δ) (hd : SuppIn d (𝔇.D ∩ S)) (hδ : SuppIn δ S)
    (hsegW : ∀ c ∈ W.support, ∀ x ∈ cube (p + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V)
    (hsegd : ∀ c ∈ d.support, ∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V ∧
        ∃ j ε, (ε = 0 ∨ ε = 1) ∧ 𝔇.z ((1 - t) • c x + t • G c x) j = ε)
    (hsegδ : ∀ c ∈ δ.support, (∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V) ∧ DegenSame c (G c)) :
    P.P W = P.P (TrivChains.push R.π (opC G W)) ∧
    SuppIn (TrivChains.push R.π (opC G W)) S ∧
    bdry (TrivChains.push R.π (opC G W)) =
      TrivChains.push R.π (opC G d) + TrivChains.push R.π (opC G δ) ∧
    SuppIn (TrivChains.push R.π (opC G d)) (𝔇.D ∩ S) ∧
    SuppIn (TrivChains.push R.π (opC G δ)) S ∧
    ∀ c ∈ (TrivChains.push R.π (opC G δ)).support, Degen c := by
  classical
  have hmemS : ∀ y ∈ V, R.π y ∈ S := R.mem
  have hface : ∀ y ∈ V, (∃ j ε, (ε = 0 ∨ ε = 1) ∧ 𝔇.z y j = ε) → R.π y ∈ 𝔇.D ∩ S := by
    rintro y hy ⟨j, ε, hε, hz⟩
    exact ⟨mem_D_of_face (hSY (hmemS y hy)) hε (R.face y hy j ε hε hz), hmemS y hy⟩
  have h1 : ∀ {r : ℕ} (c : Cub r 𝔇.N) (x : Fin r → ℝ), (1 - (1 : ℝ)) • c x + (1 : ℝ) • G c x = G c x :=
    fun c x => by simp
  have h0 : ∀ {r : ℕ} (c : Cub r 𝔇.N) (x : Fin r → ℝ), (1 - (0 : ℝ)) • c x + (0 : ℝ) • G c x = c x :=
    fun c x => by simp
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : P.P (TrivChains.push R.π W) = P.P W := P.push_eq hW R.smooth fun c hc x hx => by
      have hV := hsegW c hc x hx 0 hI0
      rw [h0] at hV
      exact R.id _ hV ((hW c hc).2 x hx)
    have hrel := bdry_homChain G hG R.π W
    have heq : TrivChains.push R.π W = TrivChains.push R.π (opC G W) +
        (bdry (homChain G R.π W) + homChain G R.π d + homChain G R.π δ) := by
      rw [hrel, hbd, map_add]; abel
    have e1 : P.P (bdry (homChain G R.π W)) = 0 := P.bdry0 _ fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      exact ⟨contDiff_homCube R.smooth (hW c hc).1 (hGs c (hW c hc).1), fun v hv =>
        hmemS _ (hsegW c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv))⟩
    have e2 : P.P (homChain G R.π d) = 0 := P.face0 _ fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨contDiff_homCube R.smooth (hd c hc).1 (hGs c (hd c hc).1), fun v hv => ?_⟩
      have := hsegd c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)
      exact hface _ this.1 this.2
    have e3 : P.P (homChain G R.π δ) = 0 := P.degen0 _ (fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      exact ⟨contDiff_homCube R.smooth (hδ c hc).1 (hGs c (hδ c hc).1), fun v hv =>
        hmemS _ ((hsegδ c hc).1 _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv))⟩)
      (fun c' hc' => by
        obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
        exact degen_homCube R.π (hsegδ c hc).2)
    rw [← hP, heq, map_add, map_add, map_add, e1, e2, e3]
    simp
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (hGs c (hW c hc).1), fun x hx => hmemS _ ?_⟩
    simpa [h1] using hsegW c hc x hx 1 hI1
  · rw [← push_bdry, bdry_opC G hG, hbd, map_add, map_add]
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (hGs c (hd c hc).1), fun x hx => ?_⟩
    have := hsegd c hc x hx 1 hI1
    rw [h1] at this
    exact hface _ this.1 this.2
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (hGs c (hδ c hc).1), fun x hx => hmemS _ ?_⟩
    have := (hsegδ c hc).1 x hx 1 hI1
    rwa [h1] at this
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    exact degen_comp R.π (degenSame_left (hsegδ c hc).2)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
