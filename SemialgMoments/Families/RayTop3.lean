module

public import SemialgMoments.Families.RayTop2

/-!
# Transport on rays, III: the chain comparison hypothesis and the local step

* `ChainCompHypK kp 𝔇`: the comparison of continuous and smooth relative homology of the fibres
  (Appendix "Integration over transported chains" of the variation paper, with the triangulation
  theorem): off a finite set of values `s`,
  - (pairing) the integral of the residue density over a continuous semialgebraic relative cycle
    equals the fibre period of any smooth relative cycle continuously homologous to it;
  - (smoothing) every continuous semialgebraic relative cycle is continuously homologous to a
    smooth one;
  - (triangulation) for `s = 1/r`, `r` rational, every smooth relative cycle is continuously
    homologous to one with cubes semialgebraic without parameters.
* `famOfChain`: the smooth family `u ↦ φ_u ∘ W'` of relative cycles, for an isotopy `φ`.
* `homC_shift`: the homotopy `τ ↦ φ_{s(r) - s(t_τ) + s₁} ∘ G_{t_τ}` gives
  `G_r ∘ Z ∼ φ_{s(r)} ∘ G_{r₀} ∘ Z` in `F_{s(r)}`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp Collapse

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- The integral of the residue density over the open cube, summed over a chain. -/
def perVc (Z : Chain 𝔇.q 𝔇.N) : ℂ := Z.sum fun c n => (n : ℂ) * ∫ x in Vc, resDens 𝔇 c x

/-- A cube lies in one face `{z_j = ε}`, `ε ∈ {0, 1}`. -/
def InFace {q : ℕ} (c : Cub q 𝔇.N) : Prop :=
  ∃ j : Fin (𝔇.q + 1), ∃ ε : ℂ, (ε = 0 ∨ ε = 1) ∧ ∀ x ∈ cube q, 𝔇.z (c x) j = ε

/-- Every boundary cube lies in one face. -/
def BdryInFaces : (q : ℕ) → Chain q 𝔇.N → Prop
  | 0, _ => True
  | _ + 1, Z => ∀ c' ∈ (bdry Z).support, InFace 𝔇 c'

/-- **Comparison of continuous and smooth relative homology of the fibres.** Smoothing is asked
only for face-adapted relative cycles (each boundary cube in one face), and triangulation returns
face-adapted ones. -/
def ChainCompHypK (kp : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧
    (∀ s ∉ E, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' → perVc 𝔇 Z = fibPerC 𝔇 Z') ∧
    (∀ s ∉ E, ∀ Z : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → BdryInFaces 𝔇 𝔇.q Z → ∃ Z' : Chain 𝔇.q 𝔇.N, SuppIn Z' (𝔇.F s) ∧
        RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) ∧ HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z') ∧
    (∀ r : ℚ, 0 < r → (((r : ℝ) : ℂ))⁻¹ ∉ E → ∀ Z' : Chain 𝔇.q 𝔇.N,
      SuppIn Z' (𝔇.F (((r : ℝ) : ℂ))⁻¹) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) →
      ∃ Z : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F (((r : ℝ) : ℂ))⁻¹)
          (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) ∧ (∀ c ∈ Z.support, SA kp c) ∧
        BdryInFaces 𝔇 𝔇.q Z ∧ HomC (𝔇.F (((r : ℝ) : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) Z Z')

/-- `ChainCompHypK` without parameters. -/
def ChainCompHyp : Prop := ChainCompHypK ∅ 𝔇

variable {𝔇} in
/-- Maps preserving each face preserve face-adaptedness. -/
theorem bdryInFaces_push {q : ℕ} {Z : Chain q 𝔇.N} {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    {A : Set (Fin 𝔇.N → ℂ)} (hZA : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ A)
    (hf : ∀ y ∈ A, ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (f y) j = ε)
    (h : BdryInFaces 𝔇 q Z) : BdryInFaces 𝔇 q (TrivChains.push f Z) := by
  cases q with
  | zero => trivial
  | succ p =>
    intro c' hc'
    rw [← push_bdry] at hc'
    obtain ⟨c'', hc'', rfl⟩ := mem_support_push hc'
    obtain ⟨j, ε, hε, hj⟩ := h c'' hc''
    refine ⟨j, ε, hε, fun x hx => hf _ ?_ j ε hε (hj x hx)⟩
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc''
    exact hZA c hc _ (insertNth_mem_cube i (ev_mem b) hx)

/-- Off the stratified critical values the étale gradient does not vanish. -/
theorem gradSq_ne_zero_of {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    (hU : MvPolynomial.eval y 𝔇.U ∉ K₀ 𝔇) : gradSq 𝔇 y ≠ 0 := by
  have hΦ := phi_ne_zero_off 𝔇 hy hU
  rw [← grad_ne_zero_iff]
  intro h0
  apply hΦ
  simp [ExplLift.Φ, h0]

theorem push_comp {q N : ℕ} (f g : (Fin N → ℂ) → (Fin N → ℂ)) (Z : Chain q N) :
    TrivChains.push f (TrivChains.push g Z) = TrivChains.push (f ∘ g) Z := by
  simp only [TrivChains.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]; rfl

/-- A chain as a sum over an enumeration of its support. -/
theorem chain_enum {q N : ℕ} (W : Chain q N) :
    W = ∑ j : Fin W.support.card, W (W.support.equivFin.symm j) •
      Finsupp.single (W.support.equivFin.symm j : Cub q N) (1 : ℤ) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single W]
  rw [Finsupp.sum]
  rw [← Finset.sum_coe_sort W.support]
  refine (Fintype.sum_equiv W.support.equivFin _ _ fun c => ?_)
  simp [Finsupp.smul_single_one]

theorem push_enum {q N : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) (W : Chain q N) :
    TrivChains.push f W = ∑ j : Fin W.support.card, W (W.support.equivFin.symm j) •
      Finsupp.single (f ∘ (W.support.equivFin.symm j : Cub q N)) (1 : ℤ) := by
  conv_lhs => rw [chain_enum W]
  rw [FibLoc.push_chain]

variable {𝔇}

/-- **The smooth family `u ↦ φ_u ∘ W'`** of relative cycles of `(F_u, F_u ∩ D)`. -/
def famOfChain {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K) (hρ : 0 < ρ)
    (W' : Chain 𝔇.q 𝔇.N) (hW : SuppIn W' (𝔇.F s₁)) (hWr : RelCycle 𝔇.q W' (𝔇.D ∩ 𝔇.F s₁))
    (hWK : ∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K) : 𝔇.FibFam s₁ where
  m := W'.support.card
  coef j := W' (W'.support.equivFin.symm j)
  Ψ j u := I.φ u ∘ (W'.support.equivFin.symm j : Cub 𝔇.q 𝔇.N)
  smooth j := I.smooth.comp (contDiff_fst.prodMk
    ((hW _ (W'.support.equivFin.symm j).2).1.comp contDiff_snd))
  mem := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with u hu j x hx
    have hc := (W'.support.equivFin.symm j).2
    have hy := (hW _ hc).2 x hx
    have hK := hWK _ hc x hx
    refine ⟨I.memY u hu _ hK, ?_⟩
    have := (I.fib u hu _ hK s₁ (mem_ball_self hρ)).2 hy.2
    simp only [Function.comp_apply, Set.mem_ofPred_eq]
    rw [this]; ring
  cycle := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with u hu
    have := FibLoc.relCycle_push hWK hWr (contDiff_slice I.smooth u) (T := 𝔇.D ∩ 𝔇.F u)
      fun y hy => by
        refine ⟨I.memD u hu y hy.2 hy.1.1, I.memY u hu y hy.2, ?_⟩
        have := (I.fib u hu y hy.2 s₁ (mem_ball_self hρ)).2 hy.1.2.2
        simp only [Set.mem_ofPred_eq]; rw [this]; ring
    rwa [push_enum] at this

theorem famOfChain_cyc {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K)
    (hρ : 0 < ρ) (W' : Chain 𝔇.q 𝔇.N) (hW : SuppIn W' (𝔇.F s₁))
    (hWr : RelCycle 𝔇.q W' (𝔇.D ∩ 𝔇.F s₁)) (hWK : ∀ c ∈ W'.support, ∀ x ∈ cube 𝔇.q, c x ∈ K)
    (u : ℂ) : (famOfChain I hρ W' hW hWr hWK).cyc u = TrivChains.push (I.φ u) W' := by
  rw [push_enum]; rfl

/-- The isotopy maps `F_{s₁} ∩ K` into `F_u`. -/
theorem iso_mapsF {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K) (hρ : 0 < ρ)
    {u : ℂ} (hu : u ∈ ball s₁ ρ) {v : ℂ} (hv : v ∈ ball s₁ ρ) {y : Fin 𝔇.N → ℂ} (hyK : y ∈ K)
    (hy : y ∈ 𝔇.F v) : I.φ u y ∈ 𝔇.F (v + (u - s₁)) := by
  refine ⟨I.memY u hu y hyK, ?_⟩
  exact (I.fib u hu y hyK v hv).2 hy.2

/-- **Push step**: a continuous homology in `F_{s₁} ∩ K` is carried by `φ_u` into `F_u`. -/
theorem homC_iso_push {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K)
    (hρ : 0 < ρ) {u : ℂ} (hu : u ∈ ball s₁ ρ) {W W' : Chain 𝔇.q 𝔇.N}
    (h : HomC (𝔇.F s₁ ∩ K) (𝔇.D ∩ 𝔇.F s₁ ∩ K) W W') :
    HomC (𝔇.F u) (𝔇.D ∩ 𝔇.F u) (TrivChains.push (I.φ u) W) (TrivChains.push (I.φ u) W') := by
  have hF : ∀ y ∈ 𝔇.F s₁ ∩ K, I.φ u y ∈ 𝔇.F u := fun y hy => by
    have := iso_mapsF I hρ hu (mem_ball_self hρ) hy.2 hy.1
    rwa [add_sub_cancel] at this
  refine h.push (contDiff_slice I.smooth u).continuous.continuousOn
    (fun y hy => ⟨hy.1.2, hy.2⟩) hF fun y hy => ⟨I.memD u hu y hy.2 hy.1.1, hF y ⟨hy.1.2, hy.2⟩⟩

end SemialgMoments.ArithVar.VarN.RayTop
