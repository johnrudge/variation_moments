module

public import SemialgMoments.New.ArithVarNFibLocDense
public import SemialgMoments.New.ArithVarNLerayHyp
public import SemialgMoments.New.ArithVarNTransportRay

/-!
# `FibLocSysHyp` from local triviality

`fibLocSysHyp_of_locTriv : LocTrivHyp 𝔇 → FibLocSysHyp 𝔇`, for every cube datum (every `q`).

Let `s₀ ∉ E` and `r` be as in `LocTrivHyp`, and let `f` be a fibre-period germ at `s ∈ B(s₀, r/2)`,
given by a fibre family `Φ` (cubes `Ψ_j(u, ·) : [0,1]^q → F_u`).  With an isotopy `φ` over a
compact set `K` containing `Ψ_j(u, x)` for `u` near `s`, the **transported family**
`Φ'(w) = φ_{w - s + s₀} ∘ Ψ_j(s, ·)` is a fibre family at every point of `B(s, r)` (its cycle
condition is the push-forward of the one of `Φ` at `s`), and `f' = 2πi · fibPer Φ'` continues `f`:

* (`trPer_eq_per`) near every `s₁ ∈ B(s, r)`, `fibPer Φ'(s') = -(2πi)⁻¹ ∫_T ω_{s'}` for the fixed
  tube `T` of `Φ'` around `s₁`: the tube of `Φ'` of small radius around `s'` is homotopic to `T`
  in `Y ∖ F_{s'}` (`per_mkG`, from `FibLoc.per_homotopy`), its period is `-2πi` times the circle
  average of `fibPer Φ'` (`LerayTube.per_tube`), and the circle average tends to `fibPer Φ'(s')`.
  Hence `fibPer Φ'` is holomorphic (`TrivPer.analyticAt_per`).
* (`fibPer_eventuallyEq_trPer`) near `s`, `fibPer Φ = fibPer Φ'`: the tubes of `Φ` and `Φ'` of
  small radius around `u` are homotopic in `Y ∖ F_u` through
  `φ_{s₀ + t(w - s)} ∘ Ψ_j(w + t(s - w), ·)` (`w` on the circle).  Here the slices are relative
  cycles only parameter by parameter (`FibFam.cycle` is a condition for each `u`), which is what
  the density lemma of `ArithVarNFibLocDense` handles.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FibLoc

open CubeDatum TrivChains TrivHyp LerayTube

/-! ## Two-parameter families of cubes -/

/-- The `(q+2)`-cube `(t, θ, x) ↦ φ_{A(t,θ)}(Ψ(W(t,θ), x))`. -/
def mkG {q N : ℕ} (φ : ℂ → (Fin N → ℂ) → (Fin N → ℂ)) (Ψ : ℂ → Cub q N) (A W : ℝ → ℝ → ℂ) :
    Cub (q + 2) N :=
  fun v => φ (A (v 0) (Fin.tail v 0)) (Ψ (W (v 0) (Fin.tail v 0)) (Fin.tail (Fin.tail v)))

theorem face_zero_mkG {q N : ℕ} (φ : ℂ → (Fin N → ℂ) → (Fin N → ℂ)) (Ψ : ℂ → Cub q N)
    (A W : ℝ → ℝ → ℂ) (e : ℝ) :
    face 0 e (mkG φ Ψ A W) = fun v => φ (A e (v 0)) (Ψ (W e (v 0)) (Fin.tail v)) := by
  funext v
  simp [face, mkG, Fin.insertNth_zero']

theorem face_one_mkG {q N : ℕ} (φ : ℂ → (Fin N → ℂ) → (Fin N → ℂ)) (Ψ : ℂ → Cub q N)
    (A W : ℝ → ℝ → ℂ) (e : ℝ) :
    face 1 e (mkG φ Ψ A W) = fun v => φ (A (v 0) e) (Ψ (W (v 0) e) (Fin.tail v)) := by
  funext v
  simp only [face, mkG]
  have h1 : (1 : Fin (q + 2)) = Fin.succ 0 := rfl
  rw [h1, ← Fin.cons_self_tail v, Fin.insertNth_succ_cons, Fin.insertNth_zero']
  simp

theorem slice2_mkG {q N : ℕ} (φ : ℂ → (Fin N → ℂ) → (Fin N → ℂ)) (Ψ : ℂ → Cub q N)
    (A W : ℝ → ℝ → ℂ) (t θ : ℝ) : slice2 (mkG φ Ψ A W) t θ = φ (A t θ) ∘ Ψ (W t θ) := by
  funext x
  simp [slice2, mkG]

theorem contDiff_mkG {q N : ℕ} {φ : ℂ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin N → ℂ) => φ p.1 p.2) {Ψ : ℂ → Cub q N}
    (hΨ : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin q → ℝ) => Ψ w.1 w.2) {A W : ℝ → ℝ → ℂ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => A p.1 p.2)
    (hW : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => W p.1 p.2) : ContDiff ℝ (⊤ : ℕ∞) (mkG φ Ψ A W) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 2) → ℝ => (v 0, Fin.tail v 0) :=
    (contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ (Fin.succ 0))
  have ht : ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (q + 2) → ℝ => Fin.tail (Fin.tail v) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _
  exact hφ.comp ((hA.comp hp).prodMk (hΨ.comp ((hW.comp hp).prodMk ht)))

theorem chain_eq {q N m : ℕ} (n : Fin m → ℤ) {c c' : Fin m → Cub q N} (h : ∀ j, c j = c' j) :
    (∑ j, n j • Finsupp.single (c j) (1 : ℤ)) = ∑ j, n j • Finsupp.single (c' j) 1 :=
  Finset.sum_congr rfl fun j _ => by rw [h j]

theorem push_chain {q N m : ℕ} (f : (Fin N → ℂ) → (Fin N → ℂ)) (n : Fin m → ℤ)
    (c : Fin m → Cub q N) :
    push f (∑ j, n j • Finsupp.single (c j) (1 : ℤ)) = ∑ j, n j • Finsupp.single (f ∘ c j) 1 := by
  simp [map_sum, push_single]

/-- Push-forward of relative cycles. -/
theorem relCycle_push {q N : ℕ} {Z : Chain q N} {S T K : Set (Fin N → ℂ)}
    (hZK : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) (hZ : RelCycle q Z S)
    {f : (Fin N → ℂ) → (Fin N → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfT : ∀ y ∈ S ∩ K, f y ∈ T) :
    RelCycle q (push f Z) T := by
  cases q with
  | zero => trivial
  | succ q =>
    change SuppIn (bdry (push f Z)) T
    rw [← push_bdry]
    refine TrivHyp.suppIn_push (S := S ∩ K) (fun c hc => ⟨(hZ c hc).1, fun x hx =>
      ⟨(hZ c hc).2 x hx, ?_⟩⟩) hf hfT
    obtain ⟨c₀, hc₀, i, b, rfl⟩ := mem_support_bdry hc
    exact hZK c₀ hc₀ _ (insertNth_mem_cube i (ev_mem b) hx)

section mk

variable (𝔇 : CubeDatum)

/-- **Homotopy invariance for two-parameter families** `φ_{A(t,θ)} ∘ Ψ_j(W(t,θ), ·)`. -/
theorem per_mkG {m : ℕ} (n : Fin m → ℤ) {φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2)
    {Ψ : Fin m → ℂ → Cub 𝔇.q 𝔇.N}
    (hΨ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 𝔇.q → ℝ) => Ψ j w.1 w.2)
    {A W : ℝ → ℝ → ℂ} (hA : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => A p.1 p.2)
    (hW : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => W p.1 p.2) (s : ℂ)
    (hY : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube 𝔇.q,
      φ (A t θ) (Ψ j (W t θ) x) ∈ 𝔇.Y ∧
        MvPolynomial.eval (φ (A t θ) (Ψ j (W t θ) x)) 𝔇.U ≠ s)
    (hper : ∀ t, A t 0 = A t 1 ∧ W t 0 = W t 1)
    (hcyc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      RelCycle 𝔇.q (∑ j, n j • Finsupp.single (φ (A t θ) ∘ Ψ j (W t θ)) 1) 𝔇.D) :
    𝔇.per (∑ j, n j • Finsupp.single
        (fun v : Fin (𝔇.q + 1) → ℝ => φ (A 0 (v 0)) (Ψ j (W 0 (v 0)) (Fin.tail v))) 1) s =
      𝔇.per (∑ j, n j • Finsupp.single
        (fun v : Fin (𝔇.q + 1) → ℝ => φ (A 1 (v 0)) (Ψ j (W 1 (v 0)) (Fin.tail v))) 1) s := by
  have h := per_homotopy 𝔇 n (fun j => mkG φ (Ψ j) A W)
    (fun j => contDiff_mkG hφ (hΨ j) hA hW) s
    (fun j v hv => hY j _ ⟨hv.1 0, hv.2 0⟩ _ ⟨hv.1 _, hv.2 _⟩ _ ⟨fun i => hv.1 _, fun i => hv.2 _⟩)
    (fun j => by rw [face_one_mkG, face_one_mkG]; funext v; rw [(hper _).1, (hper _).2])
    (fun t ht θ hθ => by simp only [slice2_mkG]; exact hcyc t ht θ hθ)
  simpa only [face_zero_mkG] using h

end mk

/-! ## The circle -/

theorem circ_zero_eq_one (c : ℂ) (ρ : ℝ) : circ c ρ 0 = circ c ρ 1 := by
  simp [circ, Complex.exp_two_pi_mul_I]

theorem dist_circ (c : ℂ) (ρ θ : ℝ) : dist (circ c ρ θ) c = |ρ| := by
  rw [dist_eq_norm]; exact LerayHypProof.norm_circ_sub c ρ θ

theorem contDiff_circ' {c : ℝ × ℝ → ℂ} {ρ θ : ℝ × ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    ContDiff ℝ (⊤ : ℕ∞) fun p => circ (c p) (ρ p) (θ p) := by
  unfold circ
  refine hc.add ((Complex.ofRealCLM.contDiff.comp hρ).mul ?_)
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ))

theorem dist_seg (a b : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a + (t : ℂ) * (b - a)) a ≤ dist b a := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1, ← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg ht.2

theorem dist_seg' (a b : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a + (t : ℂ) * (b - a)) b ≤ dist b a := by
  have : a + (t : ℂ) * (b - a) - b = ((1 - t : ℝ) : ℂ) * (a - b) := by push_cast; ring
  rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ht.2]), ← dist_eq_norm, dist_comm]
  exact mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])

/-- Two functions continuous at `0` which agree on `(0, ε₀)` agree at `0`. -/
theorem eq_at_zero {f g : ℝ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (h : ∀ ε ∈ Ioo 0 ε₀, f ε = g ε) : f 0 = g 0 := by
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have he : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using h ε hε
  exact tendsto_nhds_unique (h1.congr' he) h2

theorem dist_seg_eq (a b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dist (a + (t : ℂ) * (b - a)) a = t * dist b a := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, ← dist_eq_norm]

/-! ## The transported family -/

section tr

variable {𝔇 : CubeDatum} {s₀ : ℂ} {r : ℝ} {K : Set (Fin 𝔇.N → ℂ)}

/-- The transported cubes `w ↦ φ_{w - s + s₀} ∘ Ψ_j(s, ·)`. -/
def trΨ (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (j : Fin Φ.m) : ℂ → Cub 𝔇.q 𝔇.N :=
  fun w x => I.φ (w - s + s₀) (Φ.Ψ j s x)

/-- The transported fibre period. -/
def trPer (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (s' : ℂ) : ℂ :=
  ∑ j, (Φ.coef j : ℂ) * ∫ x in cube 𝔇.q, 𝔇.fibDens (trΨ I Φ j) s' x

/-- The transported tube. -/
def trTube (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (s₁ : ℂ) (ε₁ : ℝ) :
    Chain (𝔇.q + 1) 𝔇.N :=
  ∑ j, Φ.coef j • Finsupp.single (tubeCube 𝔇 (trΨ I Φ j) s₁ ε₁) 1

theorem contDiff_trΨ (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (j : Fin Φ.m) :
    ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 𝔇.q → ℝ) => trΨ I Φ j w.1 w.2 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin 𝔇.q → ℝ) => Φ.Ψ j s w.2 :=
    (Φ.smooth j).comp (contDiff_const.prodMk contDiff_snd)
  exact I.smooth.comp (((contDiff_fst.sub contDiff_const).add contDiff_const).prodMk h1)

theorem mem_F_self {s : ℂ} (Φ : 𝔇.FibFam s) (j : Fin Φ.m) {x : Fin 𝔇.q → ℝ}
    (hx : x ∈ cube 𝔇.q) : Φ.Ψ j s x ∈ 𝔇.F s :=
  Φ.mem.self_of_nhds j x hx

/-- Points transported along the isotopy stay in `Y` and move to the translated fibre. -/
theorem iso_mem (I : Iso 𝔇 s₀ r K) {a u : ℂ} (ha : a ∈ ball s₀ r) (hu : u ∈ ball s₀ r)
    {y : Fin 𝔇.N → ℂ} (hyK : y ∈ K) (hyF : y ∈ 𝔇.F u) : I.φ a y ∈ 𝔇.F (u + (a - s₀)) :=
  ⟨I.memY a ha y hyK, (I.fib a ha y hyK u hu).2 hyF.2⟩

theorem shift_mem {s w : ℂ} (hw : w ∈ ball s r) : w - s + s₀ ∈ ball s₀ r := by
  rw [mem_ball, dist_eq_norm, show w - s + s₀ - s₀ = w - s by ring, ← dist_eq_norm]; exact hw

theorem trΨ_mem (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K) {w : ℂ} (hw : w ∈ ball s r) (j : Fin Φ.m)
    {x : Fin 𝔇.q → ℝ} (hx : x ∈ cube 𝔇.q) : trΨ I Φ j w x ∈ 𝔇.F w := by
  have := iso_mem I (shift_mem hw) hs (hK j x hx) (mem_F_self Φ j hx)
  rwa [show s + (w - s + s₀ - s₀) = w by ring] at this

theorem chain_K {s : ℂ} (Φ : 𝔇.FibFam s) {u : ℂ} (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ K) :
    ∀ c ∈ (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) (1 : ℤ)).support, ∀ x ∈ cube 𝔇.q,
      c x ∈ K := by
  intro c hc x hx
  obtain ⟨j, rfl⟩ := support_chain_subset _ _ hc
  exact hK j x hx

/-- The push-forward of the fibre cycle at `u` along `φ_a` is a relative cycle of `(·, D)`. -/
theorem relCycle_tr (I : Iso 𝔇 s₀ r K) {s u a : ℂ} (Φ : 𝔇.FibFam s) (ha : a ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ K)
    (hc : RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u)) :
    RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (I.φ a ∘ Φ.Ψ j u) 1) 𝔇.D := by
  have := relCycle_push (chain_K Φ hK) hc (contDiff_slice I.smooth a) (T := 𝔇.D)
    fun y hy => I.memD a ha y hy.2 hy.1.1
  rwa [push_chain] at this

/-- The transported family is a fibre family at every point of `B(s, r)`. -/
def trFam (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K) (w₀ : ℂ) (hw₀ : w₀ ∈ ball s r) :
    𝔇.FibFam w₀ where
  m := Φ.m
  coef := Φ.coef
  Ψ := trΨ I Φ
  smooth := contDiff_trΨ I Φ
  mem := by
    filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw j x hx
    exact trΨ_mem I Φ hs hK hw j hx
  cycle := by
    filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
    have := relCycle_push (chain_K Φ hK) Φ.cycle.self_of_nhds
      (contDiff_slice I.smooth (w - s + s₀)) (T := 𝔇.D ∩ 𝔇.F w) fun y hy => by
        refine ⟨I.memD _ (shift_mem hw) y hy.2 hy.1.1, ?_⟩
        have := iso_mem I (shift_mem hw) hs hy.2 hy.1.2
        rwa [show s + (w - s + s₀ - s₀) = w by ring] at this
    rw [push_chain] at this
    exact this

theorem fibPer_trFam (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K) (w₀ : ℂ) (hw₀ : w₀ ∈ ball s r) :
    𝔇.fibPer (trFam I Φ hs hK w₀ hw₀) = trPer I Φ := rfl

theorem tube_trFam (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K) (w₀ : ℂ) (hw₀ : w₀ ∈ ball s r) (s₁ : ℂ)
    (ε₁ : ℝ) : tube 𝔇 (trFam I Φ hs hK w₀ hw₀) s₁ ε₁ = trTube I Φ s₁ ε₁ := rfl

theorem contDiff_circ_cube {n : ℕ} (c : ℂ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun v : Fin (n + 1) → ℝ => circ c ε (v 0) := by
  have := contDiff_circ' (c := fun _ : ℝ × ℝ => c) (ρ := fun _ => ε) (θ := fun p => p.1)
    contDiff_const contDiff_const contDiff_fst
  exact this.comp ((contDiff_apply ℝ ℝ (0 : Fin (n + 1))).prodMk (contDiff_const (c := (0 : ℝ))))

/-- **The transported fibre period is a tube period** near `s₁`. -/
theorem trPer_eq_per (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K) {s₁ : ℂ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ball s₁ (2 * ε₁) ⊆ ball s r) {s' : ℂ} (hs' : s' ∈ ball s₁ ε₁) :
    trPer I Φ s' = -(2 * Real.pi * Complex.I)⁻¹ * 𝔇.per (trTube I Φ s₁ ε₁) s' := by
  have hr : 0 < r := pos_of_mem_ball hs
  have hss : s ∈ ball s r := mem_ball_self hr
  set Φ' := trFam I Φ hs hK s hss with hΦ'
  set d := dist s' s₁ with hd
  have hd1 : d < ε₁ := hs'
  have hd0 : 0 ≤ d := dist_nonneg
  set c2 : ℂ := 2 * Real.pi * Complex.I with hc2def
  have hc2 : c2 ≠ 0 := by simp [c2, Real.pi_ne_zero, Complex.I_ne_zero]
  have key : ∀ ε ∈ Ioo 0 (ε₁ - d),
      tubeAvg Φ' s' ε = -c2⁻¹ * 𝔇.per (trTube I Φ s₁ ε₁) s' := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεd : ε < ε₁ - d := hε.2
    -- the homotopy of tubes
    set A : ℝ → ℝ → ℂ := fun t θ =>
      circ (s' + (t : ℂ) * (s₁ - s')) (ε + t * (ε₁ - ε)) θ - s + s₀ with hA
    have hAs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => A p.1 p.2 := by
      have hc : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => s' + (p.1 : ℂ) * (s₁ - s') :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
      have hρ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => ε + p.1 * (ε₁ - ε) :=
        contDiff_const.add (contDiff_fst.mul contDiff_const)
      exact ((contDiff_circ' hc hρ contDiff_snd).sub contDiff_const).add contDiff_const
    -- the circles stay in `B(s₁, 2ε₁)` and avoid `s'`
    have hgeo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        circ (s' + (t : ℂ) * (s₁ - s')) (ε + t * (ε₁ - ε)) θ ∈ ball s r ∧
          circ (s' + (t : ℂ) * (s₁ - s')) (ε + t * (ε₁ - ε)) θ ≠ s' := by
      intro t ht θ
      set cc := s' + (t : ℂ) * (s₁ - s')
      have hρ0 : 0 ≤ ε + t * (ε₁ - ε) := by nlinarith [ht.1, ht.2]
      have hρ1 : ε + t * (ε₁ - ε) ≤ ε₁ := by nlinarith [ht.1, ht.2]
      have h1 : dist (circ cc (ε + t * (ε₁ - ε)) θ) cc = ε + t * (ε₁ - ε) := by
        rw [dist_circ, abs_of_nonneg hρ0]
      have h2 : dist cc s' = t * d := by rw [dist_seg_eq _ _ ht.1, dist_comm]
      have h3 : dist cc s₁ ≤ d := by rw [hd, dist_comm s' s₁]; exact dist_seg' _ _ ht
      constructor
      · refine hb ?_
        rw [mem_ball]
        calc dist (circ cc (ε + t * (ε₁ - ε)) θ) s₁
            ≤ dist (circ cc (ε + t * (ε₁ - ε)) θ) cc + dist cc s₁ := dist_triangle _ _ _
          _ < 2 * ε₁ := by linarith
      · intro he
        have h4 : dist (circ cc (ε + t * (ε₁ - ε)) θ) s' = 0 := by rw [he, dist_self]
        have := dist_triangle (circ cc (ε + t * (ε₁ - ε)) θ) s' cc
        rw [h1, h4, dist_comm s' cc, h2] at this
        nlinarith [ht.1, ht.2]
    have hmk := per_mkG 𝔇 Φ.coef (φ := I.φ) I.smooth (Ψ := Φ.Ψ) Φ.smooth (A := A)
      (W := fun _ _ => s) hAs contDiff_const s'
      (fun j t ht θ _ x hx => by
        have hm := trΨ_mem I Φ hs hK (hgeo t ht θ).1 j hx
        exact ⟨hm.1, fun h => (hgeo t ht θ).2 (hm.2.symm.trans h)⟩)
      (fun t => ⟨by simp only [hA, circ_zero_eq_one], rfl⟩)
      (fun t ht θ _ => relCycle_tr I Φ (shift_mem (hgeo t ht θ).1) hK Φ.cycle.self_of_nhds)
    have e0 : tube 𝔇 Φ' s' ε = ∑ j, Φ.coef j • Finsupp.single (fun v : Fin (𝔇.q + 1) → ℝ =>
        I.φ (A 0 (v 0)) (Φ.Ψ j s (Fin.tail v))) 1 :=
      chain_eq _ fun j => by funext v; simp [hA, tubeCube, Φ', trFam, trΨ]
    have e1 : trTube I Φ s₁ ε₁ = ∑ j, Φ.coef j • Finsupp.single
        (fun v : Fin (𝔇.q + 1) → ℝ => I.φ (A 1 (v 0)) (Φ.Ψ j s (Fin.tail v))) 1 :=
      chain_eq _ fun j => by funext v; simp [hA, tubeCube, trΨ]
    have ht := per_tube Φ' isOpen_ball (fun s'' hs'' j x hx => trΨ_mem I Φ hs hK hs'' j hx)
      hε0.ne' (fun θ => by simpa using (hgeo 0 ⟨le_rfl, zero_le_one⟩ θ).1)
    rw [e0, hmk, ← e1] at ht
    change 𝔇.per (trTube I Φ s₁ ε₁) s' = -c2 * tubeAvg Φ' s' ε at ht
    rw [ht]
    field_simp
  have := eq_at_zero (f := tubeAvg Φ' s') (g := fun _ => -c2⁻¹ * 𝔇.per (trTube I Φ s₁ ε₁) s')
    (continuous_tubeAvg Φ' s').continuousAt continuousAt_const (by linarith) key
  rw [tubeAvg_zero] at this
  exact this

/-- **The transported fibre period continues the original one.** -/
theorem fibPer_eq_trPer (I : Iso 𝔇 s₀ r K) {s : ℂ} (Φ : 𝔇.FibFam s) (hs : s ∈ ball s₀ r)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ + dist s s₀ < r)
    (hgood : ∀ u ∈ ball s δ, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ 𝔇.F u ∧ Φ.Ψ j u x ∈ K) ∧
      RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u))
    {u : ℂ} (hu : u ∈ ball s (δ / 2)) :
    𝔇.fibPer Φ u = trPer I Φ u := by
  have hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K := fun j x hx =>
    ((hgood s (mem_ball_self hδ)).1 j x hx).2
  have hr : 0 < r := pos_of_mem_ball hs
  have hss : s ∈ ball s r := mem_ball_self hr
  have hδr' : δ < r := by linarith [dist_nonneg (x := s) (y := s₀)]
  set Φ' := trFam I Φ hs hK s hss with hΦ'
  have hu' : dist u s < δ / 2 := hu
  have key : ∀ ε ∈ Ioo 0 (δ / 2), tubeAvg Φ u ε = tubeAvg Φ' u ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    set W : ℝ → ℝ → ℂ := fun t θ => circ u ε θ + (t : ℂ) * (s - circ u ε θ) with hW
    set A : ℝ → ℝ → ℂ := fun t θ => s₀ + (t : ℂ) * (circ u ε θ - s) with hA
    have hcs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => circ u ε p.2 :=
      contDiff_circ' contDiff_const contDiff_const contDiff_snd
    have hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => W p.1 p.2 :=
      hcs.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_const.sub hcs))
    have hAs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => A p.1 p.2 :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (hcs.sub contDiff_const))
    -- geometry
    have hw : ∀ θ : ℝ, dist (circ u ε θ) s < δ := by
      intro θ
      have := dist_triangle (circ u ε θ) u s
      rw [dist_circ, abs_of_pos hε0] at this
      linarith [hε.2]
    have hwu : ∀ θ : ℝ, circ u ε θ ≠ u := by
      intro θ he
      have := dist_circ u ε θ
      rw [he, dist_self, abs_of_pos hε0] at this
      linarith
    have hWb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, W t θ ∈ ball s δ := by
      intro t ht θ
      have := dist_seg' (circ u ε θ) s ht
      rw [mem_ball]
      rw [dist_comm s] at this
      exact lt_of_le_of_lt this (hw θ)
    have hWr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, W t θ ∈ ball s₀ r := by
      intro t ht θ
      have := dist_triangle (W t θ) s s₀
      rw [mem_ball]
      linarith [show dist (W t θ) s < δ from hWb t ht θ]
    have hAr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, A t θ ∈ ball s₀ r := by
      intro t ht θ
      rw [mem_ball]
      have : dist (A t θ) s₀ = t * dist (circ u ε θ) s := by
        rw [dist_eq_norm, show A t θ - s₀ = (t : ℂ) * (circ u ε θ - s) by simp [hA],
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
      rw [this]
      have := hw θ
      nlinarith [ht.1, ht.2, dist_nonneg (x := circ u ε θ) (y := s)]
    have hmk := per_mkG 𝔇 Φ.coef (φ := I.φ) I.smooth (Ψ := Φ.Ψ) Φ.smooth hAs hWs u
      (fun j t ht θ _ x hx => by
        have hg := (hgood _ (hWb t ht θ)).1 j x hx
        have hm := iso_mem I (hAr t ht θ) (hWr t ht θ) hg.2 hg.1
        have he : W t θ + (A t θ - s₀) = circ u ε θ := by simp only [hW, hA]; ring
        rw [he] at hm
        exact ⟨hm.1, fun h => hwu θ (hm.2.symm.trans h)⟩)
      (fun t => by simp only [hA, hW, circ_zero_eq_one, and_self])
      (fun t ht θ _ => relCycle_tr I Φ (hAr t ht θ) (fun j x hx => ((hgood _ (hWb t ht θ)).1 j x hx).2)
        (hgood _ (hWb t ht θ)).2)
    have e0 : tube 𝔇 Φ u ε = ∑ j, Φ.coef j • Finsupp.single (fun v : Fin (𝔇.q + 1) → ℝ =>
        I.φ (A 0 (v 0)) (Φ.Ψ j (W 0 (v 0)) (Fin.tail v))) 1 :=
      chain_eq _ fun j => by funext v; simp [hA, hW, tubeCube, I.init]
    have e1 : tube 𝔇 Φ' u ε = ∑ j, Φ.coef j • Finsupp.single (fun v : Fin (𝔇.q + 1) → ℝ =>
        I.φ (A 1 (v 0)) (Φ.Ψ j (W 1 (v 0)) (Fin.tail v))) 1 := by
      refine chain_eq _ fun j => ?_
      funext v
      simp only [hA, hW, tubeCube, Φ', trFam, trΨ, Complex.ofReal_one, one_mul,
        add_sub_cancel]
      congr 1
      ring
    have h0 := per_tube Φ isOpen_ball (fun s'' hs'' j x hx => ((hgood s'' hs'').1 j x hx).1)
      hε0.ne' (fun θ => hw θ)
    have h1 := per_tube Φ' isOpen_ball (fun s'' hs'' j x hx => trΨ_mem I Φ hs hK hs'' j hx)
      hε0.ne' (fun θ => (ball_subset_ball hδr'.le) (hw θ))
    rw [e0, hmk, ← e1, h1] at h0
    have hc2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact (mul_left_cancel₀ (neg_ne_zero.2 hc2) h0).symm
  have := eq_at_zero (continuous_tubeAvg Φ u).continuousAt (continuous_tubeAvg Φ' u).continuousAt
    (by linarith) key
  rwa [tubeAvg_zero, tubeAvg_zero] at this

end tr

end FibLoc

open FibLoc TrivHyp LerayTube in
/-- **`FibLocSysHyp` from local triviality**, for every cube datum: off the exceptional set of
`LocTrivHyp`, the fibre-period germs form a local system. -/
theorem fibLocSysHyp_of_locTriv {𝔇 : CubeDatum} (hT : LocTrivHyp 𝔇) : FibLocSysHyp 𝔇 := by
  obtain ⟨E, hE, hT⟩ := hT
  refine ⟨E, hE, ⟨fun {s f g} ⟨Φ, hΦ⟩ hfg => ⟨Φ, hfg.symm.trans hΦ⟩, ?_⟩⟩
  intro s₀ hs₀
  obtain ⟨r, hr, hK⟩ := hT s₀ hs₀
  refine ⟨r / 2, half_pos hr, fun s hs f ⟨Φ, hfΦ⟩ => ?_⟩
  have hs2 : dist s s₀ < r / 2 := hs
  have hsr : s ∈ ball s₀ r := ball_subset_ball (by linarith) hs
  obtain ⟨δ₀, hδ₀, hgood₀⟩ := Metric.eventually_nhds_iff_ball.1 (Φ.mem.and Φ.cycle)
  set δ : ℝ := min (δ₀ / 2) ((r / 2 - dist s s₀) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδδ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδr : δ + dist s s₀ < r := by
    have := min_le_right (δ₀ / 2) ((r / 2 - dist s s₀) / 2)
    linarith
  -- the compact set swept out near `s`, and the isotopy over it
  set K : Set (Fin 𝔇.N → ℂ) := ⋃ j, (fun p : ℂ × (Fin 𝔇.q → ℝ) => Φ.Ψ j p.1 p.2) ''
    (closedBall s δ ×ˢ cube 𝔇.q) with hKdef
  have hKc : IsCompact K := isCompact_iUnion fun j =>
    ((isCompact_closedBall s δ).prod isCompact_Icc).image (Φ.smooth j).continuous
  have hKmem : ∀ u ∈ closedBall s δ, ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ K :=
    fun u hu j x hx => mem_iUnion.2 ⟨j, (u, x), ⟨hu, hx⟩, rfl⟩
  have hgood : ∀ u ∈ closedBall s δ, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ 𝔇.F u) ∧
      RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u) :=
    fun u hu => hgood₀ u (closedBall_subset_ball hδδ₀ hu)
  have hKY : K ⊆ 𝔇.Y := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩ := hj
    exact ((hgood u hu).1 j x hx).1
  obtain ⟨φ, hsm, hinit, hprop⟩ := hK K hKc hKY
  let I : Iso 𝔇 s₀ r K := ⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy => (hprop a ha y hy).2.1, fun a ha y hy => (hprop a ha y hy).2.2⟩
  have hKs : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K := hKmem s (mem_closedBall_self hδ0.le)
  have hball : ∀ s' ∈ ball s₀ (r / 2), s' ∈ ball s r := fun s' hs' => by
    have : dist s' s₀ < r / 2 := hs'
    rw [mem_ball]; linarith [dist_triangle_right s' s s₀]
  refine ⟨fun s' => 2 * Real.pi * Complex.I * trPer I Φ s', ?_, ?_,
    fun s' hs' => ⟨trFam I Φ hsr hKs s' (hball s' hs'), EventuallyEq.rfl⟩⟩
  · -- the continuation is holomorphic: locally a tube period
    intro s₁ hs₁
    have hs₁r : dist s₁ s < r := hball s₁ hs₁
    set ε₁ : ℝ := (r - dist s₁ s) / 2 with hε₁def
    have hε₁ : 0 < ε₁ := by linarith
    have hb : ball s₁ (2 * ε₁) ⊆ ball s r := by
      intro w hw
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w s₁ s]
    have heq : (fun s' => 2 * Real.pi * Complex.I * trPer I Φ s') =ᶠ[𝓝 s₁] fun s' =>
        2 * Real.pi * Complex.I * (-(2 * Real.pi * Complex.I)⁻¹ * 𝔇.per (trTube I Φ s₁ ε₁) s') := by
      filter_upwards [ball_mem_nhds s₁ hε₁] with s' hs'
      rw [trPer_eq_per I Φ hsr hKs hε₁ hb hs']
    refine AnalyticAt.congr ?_ heq.symm
    refine analyticAt_const.mul (analyticAt_const.mul ?_)
    refine TrivPer.analyticAt_per (trTube I Φ s₁ ε₁) (fun c hc => ?_) (fun c hc v hv => ?_)
    · obtain ⟨j, rfl⟩ := support_chain_subset _ _ hc
      exact (contDiff_trΨ I Φ j).comp ((contDiff_circ_cube s₁ ε₁).prodMk
        (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _))
    · obtain ⟨j, rfl⟩ := support_chain_subset _ _ hc
      have hcb : circ s₁ ε₁ (v 0) ∈ ball s r := hb (by
        rw [mem_ball, dist_circ, abs_of_pos hε₁]; linarith)
      have hm := trΨ_mem I Φ hsr hKs hcb j (x := Fin.tail v) ⟨fun i => hv.1 _, fun i => hv.2 _⟩
      intro he
      have := dist_circ s₁ ε₁ (v 0)
      rw [← hm.2, show MvPolynomial.eval (trΨ I Φ j (circ s₁ ε₁ (v 0)) (Fin.tail v)) 𝔇.U = s₁
        from he, dist_self, abs_of_pos hε₁] at this
      linarith
  · -- the continuation agrees with `f` near `s`
    have hgood' : ∀ u ∈ ball s δ, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ 𝔇.F u ∧ Φ.Ψ j u x ∈ K) ∧
        RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u) :=
      fun u hu => ⟨fun j x hx => ⟨(hgood u (ball_subset_closedBall hu)).1 j x hx,
        hKmem u (ball_subset_closedBall hu) j x hx⟩, (hgood u (ball_subset_closedBall hu)).2⟩
    filter_upwards [ball_mem_nhds s (half_pos hδ0), hfΦ] with u hu hfu
    rw [hfu, fibPer_eq_trPer I Φ hsr hδ0 hδr hgood' hu]

end SemialgMoments.ArithVar.VarN
