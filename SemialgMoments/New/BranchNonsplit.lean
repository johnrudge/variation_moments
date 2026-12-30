module

public import SemialgMoments.New.BranchClaimStatement

/-!
# The branch space claim in the wording "totally nonsplit extension"

Let `ρ` be a representation of a monoid on `V`, `Y` a vector whose orbit spans `V`, and
`W = span {ρ g Y - Y}` (`BranchSpace.branchDiff`).  Then `V / W` is the trivial representation
(of dimension one when `Y ∉ W`), so `V` is an extension of the trivial representation by `W`.

* `SplitsAt ρ W W'` — the extension `0 → W/W' → V/W' → V/W → 0` splits: there is an invariant
  `U` with `U ⊔ W = ⊤` and `U ⊓ W = W'`.
* `TotallyNonsplit ρ Y` — `W ≠ ⊤`, and for every invariant `W' ≤ W`, `W' ≠ W`, the extension of
  `V / W` by `W / W'` does not split.
* `totallyNonsplit_iff` — (orbit of `Y` spans `V`; no finiteness) `TotallyNonsplit` is equivalent
  to "`W` is proper and contains every proper invariant subspace".
* `totallyNonsplit_iff_trivialCosocle` — in finite dimension, for `Y ≠ 0`, it is equivalent to
  `BranchSpace.TrivialCosocle`.
* `quotient_trivial_of_notMem` — if `Y ∉ W` then `V / W` is one-dimensional with trivial action.
* `claimAt_iff_totallyNonsplit` — for germs: `ClaimAt S t₀ Y` holds iff `Y` continues along all
  loops, the branch space is finite-dimensional and the branch representation is a totally
  nonsplit extension of the trivial representation by the space of branch differences.
* `branchSpaceClaim_iff_totallyNonsplit` — `BranchSpaceClaim` restated in this wording.
* Guard `nonsplit_not_totallyNonsplit`: a three-dimensional representation (trivial on `V/W`,
  `W = W₁ ⊕ W₂`) whose extension `0 → W → V → V/W → 0` does **not** split, but which is not
  totally nonsplit: modulo `W₁` it splits.  So "nonsplit" is strictly weaker than the claim.
  `mixedRep_splits` records that for the earlier guard `exists_proper_not_unique_maximal` the
  extension itself splits.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace BranchSpace

open Module Submodule

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable {G : Type*} [Monoid G]

/-- The extension `0 → W/W' → V/W' → V/W → 0` splits as an extension of representations: there
is an invariant subspace `U` (the preimage of a complement) with `U + W = V`, `U ∩ W = W'`. -/
def SplitsAt (ρ : G →* Module.End k V) (W W' : Submodule k V) : Prop :=
  ∃ U : Submodule k V, IsInvariant ρ U ∧ U ⊔ W = ⊤ ∧ U ⊓ W = W'

/-- **Totally nonsplit extension of the trivial representation by `W = span {γY - Y}`**:
`W ≠ V`, and for every invariant `W' ≤ W` with `W' ≠ W` the extension of `V / W` by `W / W'`
does not split. -/
def TotallyNonsplit (ρ : G →* Module.End k V) (Y : V) : Prop :=
  branchDiff ρ Y ≠ ⊤ ∧
    ∀ W' : Submodule k V, IsInvariant ρ W' → W' ≤ branchDiff ρ Y → W' ≠ branchDiff ρ Y →
      ¬ SplitsAt ρ (branchDiff ρ Y) W'

variable (ρ : G →* Module.End k V) (Y : V)

theorem IsInvariant.sup {U U' : Submodule k V} (hU : IsInvariant ρ U) (hU' : IsInvariant ρ U') :
    IsInvariant ρ (U ⊔ U') := by
  intro g v hv
  obtain ⟨u, hu, u', hu', rfl⟩ := mem_sup.1 hv
  rw [map_add]
  exact add_mem (mem_sup_left (hU g u hu)) (mem_sup_right (hU' g u' hu'))

theorem IsInvariant.inf {U U' : Submodule k V} (hU : IsInvariant ρ U) (hU' : IsInvariant ρ U') :
    IsInvariant ρ (U ⊓ U') :=
  fun g v hv => ⟨hU g v hv.1, hU' g v hv.2⟩

/-- **Totally nonsplit = unique maximal proper invariant subspace.**  If the orbit of `Y` spans
`V`, the extension is totally nonsplit if and only if `W` is proper and contains every proper
invariant subspace.  No finiteness hypothesis. -/
theorem totallyNonsplit_iff (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) :
    TotallyNonsplit ρ Y ↔
      (branchDiff ρ Y ≠ ⊤ ∧
        ∀ U : Submodule k V, U ≠ ⊤ → IsInvariant ρ U → U ≤ branchDiff ρ Y) := by
  constructor
  · rintro ⟨hW, H⟩
    refine ⟨hW, fun U hUt hU => ?_⟩
    by_contra hle
    have hsup : U ⊔ branchDiff ρ Y = ⊤ := by
      by_contra hne
      have := eq_branchDiff_of_le ρ Y hspan hne le_sup_right
      exact hle (this ▸ le_sup_left)
    refine H (U ⊓ branchDiff ρ Y) (IsInvariant.inf ρ hU (branchDiff_invariant ρ Y)) inf_le_right
      (fun h => ?_) ⟨U, hU, hsup, rfl⟩
    have hWU : branchDiff ρ Y ≤ U := inf_eq_right.1 h
    exact hle (eq_branchDiff_of_le ρ Y hspan hUt hWU).le
  · rintro ⟨hW, hmax⟩
    refine ⟨hW, fun W' _ _ hne => ?_⟩
    rintro ⟨U, hU, hsup, hinf⟩
    by_cases hUt : U = ⊤
    · apply hne
      rw [← hinf, hUt, top_inf_eq]
    · apply hW
      rw [← hsup]
      exact (sup_eq_right.2 (hmax U hUt hU)).symm

/-- In finite dimension, for `Y ≠ 0` with spanning orbit: totally nonsplit iff every simple
quotient is trivial. -/
theorem totallyNonsplit_iff_trivialCosocle [FiniteDimensional k V] (hY : Y ≠ 0)
    (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) :
    TotallyNonsplit ρ Y ↔ TrivialCosocle ρ Y :=
  (totallyNonsplit_iff ρ Y hspan).trans (branchSpace_iff ρ Y hY hspan)

/-- A totally nonsplit extension has `Y ≠ 0`. -/
theorem TotallyNonsplit.ne_zero {ρ : G →* Module.End k V} {Y : V}
    (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤) (H : TotallyNonsplit ρ Y) : Y ≠ 0 := by
  rintro rfl
  apply H.1
  have h0 : (⊤ : Submodule k V) = ⊥ := by
    rw [← hspan, eq_bot_iff, span_le]
    rintro _ ⟨g, rfl⟩
    simp
  rw [h0]
  exact le_antisymm (h0 ▸ le_top) bot_le

/-- **The quotient is the trivial representation of dimension one.**  If the orbit of `Y` spans
`V` and `Y ∉ W`, then `V / W` is one-dimensional and every `ρ g` induces the identity on it. -/
theorem quotient_trivial_of_notMem (hspan : span k (Set.range fun g : G => ρ g Y) = ⊤)
    (hY : Y ∉ branchDiff ρ Y) :
    finrank k (V ⧸ branchDiff ρ Y) = 1 ∧
      ∀ (g : G) (v : V), (Submodule.Quotient.mk (ρ g v) : V ⧸ branchDiff ρ Y) =
        Submodule.Quotient.mk v := by
  refine ⟨finrank_quotient_branchDiff ρ Y hspan ((branchDiff_ne_top_iff ρ Y hspan).2 hY),
    fun g v => ?_⟩
  rw [Submodule.Quotient.eq]
  exact smul_sub_mem_branchDiff ρ Y hspan g v

/-! ### Guards -/

/-- For the guard `exists_proper_not_unique_maximal` (the monodromy of `1/(1-t) + 1/√(1-t)`)
the extension `0 → W → V → V/W → 0` itself splits. -/
theorem mixedRep_splits :
    SplitsAt mixedRep (branchDiff mixedRep ((1, 1) : ℂ × ℂ)) ⊥ := by
  have hW : branchDiff mixedRep ((1, 1) : ℂ × ℂ) ≤ LinearMap.ker (LinearMap.fst ℂ ℂ ℂ) := by
    rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    simp [mixedRep_apply]
  have h01 : ((0, 1) : ℂ × ℂ) ∈ branchDiff mixedRep ((1, 1) : ℂ × ℂ) := by
    have h := sub_mem_branchDiff mixedRep ((1, 1) : ℂ × ℂ) (-1)
    have e : mixedRep (-1) ((1, 1) : ℂ × ℂ) - (1, 1) = (-2 : ℂ) • ((0, 1) : ℂ × ℂ) := by
      rw [mixedRep_apply]
      ext <;> simp
      norm_num
    rw [e] at h
    have := (branchDiff mixedRep ((1, 1) : ℂ × ℂ)).smul_mem (-1 / 2 : ℂ) h
    rwa [smul_smul, show (-1 / 2 : ℂ) * -2 = 1 by norm_num, one_smul] at this
  refine ⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩
  · intro g u hu
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hu ⊢
    rw [mixedRep_apply]
    simp [hu]
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have e : ((x, y) : ℂ × ℂ) = (x, 0) + y • ((0, 1) : ℂ × ℂ) := by ext <;> simp
    rw [e]
    exact add_mem (mem_sup_left (by simp)) (mem_sup_right (smul_mem _ _ h01))
  · rw [eq_bot_iff]
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    have h3 := hW h2
    have h1' : y = 0 := by simpa using h1
    have h3' : x = 0 := by simpa using h3
    simp [h1', h3']

/-- The generator `a` of the guard: `(y, u, v) ↦ (y, u + y, v)`. -/
def guardA : Module.End ℂ (ℂ × ℂ × ℂ) where
  toFun x := (x.1, x.2.1 + x.1, x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

/-- The generator `b` of the guard: `(y, u, v) ↦ (y, u, y - v)`. -/
def guardB : Module.End ℂ (ℂ × ℂ × ℂ) where
  toFun x := (x.1, x.2.1, x.1 - x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

/-- The guard representation of the free monoid on two generators. -/
def guardRep : FreeMonoid Bool →* Module.End ℂ (ℂ × ℂ × ℂ) :=
  FreeMonoid.lift fun i => if i then guardA else guardB

theorem guardRep_true (x : ℂ × ℂ × ℂ) :
    guardRep (FreeMonoid.of true) x = (x.1, x.2.1 + x.1, x.2.2) := by
  simp [guardRep, guardA]

theorem guardRep_false (x : ℂ × ℂ × ℂ) :
    guardRep (FreeMonoid.of false) x = (x.1, x.2.1, x.1 - x.2.2) := by
  simp [guardRep, guardB]

/-- A subspace stable under both generators is invariant. -/
theorem guardRep_invariant {U : Submodule ℂ (ℂ × ℂ × ℂ)}
    (ha : ∀ x ∈ U, ((x.1, x.2.1 + x.1, x.2.2) : ℂ × ℂ × ℂ) ∈ U)
    (hb : ∀ x ∈ U, ((x.1, x.2.1, x.1 - x.2.2) : ℂ × ℂ × ℂ) ∈ U) : IsInvariant guardRep U := by
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => intro u hu; simpa using hu
  | of_mul i w ih =>
    intro u hu
    rw [map_mul, Module.End.mul_apply]
    cases i
    · rw [guardRep_false]; exact hb _ (ih u hu)
    · rw [guardRep_true]; exact ha _ (ih u hu)

theorem guardRep_fst (w : FreeMonoid Bool) (x : ℂ × ℂ × ℂ) : (guardRep w x).1 = x.1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih =>
    rw [map_mul, Module.End.mul_apply]
    cases i
    · rw [guardRep_false]; exact ih
    · rw [guardRep_true]; exact ih

/-- The vector `Y` of the guard. -/
def guardY : ℂ × ℂ × ℂ := (1, 0, 0)

theorem branchDiff_guard :
    branchDiff guardRep guardY = LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) := by
  apply le_antisymm
  · rw [branchDiff, span_le]
    rintro _ ⟨g, rfl⟩
    simp [guardRep_fst]
  · rintro ⟨y, u, v⟩ h
    simp only [LinearMap.mem_ker, LinearMap.fst_apply] at h
    subst h
    have h1 : ((0, 1, 0) : ℂ × ℂ × ℂ) ∈ branchDiff guardRep guardY := by
      have := sub_mem_branchDiff guardRep guardY (FreeMonoid.of true)
      rw [guardRep_true] at this
      simpa [guardY] using this
    have h2 : ((0, 0, 1) : ℂ × ℂ × ℂ) ∈ branchDiff guardRep guardY := by
      have := sub_mem_branchDiff guardRep guardY (FreeMonoid.of false)
      rw [guardRep_false] at this
      simpa [guardY] using this
    have e : ((0, u, v) : ℂ × ℂ × ℂ) = u • ((0, 1, 0) : ℂ × ℂ × ℂ) + v • ((0, 0, 1) : ℂ × ℂ × ℂ) := by
      ext <;> simp
    rw [e]
    exact add_mem (smul_mem _ _ h1) (smul_mem _ _ h2)

theorem span_orbit_guard :
    span ℂ (Set.range fun g : FreeMonoid Bool => guardRep g guardY) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, u, v⟩ _
  set T := span ℂ (Set.range fun g : FreeMonoid Bool => guardRep g guardY)
  have h0 : ((1, 0, 0) : ℂ × ℂ × ℂ) ∈ T := subset_span ⟨1, by simp [guardY]⟩
  have h1 : ((1, 1, 0) : ℂ × ℂ × ℂ) ∈ T :=
    subset_span ⟨FreeMonoid.of true, by simp [guardRep_true, guardY]⟩
  have h2 : ((1, 0, 1) : ℂ × ℂ × ℂ) ∈ T :=
    subset_span ⟨FreeMonoid.of false, by simp [guardRep_false, guardY]⟩
  have e : ((y, u, v) : ℂ × ℂ × ℂ) = (y - u - v) • ((1, 0, 0) : ℂ × ℂ × ℂ) +
      u • ((1, 1, 0) : ℂ × ℂ × ℂ) + v • ((1, 0, 1) : ℂ × ℂ × ℂ) := by
    ext
    · simp; ring
    · simp
    · simp
  rw [e]
  exact add_mem (add_mem (smul_mem _ _ h0) (smul_mem _ _ h1)) (smul_mem _ _ h2)

/-- **Guard: nonsplit is weaker than totally nonsplit.**  For `guardRep` on `ℂ³` with
`Y = (1,0,0)`: the orbit of `Y` spans, `W = {y = 0}` is proper, the extension
`0 → W → V → V/W → 0` does not split, and yet for the invariant line `W₁ = ℂ·(0,1,0) ⊂ W` the
extension `0 → W/W₁ → V/W₁ → V/W → 0` splits.  Hence the representation is not totally nonsplit,
and `W` is not the unique maximal proper invariant subspace. -/
theorem nonsplit_not_totallyNonsplit :
    span ℂ (Set.range fun g : FreeMonoid Bool => guardRep g guardY) = ⊤ ∧
      branchDiff guardRep guardY ≠ ⊤ ∧
      ¬ SplitsAt guardRep (branchDiff guardRep guardY) ⊥ ∧
      ¬ TotallyNonsplit guardRep guardY := by
  have hYW : guardY ∉ branchDiff guardRep guardY := by
    rw [branchDiff_guard]
    simp [guardY]
  have hne : branchDiff guardRep guardY ≠ ⊤ := fun h => hYW (h ▸ mem_top)
  refine ⟨span_orbit_guard, hne, ?_, ?_⟩
  · rintro ⟨U, hU, hsup, hinf⟩
    have hY : guardY ∈ U ⊔ branchDiff guardRep guardY := hsup ▸ mem_top
    obtain ⟨x, hx, w, hw, hxw⟩ := mem_sup.1 hY
    have hw1 : w.1 = 0 := by
      rw [branchDiff_guard] at hw
      simpa using hw
    have hx1 : x.1 = 1 := by
      have := congrArg Prod.fst hxw
      simp only [Prod.fst_add, hw1, add_zero] at this
      simpa [guardY] using this
    have hd : guardRep (FreeMonoid.of true) x - x ∈ U ⊓ branchDiff guardRep guardY :=
      ⟨sub_mem (hU _ x hx) hx, smul_sub_mem_branchDiff guardRep guardY span_orbit_guard _ x⟩
    rw [hinf, Submodule.mem_bot, guardRep_true] at hd
    have := congrArg (fun z : ℂ × ℂ × ℂ => z.2.1) hd
    simp [hx1] at this
  · intro H
    let W₁ : Submodule ℂ (ℂ × ℂ × ℂ) :=
      LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) ⊓
        LinearMap.ker ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ)))
    let U : Submodule ℂ (ℂ × ℂ × ℂ) :=
      LinearMap.ker ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ)) -
        (1 / 2 : ℂ) • LinearMap.fst ℂ ℂ (ℂ × ℂ))
    have hW₁ : IsInvariant guardRep W₁ := by
      refine guardRep_invariant (fun x hx => ?_) (fun x hx => ?_)
      · simp only [W₁, mem_inf, LinearMap.mem_ker, LinearMap.fst_apply, LinearMap.comp_apply,
          LinearMap.snd_apply] at hx ⊢
        exact hx
      · simp only [W₁, mem_inf, LinearMap.mem_ker, LinearMap.fst_apply, LinearMap.comp_apply,
          LinearMap.snd_apply] at hx ⊢
        exact ⟨hx.1, by rw [hx.1, hx.2, sub_zero]⟩
    have hU : IsInvariant guardRep U := by
      refine guardRep_invariant (fun x hx => ?_) (fun x hx => ?_)
      · simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply] at hx ⊢
        exact hx
      · simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul] at hx ⊢
        linear_combination -hx
    refine H.2 W₁ hW₁ (by rw [branchDiff_guard]; exact inf_le_left) (fun h => ?_) ⟨U, hU, ?_, ?_⟩
    · have : ((0, 0, 1) : ℂ × ℂ × ℂ) ∈ W₁ := by
        rw [h, branchDiff_guard]; simp
      simp [W₁] at this
    · rw [eq_top_iff]
      rintro ⟨y, u, v⟩ _
      have e : ((y, u, v) : ℂ × ℂ × ℂ) = (y, 0, y / 2) + (0, u, v - y / 2) := by
        ext <;> simp
      rw [e]
      refine add_mem (mem_sup_left ?_) (mem_sup_right ?_)
      · simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
        ring
      · rw [branchDiff_guard]; simp
    · rw [branchDiff_guard]
      ext ⟨y, u, v⟩
      simp only [U, W₁, mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [h2] at h1
        simpa using h1
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, h2]; simp, h1⟩

end BranchSpace

namespace BranchClaim

open Monodromy Submodule BranchSpace

variable {S : Set ℂ} {t₀ : ℂ} {Y : GermAt t₀}

/-- **The branch space claim at a point, in the wording "totally nonsplit extension".**  For a germ
`Y` at `t₀ ∉ S` that continues along every loop avoiding `S`: the conclusion `ClaimAt` of the claim
holds if and only if the branch space is finite-dimensional and the branch representation is a
totally nonsplit extension of the trivial representation by the space of branch differences. -/
theorem claimAt_iff_totallyNonsplit (h0 : t₀ ∉ S) (hc : Continuable S t₀ Y) :
    ClaimAt S t₀ Y ↔
      Module.Finite ℂ (branchSpace S t₀ Y) ∧ TotallyNonsplit (loopRep hc) (baseVec h0 hc) := by
  have hspan := span_orbit_loopRep h0 hc
  constructor
  · intro hC
    refine ⟨hC.finite, (totallyNonsplit_iff _ _ hspan).2 ⟨?_, ?_⟩⟩
    · intro h
      apply hC.diff_lt.ne
      rw [← map_branchDiff_loopRep h0 hc, h, Submodule.map_subtype_top]
    · intro U hUt hU
      have h1 := hC.maximal (U.map (branchSpace S t₀ Y).subtype) (Submodule.map_subtype_le _ _)
        ((isInvariant_loopRep_iff hc U).1 hU) (fun h => hUt ?_)
      · rw [← comap_diffSpace h0 hc]
        intro u hu
        exact h1 ⟨u, hu, rfl⟩
      · apply Submodule.map_injective_of_injective (branchSpace S t₀ Y).injective_subtype
        rw [h, Submodule.map_subtype_top]
  · rintro ⟨hfin, H⟩
    have hY' : baseVec h0 hc ≠ 0 := H.ne_zero hspan
    have hY : Y ≠ 0 := fun h => hY' (Subtype.ext h)
    exact claimAt_of_trivialCosocle h0 hc hY
      ((totallyNonsplit_iff_trivialCosocle _ _ hY' hspan).1 H)

/-- The branch space claim for the power series `Σ M_m t^m`, in the wording "totally nonsplit". -/
def ClaimForNonsplit (M : ℕ → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) ∧
    ∃ S : Set ℂ, S.Finite ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ < r → ∀ h0 : (t₀ : ℂ) ∉ S,
      ∃ hc : Continuable S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)),
        Module.Finite ℂ (branchSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))) ∧
        TotallyNonsplit (loopRep hc) (baseVec h0 hc)

theorem claimFor_iff_nonsplit (M : ℕ → ℂ) : ClaimFor M ↔ ClaimForNonsplit M := by
  constructor
  · rintro ⟨r, hr, hs, S, hS, H⟩
    refine ⟨r, hr, hs, S, hS, fun t₀ h1 h2 h0 => ?_⟩
    have hC := H t₀ h1 h2 h0
    exact ⟨hC.continuable, (claimAt_iff_totallyNonsplit h0 hC.continuable).1 hC⟩
  · rintro ⟨r, hr, hs, S, hS, H⟩
    refine ⟨r, hr, hs, S, hS, fun t₀ h1 h2 h0 => ?_⟩
    obtain ⟨hc, h⟩ := H t₀ h1 h2 h0
    exact (claimAt_iff_totallyNonsplit h0 hc).2 h

end BranchClaim

open BranchClaim in
/-- **The branch space claim in the wording "totally nonsplit extension".**  `BranchSpaceClaim` is
equivalent to: for every semialgebraic pair over `ℝ_alg` with algebraic moments, not all zero,
the moment series has a positive radius of convergence and there is a finite set `S` such that
at every ordinary point `t₀ ∉ S` of the positive real axis in the disc, the germ continues along
all loops avoiding `S`, its branch space is finite-dimensional, and its branch representation is
a totally nonsplit extension of the trivial representation by its space of branch differences. -/
theorem branchSpaceClaim_iff_totallyNonsplit :
    BranchSpaceClaim ↔
      ∀ P : SemialgPair, (∀ m, P.moment m ∈ Problem26.KZ.Qbar) → (∃ m, P.moment m ≠ 0) →
        ClaimForNonsplit P.moment :=
  forall_congr' fun P => forall_congr' fun _ => forall_congr' fun _ =>
    claimFor_iff_nonsplit P.moment

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchSpace.totallyNonsplit_iff
#print axioms SemialgMoments.BranchSpace.totallyNonsplit_iff_trivialCosocle
#print axioms SemialgMoments.BranchSpace.quotient_trivial_of_notMem
#print axioms SemialgMoments.BranchSpace.nonsplit_not_totallyNonsplit
#print axioms SemialgMoments.BranchSpace.mixedRep_splits
#print axioms SemialgMoments.BranchClaim.claimAt_iff_totallyNonsplit
#print axioms SemialgMoments.branchSpaceClaim_iff_totallyNonsplit
