# Vendored code: `vendor/OAIVendor`

The files under `vendor/OAIVendor/` are copied from the OpenAI mathematics repository
<https://github.com/openai/math>, directory `lean/OAI/`, at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1` (2026-12-12), the commit the `cube_moments` copy also
comes from. That code is distributed under the Apache License, Version 2.0 (`vendor/LICENSE`).
Copyright for those files remains with their original authors.

They supply what `SemialgMoments/New/MZVLevel.lean` needs beyond the pruned copy in
`cube_moments` and the `OAIExt` extension: the path matrices of `ℙ¹ ∖ {0, ξ⁻¹, ∞}`, the fact that
they are mixed Tate (`MTPaths.assembled`, `MTGeo.assembled`), and the identification of their
coefficients with multiple zeta values (`Hoffman.Realization.assembled`).

**The vendored files are modified** (Apache-2.0 §4(b)):

* **Module selection.** 101 modules: the 95 upstream modules that contain a declaration in the
  dependency closure of the results of `MZVLevel.lean` and are in neither `cube_moments` nor
  `OAIExt`, plus 6 *restoration* modules (`…/Restored.lean`, below). Five further needed modules
  and two restorations are taken from `OAIExt`, which holds the same upstream sources.
* **Module renaming.** `OAI.X` is renamed `OAIVendor.X`, because the `cube_moments` package owns
  the module prefix `OAI.*`. Namespaces and declaration names are unchanged.
* **Restorations.** Six modules of `cube_moments` (`Curves/ComparisonSpec`,
  `Curves/Integrals/Basic`, `Curves/Integrals/Piecewise`, `Curves/Paths/PathBasis`,
  `Geo/Point/RatPt`, `Proofs/PolynomialApproximation`) lost declarations to pruning that are needed
  here. For each, `OAIVendor.X.Restored` holds the upstream file with every declaration removed that
  is still present (and not private) in the pruned copy, and `public import`s the pruned copy. So
  nothing is declared twice and `cube_moments` is untouched; its build is reused.
* **Declaration trimming.** In the 95 copied modules, declarations that depend on modules not
  included are deleted, together with `variable`/`open`/`include`/`attribute` lines (or binder
  groups within them) that mention deleted declarations. Every remaining declaration is unchanged.
* **Import rewriting.** Imports of omitted modules are replaced by their nearest included
  ancestors; imports of the 7 shared modules point to `OAIExt`.

No toolchain port was needed: the files compile unchanged under Lean `v4.35.0-rc2` /
Mathlib `0653561`.

`tools/oaivendor/` regenerates this directory byte for byte (`python3 -I tools/oaivendor/gen.py
vendor`); its `README.md` describes how the inputs were computed.

## `OAIVendor.RectU`: rectilinearisation and Stokes with real parameters

`vendor/OAIVendor/RectU/` ports the rectilinearisation of semialgebraic functions, and the Stokes
theorem it yields, from `SA ∅` (no parameters) to `SA univ` (real parameters). Source commit as
above. Files:

* `Ready`, `Firm`, `RootAux`, `GateSystem`, `Lift`, `Split`, `Toric`, `Cuts`, `Cylinder`: copied
  from `cube_moments` `OAI/NumberTheory/Transcendence/MumfordTate/KZ/`. `Jacobian` and
  `SAMeasure` are imported from `cube_moments` unchanged.
* `Stokes`: from `Problem26/S4/SATame.lean` and `Problem26/ThmZ/Charts.lean`
  (`null_compl_images`); main result `Problem26.S4U.stokesSAU`, with `tame_of_sacU` and
  `goodClass_sacU`. The generic parts (`stokes_core`, `GoodClass`, `Tame`) are imported from
  `Problem26.S4.GraphTrick`; the `SA.QE` instance from `Problem26.ThmZ.Statement`.

Modifications: namespace `OAI.NumberTheory.Transcendence.Rect` renamed
`OAI.NumberTheory.Transcendence.RectU` (so nothing clashes with the originals); imports of copied
modules renamed `OAI.NumberTheory.Transcendence.MumfordTate.KZ.X` → `OAIVendor.RectU.X`; all
polynomial coefficients `ℚ` → `ℝ` (`Poly`, `Gate.root`, `Eqns`, …; `Gate.rat`/`Ready.rat` now take
a real constant); `SA ∅` → `SA univ`; in `Lift`, a new lemma `qf_univ` (`SA univ` ⇒ quantifier-free
over `algebraMap ℝ ℝ`, via `SA.qf_of_mem`) replaces `SA.qf_empty`, and `sa_pv` uses
`SA.const_univ` for the coefficients; in `Cylinder`, `exists_fan (K := ∅)` → `(K := univ)`.
