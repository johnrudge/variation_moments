# Vendored code

This repository contains three kinds of code that are not original to it:

1. `OAI/` and `Problem26/`, copied without change from `cube_moments`;
2. `SemialgMoments/OAIExt/OAI/`, further files of the OpenAI library restored on top of `OAI/`;
3. `vendor/OAIVendor/`, more files of the OpenAI library, under a renamed module prefix.

All of the OpenAI code comes from <https://github.com/openai/math>, directory `lean/OAI/`, commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, under the Apache License 2.0 (`LICENSE`,
`vendor/LICENSE`). The rest of `SemialgMoments/` is not vendored: it was
written for this project or for the companion project `mass_moments` by the same author, and some of
it adapts proofs of `Problem26/` and of the OpenAI library.

## `OAI/` and `Problem26/`

`OAI/` and `Problem26/` are copied without change from
<https://github.com/johnrudge/cube_moments>, commit `9e5fae212e1e0c2dc6280e8a5addb56c0b70ffc4`, the
formalisation of the companion paper *Polynomials with vanishing moments on the unit cube*
(Apache License 2.0). They are copied rather than required as a Lake dependency because Palomar
does not accept a repository whose modules `Challenge` and `Solution` also exist in a dependency.

`Problem26/` is original work of that project. `OAI/` is third-party code, which that project
modified. The rest of this file is its description of the modifications.

### `OAI/`

The directory `OAI/` holds files copied from the OpenAI mathematics repository
<https://github.com/openai/math>, directory `lean/OAI/`, at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1` (2026-12-12). That code is distributed under the
Apache License, Version 2.0. `LICENSE` is the Apache-2.0 text, the same as the upstream
repository's `lean/LICENSE`. Copyright for those files remains with their original authors.

**The vendored files are modified** (Apache-2.0 §4(b)):

* **Module selection.** Only the 2788 modules needed to elaborate `Problem26.problem26` are
  included: modules containing a declaration in its dependency closure, plus modules that provide
  tactics, notation or instances used there.
* **Declaration trimming.** Inside the included files, declarations that the proof does not use and
  that depend on omitted modules are deleted (217 files). So are the `variable` / `open` /
  `attribute` commands and examples that mention them. Every remaining declaration is unchanged.
* **Import rewriting.** Imports of omitted modules are replaced by their nearest included ancestors.
  Some `public import`s of Mathlib modules are added where Mathlib's import structure changed.
* **Port fixes** for Lean `v4.35.0-rc2` / Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
  (upstream targets Lean `v4.34.1` with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`):
  * `Arith/Place/Defs`, `Arith/Place/Value`
  * `Deep/PBC/Stone`, `Deep/Tray/PDFil`
  * `Groups/Torus/Split`
  * `MumfordTate/Refine/Sign`
  * `Curves/RCost/Height` (instance-search heartbeat option)
* **Performance re-proofs.** These files were re-proved to cut elaboration time and memory. Statements
  of declarations used by other modules are unchanged; some internal helper lemmas changed or were
  added. All paths are below `OAI/NumberTheory/Transcendence/`:
  * `Deep/Absolute/{PPBatch, PPModel, PPOmegaAction, PPProjective, WeaveEt, UnitComparison}`
  * `Deep/Artin/Cross`
  * `Deep/Frob/{Evaluation, RelayEval, Special}`
  * `Deep/Relative/{ChartModel, Reflect}`
  * `Geo/Deligne/{AlgHodge, MixedLog}`, `Geo/Katz/Fiber`, `Geo/Log/DR`
  * `MumfordTate/M/MarkMarkerSpread`
* **Kernel-replay fixes.** Palomar re-checks the whole proof with every definition body visible.
  The module system hides some bodies during an ordinary build, and in these files exposing them made
  some declarations very expensive (minutes, or more than 32 GiB) to re-check. Paths below
  `OAI/NumberTheory/Transcendence/`:
  * Hidden definitions made opaque to the kernel with Mathlib's `irreducible_def` (names and types
    unchanged; importing modules could never see these bodies anyway): `Geo/Cx/Basic`,
    `Deep/Fontaine/{BC, BD}`, `Deep/Absolute/Tensor`. In `Deep/Et/Square` a proof is wrapped in an
    `opaque` witness. New `*_unfold` equation lemmas and a few transport helpers are added.
  * Proof-only changes that avoid mixing two instances of `Fact (Nat.Prime p)` in one proof:
    `Arith/Local/KW`, `MumfordTate/F/Boundary`, `MumfordTate/M/{SkeletonB, CrystalSkeletonF}`,
    `MumfordTate/Realization/SysDeRham`, `Deep/Lisse/CellMatrices`.
* **NanoDa fixes.** The independent checker NanoDa does not compare the arguments of `abbrev`-headed
  terms, so proofs that mix two definitionally equal forms of one object cost it minutes and up to
  36 GB each. These files were changed so that the whole proof checks within 19 GiB; types of existing
  declarations are unchanged. Paths below `OAI/NumberTheory/Transcendence/`:
  * Proofs rewritten, with small helper definitions and lemmas added:
    `Deep/Absolute/{ComparisonProof, PPBatch, WeaveEt}`, `Deep/Leading/{Reduction, Scalar, Strengthening}`,
    `Deep/Lisse/{BaseTransport, CellArch, CellMatrices}`, `Deep/Relative/{Lens, Match, Reflect}`,
    `MumfordTate/M/EtFormula`, `MumfordTate/Realization/{PPeriodCross, PPeriodFormula, SysTheory}`.
  * Definition bodies replaced by definitionally equal ones: `Pool.Reflects` and `Pool.Notes`
    (`Deep/Relative`), the additive monoid of `A.Lim` (`Deep/ATower`), `Theory.obj` and `Theory.map`
    (`Geo/Log/Space`), and fields of `Frame.transport` (`Deep/Lisse`).
  * `etTowerX`, `ETZX`, `ETX`, `etTower`, `ETZ` and `ET` in `Deep/Et/Adic` are `@[reducible] def`
    instead of `abbrev`.

Module paths and declaration names are unchanged. `Challenge.lean` and
`Solution.lean` are original work of this project.

## `SemialgMoments/OAIExt/`

The 104 files under `SemialgMoments/OAIExt/` restore parts of the OpenAI library that the pruned
copy in `OAI/` drops, chiefly the grading, intersection and Goursat layer of
`Groups/RSys` and the `MumfordTate.Example` development (used for the levels of logarithms and of
multiple zeta values, and for the Lindemann–Weierstrass theorem). Files under
`SemialgMoments/OAIExt/OAI/…` are copied from the OpenAI mathematics repository, directory
`lean/OAI/`, at the same commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache License 2.0,
see `LICENSE`; copyright remains with the original authors). **They are modified**
(Apache-2.0 §4(b)):

* **Module renaming.** `OAI.X` is renamed `SemialgMoments.OAIExt.OAI.X`, because `OAI/` owns the
  module prefix `OAI.*`. Namespaces and declaration names are unchanged.
* **Supplements.** Where the pruned copy in `OAI/` has the same file, the file here imports the
  pruned copy and adds back only the declarations that the pruning removed, so nothing is declared
  twice and `OAI/` is unchanged.
* **Import rewriting** to the renamed modules.

The other files of `SemialgMoments/OAIExt/` (`Assembly`, `FermatForms`, `KummerInstance`,
`LindemannWeierstrass`, `LogPeriods`) are original to this project and assemble the restored
modules.

## `vendor/OAIVendor/`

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

* **Module selection.** 99 modules: the 93 upstream modules that contain a declaration in the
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
* **Declaration trimming.** In the 93 copied modules, declarations that depend on modules not
  included are deleted, together with `variable`/`open`/`include`/`attribute` lines (or binder
  groups within them) that mention deleted declarations. Every remaining declaration is unchanged.
* **Import rewriting.** Imports of omitted modules are replaced by their nearest included
  ancestors; imports of the 7 shared modules point to `OAIExt`.

No toolchain port was needed: the files compile unchanged under Lean `v4.35.0-rc2` /
Mathlib `0653561`.

The selection and trimming were done by a script (declaration closure followed by trimming), which
is not part of this repository.

### `OAIVendor.RectU`: rectilinearisation and Stokes with real parameters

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
