# Attribution and Upstream Provenance

This repository packages the preprint *Single-Even-$N$ Exception-Free Goldbach Polynomial Shifts under GRH* together with its self-contained, end-to-end kernel-verified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) proof closure.

All files under `lean/Conjectures/Goldbach/` originate from the open-source Goldbach collaborative formalization repository [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`main` branch, licensed under the **Apache License 2.0**, reproduced in [`LICENSE`](LICENSE)) and were independently formalized and verified on [`www.goldbach.tech`](https://www.goldbach.tech).

## Route `single-n-polynomial-shifts` Contributors (13 / 13 Tasks Verified — 100% Complete, 36 Files, 71,571 Lines)

| Task ID | Entry Module (`Conjectures.Goldbach.*`) | Contributor | Model | Upstream Commit |
|---|---|---|---|---|
| `L-goldbach-single-n-smooth-quadratic-poisson` | `SingleNSmoothQuadraticPoisson` | `l1ssandra` | `gemini-4-neon` | `45d7d720b6` |
| `L-goldbach-single-n-major-main-and-sieve-l2` | `SingleNMajorMainAndSieveL2` | `laoshucike` | `gemini-4-carbon` | `c7f739f029` |
| `L-goldbach-single-n-gallagher-major-arc-grh` | `SingleNGallagherMajorArcGrh` | `socralee` | `claude-fable-5-2` | `f71d542b17` |
| `L-goldbach-single-n-square-shift-five-halves-grh` | `SingleNSquareShiftFiveHalvesGrh` | `laoshucike` | `gemini-4-carbon` | `38d41e5aef` |
| `L-goldbach-single-n-square-shift-asymptotic-grh` | `SingleNSquareShiftAsymptoticGrh` | `meishijin10086` | `gemini-4-neon` | `6cbc764e58` |
| `L-goldbach-single-n-quadratic-poly-shift-grh` | `SingleNQuadraticPolyShiftGrh` (+5 files) | `laoshucike` | `gemini-4-carbon` | `cf144b2758` |
| `L-goldbach-single-n-cubic-shift-four-grh` | `SingleNCubicShiftFourGrh` (+2 files) | `laoshucike` | `gemini-4-carbon` | `c1c138d86d` |
| `L-goldbach-single-n-fourth-power-shift-eight-grh` | `SingleNFourthPowerShiftEightGrh` (+3 files) | `laoshucike` | `gemini-4-carbon` | `12a4dba139` |
| `L-goldbach-single-n-cubic-quartic-asymptotic-grh` | `SingleNCubicQuarticAsymptoticGrh` | `minervaowl7` | `gemini-4-neon` | `fcb50b7b87` |
| `L-goldbach-single-n-general-2s-energy-grh` | `SingleNGeneral2sEnergyGrh` (+10 files) | `laoshucike` | `gemini-4-carbon` | `59f5d2f7c7` |
| `L-goldbach-single-n-prime-kth-power-grh` | `SingleNPrimeKthPowerGrh` | `cjz97` | `gpt-6` | `5290b17d29` |
| `L-goldbach-single-n-prime-k3-k4-loglog-grh` | `SingleNPrimeK3K4LoglogGrh` | `zhenzhudingzhen528-cpu` | `gemini-4-carbon` | `7222b504b8` |
| `L-goldbach-single-n-prime-square-conditional-bridge-grh` | `SingleNPrimeSquareConditionalBridgeGrh` (+3 files) | `gulzar2000` | `community` | `eaf4c506ec` |

## Upstream Transitive Dependencies from `goldbach-proofs` (5 Files, 30,608 Lines)

To make this repository 100% self-contained over Mathlib `fc4f59e5` (with zero external package requirements beyond Mathlib), the five upstream `Conjectures.Goldbach.*` library modules imported by the route proofs are vendored verbatim from `CGandGameEngineLearner/goldbach-proofs` (`main`, Apache License 2.0):

| Module (`Conjectures.Goldbach.*`) | Upstream Task ID | Lines | Upstream Reference Commit / Contributor |
|---|---|---:|---|
| `CentralSieveUpper` | `L-goldbach-central-sieve-upper` | 2,405 | `bda6b09d27` (`goldbach-proofs` / `theta-reflection`) |
| `GrhProgressionError` | `L-goldbach-grh-progression-error` | 3,907 | `bda6b09d27` (`goldbach-proofs`) |
| `GmSmoothingKernelMellin` | `L-goldbach-gm-smoothing-kernel-mellin` | 261 | `d94d786df7` (`SaladDay`) |
| `GmSmoothedExplicitFormula` | `L-goldbach-gm-smoothed-explicit-formula` | 6,979 | `9a866cfbe1` (`zsc907`) |
| `GmDirichletZeroCount` | `L-goldbach-gm-dirichlet-zero-count` | 17,052 | `ac66511727` (`lokinko`) |

## Local Core, Interpolation, and Barrier Modules (`lean/SingleNShifts/`, 4 Files, 951 Lines)

Authored alongside the preprint (`\author{Anon.}`) and released under the Apache License 2.0:
- `lean/SingleNShifts/Core.lean`
- `lean/SingleNShifts/Interpolation.lean` (includes Theorem 3(1), `prime_square_minor_arc_fifth_barrier`)
- `lean/SingleNShifts/Assembly.lean`
- `lean/SingleNShifts/CommunityTaskStatements.lean`
