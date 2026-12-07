# Single-Even-$N$ Exception-Free Goldbach Polynomial Shifts under GRH

**Preprint, arXiv release bundle, and self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) formalization.**

This repository contains the manuscript *Single-Even-$N$ Exception-Free Goldbach Polynomial Shifts under GRH: Halving the Quadratic Exponent to $(\log N)^{5/2}$ and Unlocking All Prime $k$-th Powers* (`\author{Anon.}`) together with the complete transitive Lean 4.36.0 dependency closure (`32` Lean files, `65,700+` lines, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms) built directly over Mathlib `fc4f59e5`.

---

## Main Results & Exact Formalization Scope

Dirichlet GRH is passed purely as an explicit Mathlib `Prop` hypothesis (`∀ Q χ s, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`) — never declared as a global `axiom`. All kernel-verified theorems below are therefore unconditional Lean 4 logical implications whose axiom footprint is strictly a subset of `[propext, Classical.choice, Quot.sound]`.

| Paper Result | Statement Summary | Verification Status | Lean Theorem |
|---|---|---|---|
| **Theorem 1(1)** (positive proportion, $k=2$) | For every sufficiently large even $N$ (zero exceptions), a positive proportion ($\ge c_1 M$) of $1 \le m \le M = \lfloor C_0(\log N)^{5/2}\rfloor$ (zero $\log\log N$, zero $\varepsilon$) satisfy $N = p_1 + p_2 + 2m^2$. Halves the exponent `5 -> 5/2`. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh` |
| **Theorem 1(2)** (positive proportion, $k=3$) | For every $\varepsilon > 0$ and every sufficiently large even $N$, a positive proportion of $1 \le m \le \lfloor(\log N)^{4+\varepsilon}\rfloor$ satisfy $N = p_1 + p_2 + 2m^3$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNCubicShiftFourGrh` |
| **Theorem 1(2)** (positive proportion, $k=4$) | For every $\varepsilon > 0$ and every sufficiently large even $N$, a positive proportion of $1 \le m \le \lfloor(\log N)^{8+\varepsilon}\rfloor$ satisfy $N = p_1 + p_2 + 2m^4$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh` |
| **Theorem 2(1)** (general $L^{2s}$ energy) | For every real $s \ge 1$, $|D|^{2s} \ll_s (\log X)^{2s+1}\sqrt{H}\, E_s(D)$ for missing Goldbach shifts $D \subset [-H,H]$ on admissible progressions $a + qk$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNGeneral2sEnergyGrh` |
| **Theorem 2(2)** (almost-every prime $k$-th power, $\forall k \ge 3$) | For every integer $k \ge 3$, every $\varepsilon,\delta > 0$, and every sufficiently large even $N$, at most $\delta\,\pi(M)$ primes $\ell \le M = \lfloor(\log N)^{\gamma_k + \varepsilon}\rfloor$ fail $N = p_1 + p_2 + 2\ell^k$, with $\gamma_3 = 6$, $\gamma_4 = 17/2$, $\gamma_k = 2(k+1)+2/k$ ($k \ge 5$). | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNPrimeKthPowerGrh` |
| **Theorem 3(1)** (prime-square $1/5$ barrier) | Major–minor Hölder interpolation beats the prime-square exponent `5` if and only if the minor-arc saving satisfies $\delta > 1/5$. | **End-to-End Lean 4 Verified** | `SingleNShifts.prime_square_minor_arc_fifth_barrier` |
| **Theorem 1(1)–(2)** asymptotic equality & general $2P(m)$; **Theorem 2(2)** $(\log\log N)$ factors at $k=3,4$; **Theorem 3(2)** conditional bridge | Full Hardy–Littlewood asymptotic equality across $[(\log N)^2, N^{1/4}]$, arbitrary quadratic polynomials $2P(m)$, sharper $(\log\log N)^{16/3}\omega(N)$ / $(\log\log N)^8\omega(N)$ factors at $k=3,4$, and the conditional prime-square bridge for $\delta > 1/5$. | Classical prose in paper (Sections 2–5) | — |

### Supporting End-to-End Verified Pillars

| Paper Lemma | Lean Theorem | Lines | Contributor |
|---|---|---:|---|
| Lemma 2.1 (zero-$\log$-loss smooth quadratic Poisson bound, unconditional) | `Conjectures.Goldbach.SingleNSmoothQuadraticPoisson` | 1,956 | `l1ssandra` |
| Lemma 3.1 (modulus-aggregated Gallagher $L^2$ major-arc bound under GRH) | `Conjectures.Goldbach.SingleNGallagherMajorArcGrh` | 3,037 | `socralee` |
| Lemmas 3.2 & 3.3 (major-arc main term + Selberg sieve + $L^2$ singular series) | `Conjectures.Goldbach.SingleNMajorMainAndSieveL2` | 4,424 | `laoshucike` |

---

## Repository Layout

```text
.
├── paper/
│   ├── single_n_goldbach_shifts.tex        # Manuscript source (\author{Anon.})
│   └── single_n_goldbach_shifts.pdf        # Compiled PDF (0 warnings, 0 errors)
├── arxiv-bundle/
│   └── single_n_goldbach_shifts_arxiv.tar.gz
├── lean/
│   ├── Conjectures/Goldbach/               # 27 files: 23 route files + 4 upstream goldbach-proofs deps
│   ├── SingleNShifts/                      # 4 local core, interpolation, barrier & assembly modules
│   └── VerifyAll.lean                      # Imports all main theorems and runs #print axioms
├── tasks/
│   ├── single-n-polynomial-shifts.json     # Task specifications (6 core tasks)
│   ├── single-n-thm1-k3-k4.json            # Task specifications (k=3, k=4 Theorem 1(2))
│   └── verified-closure-manifest.json      # Exact SHA-256 & commit provenance for 8/8 tasks
├── scripts/
│   └── verify_all.py                       # Static TCB/SHA-256 checker & optional Lean audit
├── lakefile.toml                           # Lean 4.36.0 + Mathlib fc4f59e5 configuration
├── lake-manifest.json                      # Pinned Mathlib & transitive dependency commits
├── lean-toolchain                          # leanprover/lean4:v4.36.0
├── ATTRIBUTION.md                          # Detailed contributor & upstream license credits
└── LICENSE                                 # Apache License 2.0
```

---

## Verification & Reproduction

### 1. Fast Static TCB & Provenance Check

```bash
python3 scripts/verify_all.py
```

Verifies:
- `0` forbidden TCB tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`) across all 32 `.lean` files;
- `0` unresolved or external non-Mathlib imports (complete self-contained closure over Mathlib `fc4f59e5`);
- Exact SHA-256 digest match for all 8 route entry files against `tasks/verified-closure-manifest.json`.

### 2. Full Lean 4.36.0 Kernel Build & Axiom Audit

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
lake build VerifyAll
```

*(On machines with 16–24 GB RAM, if parallel elaboration spikes memory on the 17,052-line upstream module `GmDirichletZeroCount.lean`, build it first with `lake build Conjectures.Goldbach.GmDirichletZeroCount` or set `Elab.async = false` in `lakefile.toml`.)*

### Local Kernel `#print axioms` Audit Log

Verified locally on Lean `v4.36.0` (Mathlib `fc4f59e5`, all 31 library modules + `VerifyAll.lean` compiled from scratch sequentially in 717.9 s, exit code 0):

```text
'Conjectures.Goldbach.SingleNSmoothQuadraticPoisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNGallagherMajorArcGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNMajorMainAndSieveL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNCubicShiftFourGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNGeneral2sEnergyGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNPrimeKthPowerGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.prime_square_minor_arc_fifth_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.holder_norm_2s_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.general_2s_energy_bound_from_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.almost_all_prime_power_ratio_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.prime_power_threshold_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.theorem1_quadratic_positive_proportion_and_existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.theorem2_prime_kth_power_exceptional_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Acknowledgments & License

We warmly thank the Goldbach collaborative formalization platform ([`www.goldbach.tech`](https://www.goldbach.tech) / [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)) and community contributors **`l1ssandra`**, **`laoshucike`**, **`socralee`**, and **`cjz97`** for independently formalizing and verifying all eight tasks of route `single-n-polynomial-shifts` (`38,051` lines across `23` files), as well as **`SaladDay`**, **`zsc907`**, **`lokinko`**, and the contributors of `CentralSieveUpper` for the four upstream `goldbach-proofs` modules vendored here under the Apache License 2.0. See [`ATTRIBUTION.md`](ATTRIBUTION.md) for complete commit-level provenance.
