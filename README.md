# Single-Even-$N$ Exception-Free Goldbach Polynomial Shifts under GRH

**Preprint, arXiv release bundle, and self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) formalization.**

This repository contains the manuscript *Single-Even-$N$ Exception-Free Goldbach Polynomial Shifts under GRH: Halving the Quadratic Exponent to $(\log N)^{5/2}$ and Unlocking All Prime $k$-th Powers* (`\author{Anon.}`) together with the **100% paper-wide** transitive Lean 4.36.0 dependency closure (`46` Lean files, `103,161` lines, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms) built directly over Mathlib `fc4f59e5`.

---

## Main Results & Exact Formalization Scope

Dirichlet GRH is passed purely as an explicit Mathlib `Prop` hypothesis (`∀ Q χ s, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`) — never declared as a global `axiom`. All kernel-verified theorems below are therefore unconditional Lean 4 logical implications whose axiom footprint is strictly a subset of `[propext, Classical.choice, Quot.sound]`.

| Paper Result | Statement Summary | Verification Status | Lean Theorem |
|---|---|---|---|
| **Theorem 1(1)** (positive proportion, $k=2$) | For every sufficiently large even $N$ (zero exceptions), a positive proportion ($\ge c_1 M$) of $1 \le m \le M = \lfloor C_0(\log N)^{5/2}\rfloor$ (zero $\log\log N$, zero $\varepsilon$) satisfy $N = p_1 + p_2 + 2m^2$. Halves the exponent `5 -> 5/2`. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh` |
| **Theorem 1(1)** (full asymptotic Eq. (1), $k=2$) | Across the entire range $(\log N)^2 \le M \le N^{1/4}$, $\sum \phi(m/M) R_W(N-2m^2) = c_W N \sum \phi(m/M)\mathfrak{S}(N-2m^2) + O(N(\log N)^{5/4}\sqrt{M})$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh` |
| **Theorem 1(2)** (positive proportion, $k=3, 4$) | For every $\varepsilon > 0$ and every sufficiently large even $N$, a positive proportion of $1 \le m \le \lfloor(\log N)^{\alpha_k+\varepsilon}\rfloor$ ($\alpha_3 = 4, \alpha_4 = 8$) satisfy $N = p_1 + p_2 + 2m^k$. | **End-to-End Lean 4 Verified** | `SingleNCubicShiftFourGrh` / `SingleNFourthPowerShiftEightGrh` |
| **Theorem 1(2)** (full asymptotic formulas, $k=3, 4$) | Full Hardy–Littlewood asymptotic formula $(1 + o(1))$ at $M = \lfloor(\log N)^{\alpha_k + \varepsilon}\rfloor$ for both $k=3$ and $k=4$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrh` |
| **Theorem 2(1)** (general $L^{2s}$ energy) | For every real $s \ge 1$, $|D|^{2s} \ll_s (\log X)^{2s+1}\sqrt{H}\, E_s(D)$ for missing Goldbach shifts $D \subset [-H,H]$ on admissible progressions $a + qk$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNGeneral2sEnergyGrh` |
| **Theorem 2(2)** (almost-every prime $k$-th power, $\forall k \ge 3$) | For every integer $k \ge 3$, every $\varepsilon,\delta > 0$, and every sufficiently large even $N$, at most $\delta\,\pi(M)$ primes $\ell \le M = \lfloor(\log N)^{\gamma_k + \varepsilon}\rfloor$ fail $N = p_1 + p_2 + 2\ell^k$, with $\gamma_3 = 6$, $\gamma_4 = 17/2$, $\gamma_k = 2(k+1)+2/k$ ($k \ge 5$). | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNPrimeKthPowerGrh` |
| **Theorem 3(1)** (prime-square $1/5$ barrier) | Major–minor Hölder interpolation beats the prime-square exponent `5` if and only if the minor-arc saving satisfies $\delta > 1/5$. | **End-to-End Lean 4 Verified** | `SingleNShifts.prime_square_minor_arc_fifth_barrier` |
| **Theorem 3(2)** (conditional prime-square bridge) | Global hybrid bound $(r(1+M^2|\eta|))^{-\theta} + M^{-\delta}$ ($\delta > 1/5$) implies positive proportion of primes $\ell \le (\log N)^{\max(1/\theta+1/2,\, 1/\delta)+\varepsilon}$ (reaching $5/2+\varepsilon$ at $\theta=\delta=1/2$). | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh` |
| **Theorem 1(1)** general quadratic polynomial $2P(m)$ | Both the full asymptotic formula and pure $C_0(\log N)^{5/2}$ positive proportion for any $P(m) = am^2+bm+c$ ($a \ge 1$). | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh` |
| **Theorem 2(2)** sharp $(\log\log N)$ factors at $k \in \{3, 4\}$ | Removes $+\varepsilon$ via Vaughan's 8th/16th moments: $M_3 = (\log N)^6(\log\log N)^{16/3}\omega(N)$ and $M_4 = (\log N)^{17/2}(\log\log N)^8\omega(N)$ with decay $O(\omega^{-3/16})$ and $O(\omega^{-1/8})$. | **End-to-End Lean 4 Verified** | `Conjectures.Goldbach.SingleNPrimeK3K4LoglogGrh` |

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
│   ├── Conjectures/Goldbach/               # 41 files: 36 route files + 5 upstream goldbach-proofs deps
│   ├── SingleNShifts/                      # 4 local core, interpolation, barrier & assembly modules
│   └── VerifyAll.lean                      # Imports all main theorems and runs #print axioms
├── tasks/
│   ├── single-n-polynomial-shifts.json     # Task specifications (6 core tasks, 6/6 proved)
│   ├── single-n-thm1-k3-k4.json            # Task specifications (k=3, k=4 Theorem 1(2), 2/2 proved)
│   ├── single-n-full-e2e-completion.json   # 5 companion tasks for 100% paper-wide E2E closure (5/5 proved)
│   └── verified-closure-manifest.json      # Exact SHA-256 & commit provenance for 13/13 proved tasks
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
- `0` forbidden TCB tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`) across all 46 `.lean` files;
- `0` unresolved or external non-Mathlib imports (complete self-contained closure over Mathlib `fc4f59e5`);
- Exact SHA-256 digest match for all 13 route entry files against `tasks/verified-closure-manifest.json`.

### 2. Full Lean 4.36.0 Kernel Build & Axiom Audit

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
lake build VerifyAll
```

*(On machines with 16–24 GB RAM, if parallel elaboration spikes memory on the 17,052-line upstream module `GmDirichletZeroCount.lean`, build it first with `lake build Conjectures.Goldbach.GmDirichletZeroCount` or set `Elab.async = false` in `lakefile.toml`.)*

### Local Kernel `#print axioms` Audit Log

Verified locally on Lean `v4.36.0` (Mathlib `fc4f59e5`, all 45 library modules + `VerifyAll.lean` compiled locally with exit code 0; 20/20 theorems strictly standard axioms):

```text
'Conjectures.Goldbach.SingleNSmoothQuadraticPoisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNGallagherMajorArcGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNMajorMainAndSieveL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNCubicShiftFourGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNGeneral2sEnergyGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNPrimeKthPowerGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNPrimeK3K4LoglogGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.prime_square_minor_arc_fifth_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.holder_norm_2s_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.general_2s_energy_bound_from_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.almost_all_prime_power_ratio_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.prime_power_threshold_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.theorem1_quadratic_positive_proportion_and_existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleNShifts.theorem2_prime_kth_power_exceptional_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Acknowledgments & License

We warmly thank the Goldbach collaborative formalization platform ([`www.goldbach.tech`](https://www.goldbach.tech) / [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)) and community contributors **`l1ssandra`**, **`laoshucike`**, **`socralee`**, **`cjz97`**, **`meishijin10086`**, **`minervaowl7`**, **`gulzar2000`**, and **`zhenzhudingzhen528-cpu`** for independently formalizing and verifying all thirteen tasks (`13/13`, 100% complete) of route `single-n-polynomial-shifts` (`71,571` lines across `36` files), as well as **`SaladDay`**, **`zsc907`**, **`lokinko`**, and the contributors of `CentralSieveUpper` and `GrhProgressionError` for the five upstream `goldbach-proofs` modules vendored here under the Apache License 2.0. See [`ATTRIBUTION.md`](ATTRIBUTION.md) for complete commit-level provenance.
