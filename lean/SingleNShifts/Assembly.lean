import Mathlib.Analysis.Complex.ExponentialBounds
import SingleNShifts.Core
import SingleNShifts.Interpolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SingleNShifts

/-- Explicit typed interface for the classical analytic inputs to Theorem 1 (`k = 2`, pure `L^{5/2}`).
These four fields correspond directly to the three upstream Goldbach community tasks:
- `L-goldbach-single-n-smooth-quadratic-poisson` (minor-arc bound + major-arc fast decay),
- `L-goldbach-single-n-gallagher-major-arc-grh` (Gallagher L² mean square on major arcs under GRH),
- `L-goldbach-single-n-major-main-and-sieve-l2` (major-arc main term floor + Selberg sieve + L² singular series). -/
structure Theorem1AnalyticInputs where
  W : ℝ → ℝ
  φ : ℝ → ℝ
  c_main : ℝ
  C_err : ℝ
  C_sieve : ℝ
  C_L2 : ℝ
  N₀ : ℕ
  hc_main : 0 < c_main
  hC_err : 0 < C_err
  hC_sieve : 0 < C_sieve
  hC_L2 : 0 < C_L2
  hN₀ : 16 ≤ N₀
  hφ_bounds : ∀ M : ℕ, ∀ m ∈ Finset.Icc 1 M, 0 ≤ φ ((m : ℝ) / (M : ℝ)) ∧ φ ((m : ℝ) / (M : ℝ)) ≤ 1
  hW_nonneg : ∀ x : ℝ, 0 ≤ W x
  /-- Combined circle-method decomposition at cutoff `R₀ = M L^{-1/2}` under GRH:
  weighted sum ≥ main term (`c_main * M * N`) minus minor-arc (`M N L / √R₀`) and
  Gallagher major-arc (`R₀^{3/2} N L² / M`) error bounds. -/
  circle_lower :
    DirichletGRH →
    ∀ N M : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let R₀ := (M : ℝ) * L ^ (-(1 : ℝ) / 2)
      ((4 * C_err / c_main) ^ 2 * L ^ ((5 : ℝ) / 2) ≤ (M : ℝ)) →
      2 * M ^ 2 ≤ N →
      c_main * ((M : ℝ) * (N : ℝ)) -
        C_err * ((M : ℝ) * (N : ℝ) * L / Real.sqrt R₀ + R₀ ^ ((3 : ℝ) / 2) * (N : ℝ) * L ^ 2 / (M : ℝ)) ≤
        Finset.sum (Finset.Icc 1 M) (fun m =>
          φ ((m : ℝ) / (M : ℝ)) * goldbachWeightedCount W N (N - 2 * m ^ 2))
  /-- Unconditional Selberg 2D upper-bound sieve + uniform singular-series L² moment. -/
  sieve_and_L2 :
    ∀ N M : ℕ, N₀ ≤ N → Even N → 1 ≤ M → 2 * M ^ 2 ≤ N →
      ∃ S : ℕ → ℝ,
        (∀ m ∈ Finset.Icc 1 M, goldbachWeightedCount W N (N - 2 * m ^ 2) ≤ C_sieve * (N : ℝ) * S m) ∧
        Finset.sum (Finset.Icc 1 M) (fun m => (S m) ^ 2) ≤ C_L2 * (M : ℝ)

lemma goldbachWeightedCount_nonneg {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x) (N v : ℕ) :
    0 ≤ goldbachWeightedCount W N v := by
  unfold goldbachWeightedCount
  apply Finset.sum_nonneg
  intro p _
  have hθ : ∀ n : ℕ, 0 ≤ thetaWeight n := by
    intro n
    unfold thetaWeight
    by_cases hp : Nat.Prime n
    · simp only [hp, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.one_lt.le
      exact Real.log_nonneg h1
    · simp [hp]
  exact mul_nonneg (mul_nonneg (hW _) (hθ p)) (mul_nonneg (hW _) (hθ (v - p)))

/-- Main Assembly for Theorem 1(1):
Given `DirichletGRH` and the typed analytic inputs `inp : Theorem1AnalyticInputs`,
for every sufficiently large even `N` and `M = ⌊C₀ (log N)^{5/2}⌋₊` with `2 M² ≤ N`,
at least a positive proportion `c₁ M` of integers `m ∈ [1, M]` satisfy `N = p₁ + p₂ + 2 m²`
(and in particular at least one such `m` exists). -/
theorem theorem1_quadratic_positive_proportion_and_existence
    (inp : Theorem1AnalyticInputs) (hGRH : DirichletGRH) :
    let C₀ : ℝ := (4 * inp.C_err / inp.c_main) ^ 2
    let c₁ : ℝ := (inp.c_main / 2) ^ 2 / (inp.C_sieve ^ 2 * inp.C_L2)
    0 < C₀ ∧ 0 < c₁ ∧
    ∀ N M : ℕ, inp.N₀ ≤ N → Even N →
      C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) ≤ (M : ℝ) →
      2 * M ^ 2 ≤ N →
      c₁ * (M : ℝ) ≤
        (((Finset.Icc 1 M).filter (fun m => 0 < goldbachWeightedCount inp.W N (N - 2 * m ^ 2))).card : ℝ) ∧
      ∃ m ∈ Finset.Icc 1 M, hasPowerShift N 2 m := by
  intro C₀ c₁
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have h1 : 0 < 4 * inp.C_err / inp.c_main := by
      exact div_pos (mul_pos (by norm_num) inp.hC_err) inp.hc_main
    exact sq_pos_of_pos h1
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have hnum : 0 < (inp.c_main / 2) ^ 2 := sq_pos_of_pos (half_pos inp.hc_main)
    have hden : 0 < inp.C_sieve ^ 2 * inp.C_L2 := mul_pos (sq_pos_of_pos inp.hC_sieve) inp.hC_L2
    exact div_pos hnum hden
  refine ⟨hC₀_pos, hc₁_pos, ?_⟩
  intro N M hN hEven hM_lb hfit
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) (le_trans inp.hN₀ hN)
    exact_mod_cast this
  have hL_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by
      have : 3 ≤ N := le_trans (by norm_num) (le_trans inp.hN₀ hN)
      exact_mod_cast this
    have hexp : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    exact (Real.lt_log_iff_exp_lt hN_pos).mpr hexp
  have hL_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hL_gt1
  have hM_posR : (0 : ℝ) < (M : ℝ) :=
    lt_of_lt_of_le (mul_pos hC₀_pos (Real.rpow_pos_of_pos hL_pos _)) hM_lb
  have hM_pos : 1 ≤ M := by
    have : 0 < M := Nat.cast_pos.mp hM_posR
    omega
  have hbal := circle_method_balance_k2 hN_pos hL_gt1 inp.hc_main inp.hC_err hM_lb
  have hcirc := inp.circle_lower hGRH N M hN hEven hM_lb hfit
  have hlower :
      (inp.c_main / 2) * ((M : ℝ) * (N : ℝ)) ≤
        Finset.sum (Finset.Icc 1 M) (fun m =>
          inp.φ ((m : ℝ) / (M : ℝ)) * goldbachWeightedCount inp.W N (N - 2 * m ^ 2)) := by
    linarith [hbal.2.2.2, hcirc]
  obtain ⟨S, hSelb, hL2⟩ := inp.sieve_and_L2 N M hN hEven hM_pos hfit
  have hprop := positive_proportion_from_cauchy_schwarz
    (Finset.Icc 1 M)
    (fun m => inp.φ ((m : ℝ) / (M : ℝ)))
    (fun m => goldbachWeightedCount inp.W N (N - 2 * m ^ 2))
    S
    hM_posR hN_pos (half_pos inp.hc_main) inp.hC_sieve inp.hC_L2
    (inp.hφ_bounds M)
    (fun m _ => goldbachWeightedCount_nonneg inp.hW_nonneg N (N - 2 * m ^ 2))
    hSelb
    hlower
    hL2
  have hfit_mem : ∀ m ∈ Finset.Icc 1 M, 2 * m ^ 2 ≤ N := by
    intro m hm
    have hmle : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hsq : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmle 2
    omega
  have hex := positive_proportion_imp_exists_power_shift hc₁_pos hM_posR hfit_mem hprop
  exact ⟨hprop, hex⟩

section ClassicalTheorem2
open scoped Classical

/-- Explicit typed interface for the analytic inputs to Theorem 2 (`k ≥ 3` almost-all prime `k`-th powers).
Corresponds directly to `L-goldbach-single-n-general-2s-energy-grh` plus the Waring/BDG `2s`-th moment bound. -/
structure Theorem2AnalyticInputs (k : ℕ) (s eps : ℝ) where
  hk : 3 ≤ k
  hs : 1 ≤ s
  heps_nonneg : 0 ≤ eps
  heps_lt : eps < (k : ℝ) / 2
  C_energy : ℝ
  C_waring : ℝ
  N₀ : ℕ
  hC_energy : 0 < C_energy
  hC_waring : 0 < C_waring
  hN₀ : 16 ≤ N₀
  /-- Combined Theorem 2 energy bound (from `general_2s_energy_bound_from_norms`) and
  Waring / Vaughan / Hua / BDG `2s`-th moment bound `E_s(D) ≤ C_waring * M^{2s - k + eps}`. -/
  energy_waring_bound :
    DirichletGRH →
    ∀ N M : ℕ, N₀ ≤ N → Even N → 2 ≤ M → 2 * M ^ k ≤ N →
      let Bad := ((Finset.Icc 1 M).filter Nat.Prime).filter
        (fun l => ¬hasPowerShift N k l)
      ((Bad.card : ℝ) ^ (2 * s)) ≤
        (C_energy * C_waring) * (Real.log (N : ℝ)) ^ (2 * s + 1) *
          (M : ℝ) ^ ((k : ℝ) / 2) * (M : ℝ) ^ (2 * s - (k : ℝ) + eps)

/-- Main Assembly for Theorem 2(2):
From `DirichletGRH` and `Theorem2AnalyticInputs k s eps`, whenever `M` satisfies the
explicit density condition `(C_tot * L^{2s+1}) / M^{k/2 - eps} ≤ (δ * (|P|/M))^{2s}`,
at most a `δ`-fraction of primes `l ≤ M` fail to satisfy `N = p₁ + p₂ + 2 l^k`. -/
theorem theorem2_prime_kth_power_exceptional_fraction
    {k : ℕ} {s eps : ℝ} (inp : Theorem2AnalyticInputs k s eps) (hGRH : DirichletGRH)
    {N M : ℕ} {δ : ℝ}
    (hN : inp.N₀ ≤ N) (hEven : Even N) (hM2 : 2 ≤ M) (hfit : 2 * M ^ k ≤ N)
    (hδ : 0 < δ)
    (hThresh :
      (inp.C_energy * inp.C_waring) * (Real.log (N : ℝ)) ^ (2 * s + 1) /
          (M : ℝ) ^ ((k : ℝ) / 2 - eps) ≤
        (δ * ((((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) / (M : ℝ))) ^ (2 * s)) :
    let P := (Finset.Icc 1 M).filter Nat.Prime
    let Bad := P.filter (fun l => ¬hasPowerShift N k l)
    (Bad.card : ℝ) ≤ δ * (P.card : ℝ) := by
  intro P Bad
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hM2)
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  have h2s_pos : 0 < 2 * s := by linarith [inp.hs]
  have hEn := inp.energy_waring_bound hGRH N M hN hEven hM2 hfit
  have hratio := almost_all_prime_power_ratio_bound (Nat.cast_nonneg Bad.card) hM1 hEn
  have hcomb :
      ((Bad.card : ℝ) / (M : ℝ)) ^ (2 * s) ≤
        (δ * ((P.card : ℝ) / (M : ℝ))) ^ (2 * s) :=
    le_trans hratio hThresh
  have h_le_ratio : (Bad.card : ℝ) / (M : ℝ) ≤ δ * ((P.card : ℝ) / (M : ℝ)) := by
    by_contra hgt
    push Not at hgt
    have hnonneg : 0 ≤ δ * ((P.card : ℝ) / (M : ℝ)) := by positivity
    have hstrict := Real.rpow_lt_rpow hnonneg hgt h2s_pos
    linarith
  have hmul := mul_le_mul_of_nonneg_right h_le_ratio (le_of_lt hMpos)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hL : (Bad.card : ℝ) / (M : ℝ) * (M : ℝ) = (Bad.card : ℝ) := div_mul_cancel₀ _ hMne
  have hR : δ * ((P.card : ℝ) / (M : ℝ)) * (M : ℝ) = δ * (P.card : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hMne]
  rw [hL, hR] at hmul
  exact hmul

end ClassicalTheorem2

end SingleNShifts
