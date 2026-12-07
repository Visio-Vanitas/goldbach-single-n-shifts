import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SingleNShifts

/-- The Generalized Riemann Hypothesis for all Dirichlet L-functions (pure Mathlib Prop). -/
def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Standard additive character `e(t) = exp(2πi t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- A natural number is a binary Goldbach sum of two primes. -/
def isGoldbachSum (n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ n = p₁ + p₂

/-- An even integer `N` admits a shifted binary Goldbach representation `N = p₁ + p₂ + 2 m^k`. -/
def hasPowerShift (N k m : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ k

/-- Prime logarithmic weight `ϑ(n) = log n` for prime `n`, `0` otherwise. -/
noncomputable def thetaWeight (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

/-- Smoothly weighted binary Goldbach representation count `R_W(v)` at scale `N`. -/
noncomputable def goldbachWeightedCount (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  Finset.sum (Finset.range (v + 1)) fun p =>
    (W ((p : ℝ) / (N : ℝ)) * thetaWeight p) *
      (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * thetaWeight (v - p))

lemma thetaWeight_ne_zero_imp_prime {n : ℕ} (h : thetaWeight n ≠ 0) : Nat.Prime n := by
  unfold thetaWeight at h
  by_contra hp
  simp [hp] at h

/-- Any nonzero weighted Goldbach count witnesses a genuine prime pair `v = p₁ + p₂`. -/
theorem goldbachWeightedCount_ne_zero_imp_isGoldbachSum
    {W : ℝ → ℝ} {N v : ℕ} (h : goldbachWeightedCount W N v ≠ 0) :
    isGoldbachSum v := by
  unfold goldbachWeightedCount at h
  obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp_le : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
  have h1 : thetaWeight p ≠ 0 := by
    intro h0
    apply hp_ne
    simp [h0]
  have h2 : thetaWeight (v - p) ≠ 0 := by
    intro h0
    apply hp_ne
    simp [h0]
  refine ⟨p, v - p, thetaWeight_ne_zero_imp_prime h1, thetaWeight_ne_zero_imp_prime h2, ?_⟩
  omega

/-- Exact error-balancing algebra for Theorem 1 (`k = 2`):
choosing `R₀ = M L^{-1/2}` equalizes the minor-arc error `M N L / √R₀` and
the Gallagher major-arc error `R₀^{3/2} N L² / M` at `N L^{5/4} √M`,
which is at most `(c_main / 2) M N` as soon as `M ≥ (4 C_err / c_main)² L^{5/2}`. -/
theorem circle_method_balance_k2
    {N M L c_main C_err : ℝ}
    (hN : 0 < N) (hL : 1 < L) (hc : 0 < c_main) (hC : 0 < C_err)
    (hM : (4 * C_err / c_main) ^ 2 * L ^ ((5 : ℝ) / 2) ≤ M) :
    let R₀ : ℝ := M * L ^ (-(1 : ℝ) / 2)
    0 < R₀ ∧
    M * N * L / Real.sqrt R₀ = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M ∧
    R₀ ^ ((3 : ℝ) / 2) * N * L ^ 2 / M = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M ∧
    C_err * (M * N * L / Real.sqrt R₀ + R₀ ^ ((3 : ℝ) / 2) * N * L ^ 2 / M) ≤
      (c_main / 2) * (M * N) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hMpos : 0 < M := by
    have h1 : 0 < (4 * C_err / c_main) ^ 2 := by positivity
    have h2 : 0 < L ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hLpos _
    exact lt_of_lt_of_le (mul_pos h1 h2) hM
  intro R₀
  have hR₀_pos : 0 < R₀ := mul_pos hMpos (Real.rpow_pos_of_pos hLpos _)
  have h_sqrt_R₀ : Real.sqrt R₀ = Real.sqrt M * L ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    dsimp only [R₀]
    rw [Real.mul_rpow (le_of_lt hMpos) (le_of_lt (Real.rpow_pos_of_pos hLpos _)),
      ← Real.rpow_mul (le_of_lt hLpos)]
    norm_num
  have h_minor : M * N * L / Real.sqrt R₀ = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M := by
    rw [h_sqrt_R₀]
    have hMs : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hLq : L ^ (-(1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    have hMsq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (le_of_lt hMpos)).symm
    have hL54 : L / L ^ (-(1 : ℝ) / 4) = L ^ ((5 : ℝ) / 4) := by
      rw [div_eq_iff hLq, ← Real.rpow_add hLpos]
      norm_num
    calc
      M * N * L / (Real.sqrt M * L ^ (-(1 : ℝ) / 4))
          = (Real.sqrt M * Real.sqrt M) * N * L / (Real.sqrt M * L ^ (-(1 : ℝ) / 4)) := by
            rw [← hMsq]
      _ = N * (L / L ^ (-(1 : ℝ) / 4)) * Real.sqrt M := by
            field_simp [hMs, hLq]
      _ = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M := by rw [hL54]
  have h_major : R₀ ^ ((3 : ℝ) / 2) * N * L ^ 2 / M = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M := by
    have hR32 : R₀ ^ ((3 : ℝ) / 2) = M ^ ((3 : ℝ) / 2) * L ^ (-(3 : ℝ) / 4) := by
      dsimp only [R₀]
      rw [Real.mul_rpow (le_of_lt hMpos) (le_of_lt (Real.rpow_pos_of_pos hLpos _)),
        ← Real.rpow_mul (le_of_lt hLpos)]
      norm_num
    have hM32 : M ^ ((3 : ℝ) / 2) / M = Real.sqrt M := by
      rw [Real.sqrt_eq_rpow, div_eq_iff (ne_of_gt hMpos), ← Real.rpow_add_one (ne_of_gt hMpos)]
      norm_num
    have hL54 : L ^ (-(3 : ℝ) / 4) * L ^ 2 = L ^ ((5 : ℝ) / 4) := by
      rw [show (L ^ 2 : ℝ) = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hLpos]
      norm_num
    rw [hR32]
    calc
      M ^ ((3 : ℝ) / 2) * L ^ (-(3 : ℝ) / 4) * N * L ^ 2 / M
          = N * (L ^ (-(3 : ℝ) / 4) * L ^ 2) * (M ^ ((3 : ℝ) / 2) / M) := by ring
      _ = N * L ^ ((5 : ℝ) / 4) * Real.sqrt M := by rw [hL54, hM32]
  have h_bound :
      C_err * (M * N * L / Real.sqrt R₀ + R₀ ^ ((3 : ℝ) / 2) * N * L ^ 2 / M) ≤
        (c_main / 2) * (M * N) := by
    rw [h_minor, h_major]
    have h_ratio_sq : (4 * C_err / c_main) * L ^ ((5 : ℝ) / 4) ≤ Real.sqrt M := by
      have hnonneg : 0 ≤ (4 * C_err / c_main) * L ^ ((5 : ℝ) / 4) := by positivity
      rw [← Real.sqrt_sq hnonneg]
      apply Real.sqrt_le_sqrt
      have hsq : ((4 * C_err / c_main) * L ^ ((5 : ℝ) / 4)) ^ 2 =
          (4 * C_err / c_main) ^ 2 * L ^ ((5 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ ((5 : ℝ) / 4)) 2, ← Real.rpow_mul (le_of_lt hLpos)]
        norm_num
      rw [hsq]
      exact hM
    have h_step : 2 * C_err * L ^ ((5 : ℝ) / 4) ≤ (c_main / 2) * Real.sqrt M := by
      have h1 : (4 * C_err / c_main) * L ^ ((5 : ℝ) / 4) * (c_main / 2) ≤
          Real.sqrt M * (c_main / 2) := by
        exact mul_le_mul_of_nonneg_right h_ratio_sq (by positivity)
      have h2 : (4 * C_err / c_main) * L ^ ((5 : ℝ) / 4) * (c_main / 2) =
          2 * C_err * L ^ ((5 : ℝ) / 4) := by
        field_simp [ne_of_gt hc]
        ring
      linarith
    have h_mul :
        (2 * C_err * L ^ ((5 : ℝ) / 4)) * (N * Real.sqrt M) ≤
          ((c_main / 2) * Real.sqrt M) * (N * Real.sqrt M) := by
      exact mul_le_mul_of_nonneg_right h_step (by positivity)
    have hMsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hMpos)
    calc
      C_err * (N * L ^ ((5 : ℝ) / 4) * Real.sqrt M + N * L ^ ((5 : ℝ) / 4) * Real.sqrt M)
          = (2 * C_err * L ^ ((5 : ℝ) / 4)) * (N * Real.sqrt M) := by ring
      _ ≤ ((c_main / 2) * Real.sqrt M) * (N * Real.sqrt M) := h_mul
      _ = (c_main / 2) * ((Real.sqrt M * Real.sqrt M) * N) := by ring
      _ = (c_main / 2) * (M * N) := by rw [hMsq]
  exact ⟨hR₀_pos, h_minor, h_major, h_bound⟩

/-- Positive proportion of valid shifts via Selberg upper-bound sieve,
uniform singular-series second moment, and Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`). -/
theorem positive_proportion_from_cauchy_schwarz
    (I : Finset ℕ) (φ R S : ℕ → ℝ) {M N c₀ C₁ C₂ : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hφ : ∀ m ∈ I, 0 ≤ φ m ∧ φ m ≤ 1)
    (hR_nonneg : ∀ m ∈ I, 0 ≤ R m)
    (hSelberg : ∀ m ∈ I, R m ≤ C₁ * N * S m)
    (hLower : c₀ * (M * N) ≤ Finset.sum I (fun m => φ m * R m))
    (hL2 : Finset.sum I (fun m => (S m) ^ 2) ≤ C₂ * M) :
    let G := I.filter (fun m => 0 < R m)
    (c₀ ^ 2 / (C₁ ^ 2 * C₂)) * M ≤ (G.card : ℝ) := by
  classical
  intro G
  have h_sum_le :
      Finset.sum I (fun m => φ m * R m) ≤ C₁ * N * Finset.sum G (fun m => S m) := by
    calc
      Finset.sum I (fun m => φ m * R m)
          = Finset.sum G (fun m => φ m * R m) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ I)
            intro m hm hnot
            simp only [Finset.mem_filter, not_and, not_lt] at hnot
            have hRm0 : R m = 0 := le_antisymm (hnot hm) (hR_nonneg m hm)
            simp [hRm0]
      _ ≤ Finset.sum G (fun m => C₁ * N * S m) := by
            apply Finset.sum_le_sum
            intro m hm
            have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
            have hφm := hφ m hmI
            calc
              φ m * R m ≤ 1 * R m := mul_le_mul_of_nonneg_right hφm.2 (hR_nonneg m hmI)
              _ = R m := one_mul _
              _ ≤ C₁ * N * S m := hSelberg m hmI
      _ = C₁ * N * Finset.sum G (fun m => S m) := by rw [← Finset.mul_sum]
  have h_lower_S : (c₀ / C₁) * M ≤ Finset.sum G (fun m => S m) := by
    have h1 : c₀ * (M * N) ≤ C₁ * N * Finset.sum G (fun m => S m) := le_trans hLower h_sum_le
    have h2 : (c₀ * M) * N ≤ (C₁ * Finset.sum G (fun m => S m)) * N := by linarith
    have h3 : c₀ * M ≤ C₁ * Finset.sum G (fun m => S m) := le_of_mul_le_mul_right h2 hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hC₁]
    linarith
  have h_cs : (Finset.sum G (fun m => S m)) ^ 2 ≤
      (G.card : ℝ) * Finset.sum G (fun m => (S m) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have h_sub_L2 : Finset.sum G (fun m => (S m) ^ 2) ≤ C₂ * M := by
    calc
      Finset.sum G (fun m => (S m) ^ 2)
          ≤ Finset.sum I (fun m => (S m) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I)
            intro m _ _
            exact sq_nonneg (S m)
      _ ≤ C₂ * M := hL2
  have h_sq_lower : ((c₀ / C₁) * M) ^ 2 ≤ (G.card : ℝ) * (C₂ * M) := by
    have hnonneg : 0 ≤ (c₀ / C₁) * M := by positivity
    calc
      ((c₀ / C₁) * M) ^ 2 ≤ (Finset.sum G (fun m => S m)) ^ 2 :=
        pow_le_pow_left₀ hnonneg h_lower_S 2
      _ ≤ (G.card : ℝ) * Finset.sum G (fun m => (S m) ^ 2) := h_cs
      _ ≤ (G.card : ℝ) * (C₂ * M) :=
        mul_le_mul_of_nonneg_left h_sub_L2 (Nat.cast_nonneg _)
  have hDenPos : 0 < C₁ ^ 2 * C₂ := by positivity
  have h_step : (c₀ ^ 2 / (C₁ ^ 2 * C₂)) * M * (C₂ * M) ≤ (G.card : ℝ) * (C₂ * M) := by
    have heq : (c₀ ^ 2 / (C₁ ^ 2 * C₂)) * M * (C₂ * M) = ((c₀ / C₁) * M) ^ 2 := by
      field_simp [ne_of_gt hC₁, ne_of_gt hC₂]
    rw [heq]
    exact h_sq_lower
  exact le_of_mul_le_mul_right h_step (mul_pos hC₂ hM)

/-- Positive cardinality of valid shifts directly implies existence of `N = p₁ + p₂ + 2 m^k`. -/
theorem positive_proportion_imp_exists_power_shift
    {W : ℝ → ℝ} {I : Finset ℕ} {N k : ℕ} {c M : ℝ}
    (hc : 0 < c) (hM : 0 < M)
    (hfit : ∀ m ∈ I, 2 * m ^ k ≤ N)
    (hcard : c * M ≤ ((I.filter (fun m => 0 < goldbachWeightedCount W N (N - 2 * m ^ k))).card : ℝ)) :
    ∃ m ∈ I, hasPowerShift N k m := by
  have hpos : 0 < ((I.filter (fun m => 0 < goldbachWeightedCount W N (N - 2 * m ^ k))).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hc hM) hcard
  have hcard_pos : 0 < (I.filter (fun m => 0 < goldbachWeightedCount W N (N - 2 * m ^ k))).card :=
    Nat.cast_pos.mp hpos
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard_pos
  have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
  have hRpos : 0 < goldbachWeightedCount W N (N - 2 * m ^ k) := (Finset.mem_filter.mp hm).2
  obtain ⟨p₁, p₂, hp₁, hp₂, hsum⟩ :=
    goldbachWeightedCount_ne_zero_imp_isGoldbachSum (ne_of_gt hRpos)
  refine ⟨m, hmI, p₁, p₂, hp₁, hp₂, ?_⟩
  have hle := hfit m hmI
  omega

/-- Exact finite-Fourier orthogonality identity underlying the `c`-averaged `K_f` bound:
`∑_{c=0}^{r-1} ‖∑_{i=0}^{T-1} a_i e(ci/r)‖² = r ∑_{b=0}^{r-1} ‖∑_{i ≡ b (mod r)} a_i‖²`. -/
theorem c_averaged_orthogonality_identity
    (r T : ℕ) (hr : 0 < r) (a : ℕ → ℂ) :
    (Finset.sum (Finset.range r) fun c =>
      ‖Finset.sum (Finset.range T) (fun i => a i * ePhase ((c : ℝ) * (i : ℝ) / (r : ℝ)))‖ ^ 2) =
    (r : ℝ) * Finset.sum (Finset.range r) (fun b =>
      ‖Finset.sum ((Finset.range T).filter (fun i => i % r = b)) a‖ ^ 2) := by
  -- Prove the complex version using `‖z‖^2 = (z * conj z).re` and root-of-unity orthogonality
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  have h_orth : ∀ i j : ℕ,
      (Finset.sum (Finset.range r) fun c =>
        ePhase ((c : ℝ) * (i : ℝ) / (r : ℝ)) * starRingEnd ℂ (ePhase ((c : ℝ) * (j : ℝ) / (r : ℝ)))) =
      if i % r = j % r then (r : ℂ) else 0 := by
    intro i j
    set ζ : ℂ := ePhase (((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ))
    have hterm : ∀ c : ℕ,
        ePhase ((c : ℝ) * (i : ℝ) / (r : ℝ)) *
          starRingEnd ℂ (ePhase ((c : ℝ) * (j : ℝ) / (r : ℝ))) = ζ ^ c := by
      intro c
      unfold ζ ePhase
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    by_cases hmod : i % r = j % r
    · simp only [hmod, ↓reduceIte]
      have hζ1 : ζ = 1 := by
        have hdvd : (r : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
          have hmodZ : (i : ℤ) % (r : ℤ) = (j : ℤ) % (r : ℤ) := by exact_mod_cast hmod
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
        obtain ⟨k, hk⟩ := hdvd
        unfold ζ ePhase
        have harg : (((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ)) = (k : ℝ) := by
          have hkR : ((i : ℤ) - (j : ℤ) : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [hkR]
          have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
          field_simp [hrR]
        rw [harg]
        simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I k
      simp [hζ1]
    · simp only [hmod, ↓reduceIte]
      have hζr : ζ ^ r = 1 := by
        unfold ζ ePhase
        rw [← Complex.exp_nat_mul]
        have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
        have harg : ((r : ℕ) : ℂ) * ((((2 * Real.pi * ((((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ))) : ℝ) : ℂ)) * Complex.I) =
            (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hrC]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((i : ℤ) - (j : ℤ))
      have hζne1 : ζ ≠ 1 := by
        intro h1
        unfold ζ ePhase at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have h_eq : (((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ) : ℂ) = (k : ℂ) := by
          have hk' : ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ) : ℂ) =
              ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) := by
            push_cast at hk ⊢
            linear_combination hk
          have hfac : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 := by
            push_cast
            exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          exact mul_left_cancel₀ hfac hk'
        have h_eqR : ((i : ℤ) - (j : ℤ) : ℝ) / (r : ℝ) = (k : ℝ) := by exact_mod_cast h_eq
        have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
        have h_mulR : ((i : ℤ) - (j : ℤ) : ℝ) = (r : ℝ) * (k : ℝ) := by
          rw [mul_comm]
          exact (div_eq_iff hrR).mp h_eqR
        have h_mulZ : (i : ℤ) - (j : ℤ) = (r : ℤ) * k := by exact_mod_cast h_mulR
        have hmodZ : (i : ℤ) % (r : ℤ) = (j : ℤ) % (r : ℤ) := by
          have hdvd : (r : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := ⟨k, h_mulZ⟩
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        exact hmod (by exact_mod_cast hmodZ)
      have hgeom := geom_sum_mul ζ r
      rw [hζr, sub_self] at hgeom
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hζne1) hgeom
  -- Lift both sides to `ℂ` via `(‖z‖^2 : ℂ) = z * conj z`
  suffices hC :
      (Finset.sum (Finset.range r) fun c =>
        ((‖Finset.sum (Finset.range T) (fun i => a i * ePhase ((c : ℝ) * (i : ℝ) / (r : ℝ)))‖ ^ 2 : ℝ) : ℂ)) =
      (r : ℂ) * Finset.sum (Finset.range r) (fun b =>
        ((‖Finset.sum ((Finset.range T).filter (fun i => i % r = b)) a‖ ^ 2 : ℝ) : ℂ)) by
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    exact hre
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
  simp_rw [hnormSq]
  -- Expand LHS
  have hLHS :
      (Finset.sum (Finset.range r) fun c =>
        (Finset.sum (Finset.range T) fun i => a i * ePhase ((c : ℝ) * (i : ℝ) / (r : ℝ))) *
          starRingEnd ℂ (Finset.sum (Finset.range T) fun j => a j * ePhase ((c : ℝ) * (j : ℝ) / (r : ℝ)))) =
      Finset.sum (Finset.range T) (fun i => Finset.sum (Finset.range T) (fun j =>
        a i * starRingEnd ℂ (a j) * (if i % r = j % r then (r : ℂ) else 0))) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h_orth i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  -- Expand RHS
  have hRHS :
      (r : ℂ) * Finset.sum (Finset.range r) (fun b =>
        (Finset.sum ((Finset.range T).filter (fun i => i % r = b)) a) *
          starRingEnd ℂ (Finset.sum ((Finset.range T).filter (fun j => j % r = b)) a)) =
      Finset.sum (Finset.range T) (fun i => Finset.sum (Finset.range T) (fun j =>
        a i * starRingEnd ℂ (a j) * (if i % r = j % r then (r : ℂ) else 0))) := by
    have hstep1 : ∀ b : ℕ,
        (Finset.sum ((Finset.range T).filter (fun i => i % r = b)) a) *
          starRingEnd ℂ (Finset.sum ((Finset.range T).filter (fun j => j % r = b)) a) =
        Finset.sum (Finset.range T) (fun i => Finset.sum (Finset.range T) (fun j =>
          if i % r = b ∧ j % r = b then a i * starRingEnd ℂ (a j) else 0)) := by
      intro b
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i % r = b
      · simp only [hi, true_and, ↓reduceIte]
      · simp [hi]
    simp_rw [hstep1]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have him : i % r ∈ Finset.range r := Finset.mem_range.mpr (Nat.mod_lt i hr)
    calc
      Finset.sum (Finset.range r) (fun b =>
          (r : ℂ) * (if i % r = b ∧ j % r = b then a i * starRingEnd ℂ (a j) else 0))
          = Finset.sum (Finset.range r) (fun b =>
              if b = i % r then (if j % r = b then (r : ℂ) * (a i * starRingEnd ℂ (a j)) else 0) else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h1 : b = i % r
            · subst h1
              by_cases h2 : j % r = i % r <;> simp [h2]
            · have h1' : i % r ≠ b := Ne.symm h1
              simp [h1, h1']
      _ = if j % r = i % r then (r : ℂ) * (a i * starRingEnd ℂ (a j)) else 0 := by
            rw [Finset.sum_ite_eq' (Finset.range r) (i % r)]
            simp [him]
      _ = a i * starRingEnd ℂ (a j) * (if i % r = j % r then (r : ℂ) else 0) := by
            by_cases h : i % r = j % r <;> simp [h, eq_comm, mul_comm, mul_left_comm]
  rw [hLHS, hRHS]

end SingleNShifts
