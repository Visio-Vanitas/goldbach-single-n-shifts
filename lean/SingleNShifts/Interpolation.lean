import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SingleNShifts

/-- Exact algebraic Hölder interpolation for `L^{2s/(2s-1)}` from `L^1` and `L^2`:
`‖V‖_{2s/(2s-1)} ≤ ‖V‖_1^{1 - 1/s} ‖V‖_2^{1/s}` implies
`‖V‖_{2s/(2s-1)}^{2s} ≤ ‖V‖_1^{2s - 2} ‖V‖_2^2`. -/
theorem holder_norm_2s_interpolation
    {s n1 n2 np : ℝ} (hs : 1 ≤ s) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hnp : 0 ≤ np)
    (hinterp : np ≤ n1 ^ (1 - 1 / s) * n2 ^ (1 / s)) :
    np ^ (2 * s) ≤ n1 ^ (2 * s - 2) * n2 ^ 2 := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h2s_nonneg : 0 ≤ 2 * s := by linarith
  calc
    np ^ (2 * s)
        ≤ (n1 ^ (1 - 1 / s) * n2 ^ (1 / s)) ^ (2 * s) :=
          Real.rpow_le_rpow hnp hinterp h2s_nonneg
    _ = (n1 ^ (1 - 1 / s)) ^ (2 * s) * (n2 ^ (1 / s)) ^ (2 * s) :=
          Real.mul_rpow (Real.rpow_nonneg hn1 _) (Real.rpow_nonneg hn2 _)
    _ = n1 ^ ((1 - 1 / s) * (2 * s)) * n2 ^ ((1 / s) * (2 * s)) := by
          rw [← Real.rpow_mul hn1, ← Real.rpow_mul hn2]
    _ = n1 ^ (2 * s - 2) * n2 ^ 2 := by
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have h1 : (1 - 1 / s) * (2 * s) = 2 * s - 2 := by field_simp [hs_ne]
          have h2 : (1 / s) * (2 * s) = 2 := by field_simp [hs_ne]
          rw [h1, h2, show (n2 ^ (2 : ℝ)) = n2 ^ 2 by norm_cast]

/-- Theorem 2 Engine: general `s ≥ 1` additive-energy bound
`D^{2s} ≤ C_s * L^{2s + 1} * √H * E_s(D)` from `L^1`/`L^2` bounds on `V`
and `L^{2s/(2s-1)}`–`L^{2s}` Hölder pairing. -/
theorem general_2s_energy_bound_from_norms
    {s D L H E n1 n2 np C₁ C₂ C₃ : ℝ}
    (hs : 1 ≤ s) (hD : 0 ≤ D) (hL : 0 < L) (hE : 0 ≤ E)
    (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hnp : 0 ≤ np)
    (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hV1 : n1 ≤ C₁ * L)
    (hV2 : n2 ^ 2 ≤ C₂ * Real.sqrt H * L ^ 3)
    (hinterp : np ≤ n1 ^ (1 - 1 / s) * n2 ^ (1 / s))
    (hpair : D ≤ C₃ * np * E ^ (1 / (2 * s))) :
    D ^ (2 * s) ≤
      (C₃ ^ (2 * s) * C₁ ^ (2 * s - 2) * C₂) * L ^ (2 * s + 1) * Real.sqrt H * E := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h2s_pos : 0 < 2 * s := by linarith
  have h2s2_nonneg : 0 ≤ 2 * s - 2 := by linarith
  have hnp2s : np ^ (2 * s) ≤ n1 ^ (2 * s - 2) * n2 ^ 2 :=
    holder_norm_2s_interpolation hs hn1 hn2 hnp hinterp
  have hE_pow : (E ^ (1 / (2 * s))) ^ (2 * s) = E := by
    rw [← Real.rpow_mul hE]
    have hne : 2 * s ≠ 0 := ne_of_gt h2s_pos
    have h1 : (1 / (2 * s)) * (2 * s) = 1 := by field_simp [hne]
    rw [h1, Real.rpow_one]
  have hn1_pow : n1 ^ (2 * s - 2) ≤ C₁ ^ (2 * s - 2) * L ^ (2 * s - 2) := by
    calc
      n1 ^ (2 * s - 2) ≤ (C₁ * L) ^ (2 * s - 2) :=
        Real.rpow_le_rpow hn1 hV1 h2s2_nonneg
      _ = C₁ ^ (2 * s - 2) * L ^ (2 * s - 2) :=
        Real.mul_rpow (le_of_lt hC₁) (le_of_lt hL)
  have hL_comb : L ^ (2 * s - 2) * L ^ 3 = L ^ (2 * s + 1) := by
    rw [show (L ^ 3 : ℝ) = L ^ (3 : ℝ) by norm_cast, ← Real.rpow_add hL]
    ring_nf
  calc
    D ^ (2 * s)
        ≤ (C₃ * np * E ^ (1 / (2 * s))) ^ (2 * s) :=
          Real.rpow_le_rpow hD hpair (le_of_lt h2s_pos)
    _ = (C₃ * np) ^ (2 * s) * (E ^ (1 / (2 * s))) ^ (2 * s) :=
          Real.mul_rpow (mul_nonneg (le_of_lt hC₃) hnp) (Real.rpow_nonneg hE _)
    _ = C₃ ^ (2 * s) * np ^ (2 * s) * E := by
          rw [Real.mul_rpow (le_of_lt hC₃) hnp, hE_pow]
    _ ≤ C₃ ^ (2 * s) * (n1 ^ (2 * s - 2) * n2 ^ 2) * E := by
          have h1 : C₃ ^ (2 * s) * np ^ (2 * s) ≤ C₃ ^ (2 * s) * (n1 ^ (2 * s - 2) * n2 ^ 2) :=
            mul_le_mul_of_nonneg_left hnp2s (Real.rpow_nonneg (le_of_lt hC₃) _)
          exact mul_le_mul_of_nonneg_right h1 hE
    _ ≤ C₃ ^ (2 * s) * ((C₁ ^ (2 * s - 2) * L ^ (2 * s - 2)) * (C₂ * Real.sqrt H * L ^ 3)) * E := by
          have hprod :
              n1 ^ (2 * s - 2) * n2 ^ 2 ≤
                (C₁ ^ (2 * s - 2) * L ^ (2 * s - 2)) * (C₂ * Real.sqrt H * L ^ 3) :=
            mul_le_mul hn1_pow hV2 (sq_nonneg n2) (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (le_of_lt hC₃) (2 * s))
          exact mul_le_mul_of_nonneg_right h1 hE
    _ = (C₃ ^ (2 * s) * C₁ ^ (2 * s - 2) * C₂) * (L ^ (2 * s - 2) * L ^ 3) * Real.sqrt H * E := by
          ring
    _ = (C₃ ^ (2 * s) * C₁ ^ (2 * s - 2) * C₂) * L ^ (2 * s + 1) * Real.sqrt H * E := by
          rw [hL_comb]

/-- Normalized density decay bound from Theorem 2 combined with a Waring/BDG `2s`-th moment
bound `E_s ≤ C_E * M^{2s - k + eps}`:
`(D / M)^{2s} ≤ C_tot * L^{2s + 1} / M^{k/2 - eps}`. -/
theorem almost_all_prime_power_ratio_bound
    {s D L M C_tot eps : ℝ} {k : ℕ}
    (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hEnergy : D ^ (2 * s) ≤ C_tot * L ^ (2 * s + 1) * M ^ ((k : ℝ) / 2) * M ^ (2 * s - (k : ℝ) + eps)) :
    (D / M) ^ (2 * s) ≤ C_tot * L ^ (2 * s + 1) / M ^ ((k : ℝ) / 2 - eps) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hM2s : 0 < M ^ (2 * s) := Real.rpow_pos_of_pos hMpos _
  rw [Real.div_rpow hD (le_of_lt hMpos)]
  have hM_comb :
      M ^ ((k : ℝ) / 2) * M ^ (2 * s - (k : ℝ) + eps) / M ^ (2 * s) =
        1 / M ^ ((k : ℝ) / 2 - eps) := by
    rw [← Real.rpow_add hMpos, ← Real.rpow_sub hMpos, one_div, ← Real.rpow_neg (le_of_lt hMpos)]
    congr 1
    ring
  calc
    D ^ (2 * s) / M ^ (2 * s)
        ≤ (C_tot * L ^ (2 * s + 1) * M ^ ((k : ℝ) / 2) * M ^ (2 * s - (k : ℝ) + eps)) /
            M ^ (2 * s) :=
          div_le_div_of_nonneg_right hEnergy (le_of_lt hM2s)
    _ = C_tot * L ^ (2 * s + 1) *
          (M ^ ((k : ℝ) / 2) * M ^ (2 * s - (k : ℝ) + eps) / M ^ (2 * s)) := by ring
    _ = C_tot * L ^ (2 * s + 1) * (1 / M ^ ((k : ℝ) / 2 - eps)) := by rw [hM_comb]
    _ = C_tot * L ^ (2 * s + 1) / M ^ ((k : ℝ) / 2 - eps) := by ring

/-- Exact exponent identities for Theorem 2:
- `k = 3, s = 4` (Vaughan 8th moment): `(2s + 1) / (k / 2) = 6`,
- `k = 4, s = 8` (Hua/Vaughan 16th moment): `(2s + 1) / (k / 2) = 17 / 2`,
- General `k ≥ 1, s = k(k+1)/2` (BDG/Wooley): `(2s + 1) / (k / 2) = 2(k + 1) + 2/k`. -/
theorem prime_power_threshold_exponents (k : ℕ) (hk : 0 < k) :
    ((2 * (4 : ℝ) + 1) / ((3 : ℝ) / 2) = 6) ∧
    ((2 * (8 : ℝ) + 1) / ((4 : ℝ) / 2) = 17 / 2) ∧
    ((2 * (((k : ℝ) * ((k : ℝ) + 1)) / 2) + 1) / ((k : ℝ) / 2) =
      2 * ((k : ℝ) + 1) + 2 / (k : ℝ)) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  refine ⟨by norm_num, by norm_num, ?_⟩
  field_simp [hkR]

/-- Red-Team LP Barrier Theorem:
interpolating `L^4` (`M^2 (log M)^2`) and `L^∞` (`M^{1-δ}`) on minor arcs via `t = 1/q ∈ [0, 1/4]`
beats `hexagon:2611.01316v1`'s prime-square exponent `5` if and only if `δ > 1/5`. -/
theorem prime_square_minor_arc_fifth_barrier
    {δ : ℝ} (hδ0 : 0 < δ) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 4 ∧ (1 + t) / (δ + (1 / 2 - 4 * δ) * t) < 5) ↔
      (1 / 5 : ℝ) < δ := by
  constructor
  · rintro ⟨t, ht0, ht4, hlt⟩
    have hden_pos : 0 < δ + (1 / 2 - 4 * δ) * t := by
      have : δ + (1 / 2 - 4 * δ) * t = δ * (1 - 4 * t) + (1 / 2) * t := by ring
      rw [this]
      by_cases ht_eq : t = 0
      · subst ht_eq; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have h1 : 0 ≤ δ * (1 - 4 * t) := mul_nonneg (le_of_lt hδ0) (by linarith)
        linarith
    have hmul := (div_lt_iff₀ hden_pos).mp hlt
    have hfac : (1 - 4 * t) * (1 - 5 * δ) < 0 := by linarith
    have h14 : 0 ≤ 1 - 4 * t := by linarith
    by_contra hle
    push Not at hle
    have h15 : 0 ≤ 1 - 5 * δ := by linarith
    have hprod : 0 ≤ (1 - 4 * t) * (1 - 5 * δ) := mul_nonneg h14 h15
    linarith
  · intro hgt
    refine ⟨0, le_refl 0, by norm_num, ?_⟩
    simp only [add_zero, mul_zero]
    rw [div_lt_iff₀ hδ0]
    linarith

end SingleNShifts
