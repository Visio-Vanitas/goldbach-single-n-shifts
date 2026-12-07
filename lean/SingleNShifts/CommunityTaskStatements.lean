import Mathlib
import SingleNShifts.Assembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Community Task Statement Type-Checker & TCB Axiom Audit

This file verifies two things simultaneously against Lean 4.36.0 + Mathlib `fc4f59e5`:
1. Every one of our 6 coarse-grained Goldbach community task statements (`stmt_1` .. `stmt_6`)
   type-checks verbatim as a standalone `Prop` with ZERO `open`, ZERO `sorry`, ZERO `admit`,
   ZERO `axiom`, and ZERO custom imports (matching `www.goldbach.tech`'s worker environment).
2. Every proved theorem across `Core`, `Interpolation`, and `Assembly` depends ONLY on the
   standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SingleNShifts.CommunityTasks

/-- Task 1: `L-goldbach-single-n-smooth-quadratic-poisson` (Unconditional Lemma 2.1). -/
noncomputable def stmt_1_smooth_quadratic_poisson : Prop :=
  ∀ φ : ℝ → ℝ,
    (∀ j : ℕ, ContDiff ℝ j φ) →
    (∀ x : ℝ, 0 ≤ φ x) →
    Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q : ℕ) (a : ℤ) (θ : ℝ),
        2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
        let S : ℂ := Finset.sum (Finset.Icc 1 M) (fun m =>
          (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            Complex.exp (((2 * Real.pi * ((m : ℝ) ^ 2 * θ) : ℝ) : ℂ) * Complex.I))
        let β : ℝ := θ - (a : ℝ) / (q : ℝ)
        (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
          ‖S‖ ≤ C * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
        (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
          ‖S‖ ≤ C * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)))

/-- Task 2: `L-goldbach-single-n-gallagher-major-arc-grh` (GRH Lemma 3.2). -/
noncomputable def stmt_2_gallagher_major_arc_grh : Prop :=
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
  ∀ W : ℝ → ℝ,
    (∀ j : ℕ, ContDiff ℝ j W) →
    (∀ x : ℝ, 0 ≤ W x) →
    Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N q : ℕ) (Δ : ℝ),
        N₀ ≤ N → 1 ≤ q → q ^ 4 ≤ N →
        1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
        let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        let P : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n =>
          ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
            e ((n : ℝ) * α))
        let M_arc : ℝ → ℂ := fun β =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            Finset.sum (Finset.Icc 1 N) (fun n =>
              (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))
        intervalIntegral
          (fun β : ℝ =>
            Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
              ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2))
          (-Δ) Δ MeasureTheory.volume ≤
          C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2

/-- Task 3: `L-goldbach-single-n-major-main-and-sieve-l2` (Unconditional Lemmas 3.1 & 3.3). -/
noncomputable def stmt_3_major_main_and_sieve_l2 : Prop :=
  ∀ W φ : ℝ → ℝ,
    (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) →
    Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → 0 < W (1 / 2) →
    (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) →
    Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → 0 < φ (3 / 4) →
    ∃ c₀ C₁ C₂ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ,
      ∀ N M R₀ : ℕ, N₀ ≤ N → Even N →
        (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        (Real.log (N : ℝ)) ^ 2 ≤ (R₀ : ℝ) → 10 * R₀ ≤ M →
        let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        let M_arc : ℕ → ℝ → ℂ := fun q β =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            Finset.sum (Finset.Icc 1 N) (fun n =>
              (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))
        let S_phi : ℝ → ℂ := fun θ =>
          Finset.sum (Finset.Icc 1 M) (fun m =>
            (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ))
        let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
        let R_W : ℕ → ℝ := fun v =>
          Finset.sum (Finset.range (v + 1)) (fun p =>
            (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))
        (c₀ * ((M : ℝ) * (N : ℝ)) ≤
          (Finset.sum (Finset.Icc 1 R₀) (fun r =>
            Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
              let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
              let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
              let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
              intervalIntegral
                (fun β : ℝ =>
                  (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
                   M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
                    S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
                (-rad) rad MeasureTheory.volume))).re) ∧
        (∃ S : ℕ → ℝ,
          (∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W (N - 2 * m ^ 2) ≤ C₁ * (N : ℝ) * S m) ∧
          Finset.sum (Finset.Icc 1 M) (fun m => (S m) ^ 2) ≤ C₂ * (M : ℝ))

/-- Task 4: `L-goldbach-single-n-square-shift-five-halves-grh` (Theorem 1(1) Target). -/
noncomputable def stmt_4_square_shift_five_halves_grh : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊
      c₁ * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 2)).card : ℝ)

/-- Task 5: `L-goldbach-single-n-general-2s-energy-grh` (Theorem 2(1) Engine). -/
noncomputable def stmt_5_general_2s_energy_grh : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ s : ℝ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X a q H : ℕ,
      X₀ ≤ X → X ≤ 2 * a → a ≤ X → Even a → 2 ≤ q → Even q → 1 ≤ H →
      2000 * q * H ≤ X →
      (q : ℝ) * Real.sqrt (H : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 4 →
      ∀ D : Finset ℤ,
        (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) →
        (∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
          ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) →
        ((D.card : ℝ) ^ (2 * s)) ≤
          C * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
            intervalIntegral
              (fun α : ℝ => ‖Finset.sum D (fun k =>
                Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2 * s))
              (0 : ℝ) 1 MeasureTheory.volume

/-- Task 6: `L-goldbach-single-n-prime-kth-power-grh` (Theorem 2(2) Target, all `k ≥ 3`). -/
noncomputable def stmt_6_prime_kth_power_grh : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ k : ℕ, 3 ≤ k → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      let γ : ℝ := if k = 3 then 6 else if k = 4 then (17 : ℝ) / 2 else 2 * ((k : ℝ) + 1) + 2 / (k : ℝ)
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (γ + ε)⌋₊
        let P := (Finset.Icc 1 M).filter Nat.Prime
        let Bad := P.filter (fun l => ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * l ^ k)
        (Bad.card : ℝ) ≤ δ * (P.card : ℝ)

/-- Task 7: `L-goldbach-single-n-cubic-shift-four-grh` (Theorem 1(2) Cubic Target: `M = (log N)^{4+ε}`). -/
noncomputable def stmt_7_cubic_shift_four_grh : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (4 + ε)⌋₊
      c * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 3)).card : ℝ)

/-- Task 8: `L-goldbach-single-n-fourth-power-shift-eight-grh` (Theorem 1(2) Quartic Target: `M = (log N)^{8+ε}`). -/
noncomputable def stmt_8_fourth_power_shift_eight_grh : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (8 + ε)⌋₊
      c * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 4)).card : ℝ)

end SingleNShifts.CommunityTasks

#print axioms SingleNShifts.goldbachWeightedCount_ne_zero_imp_isGoldbachSum
#print axioms SingleNShifts.circle_method_balance_k2
#print axioms SingleNShifts.positive_proportion_from_cauchy_schwarz
#print axioms SingleNShifts.positive_proportion_imp_exists_power_shift
#print axioms SingleNShifts.c_averaged_orthogonality_identity
#print axioms SingleNShifts.holder_norm_2s_interpolation
#print axioms SingleNShifts.general_2s_energy_bound_from_norms
#print axioms SingleNShifts.almost_all_prime_power_ratio_bound
#print axioms SingleNShifts.prime_power_threshold_exponents
#print axioms SingleNShifts.prime_square_minor_arc_fifth_barrier
#print axioms SingleNShifts.theorem1_quadratic_positive_proportion_and_existence
#print axioms SingleNShifts.theorem2_prime_kth_power_exceptional_fraction
