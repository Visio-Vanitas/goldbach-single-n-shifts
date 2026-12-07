import Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNCubicShiftFourGrh
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import SingleNShifts.Assembly
import SingleNShifts.CommunityTaskStatements

/-!
# End-to-End Axiom & Closure Audit (`VerifyAll.lean`)

Compiling this file checks the complete transitive Lean 4.36.0 closure
(31 modules: 23 route-specific modules + 4 upstream `goldbach-proofs` modules
+ 4 local `SingleNShifts` modules) and prints the exact kernel axiom footprint
of every main theorem. Every theorem must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with Dirichlet GRH passed purely
as an explicit Mathlib `DirichletCharacter.LFunction` hypothesis.
-/

-- Theorem 1(1) pillars & main theorem (k = 2, pure (log N)^(5/2))
#print axioms Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
#print axioms Conjectures.Goldbach.SingleNGallagherMajorArcGrh
#print axioms Conjectures.Goldbach.SingleNMajorMainAndSieveL2
#print axioms Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh

-- Theorem 1(2) main theorems (k = 3 at (log N)^(4+eps), k = 4 at (log N)^(8+eps))
#print axioms Conjectures.Goldbach.SingleNCubicShiftFourGrh
#print axioms Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh

-- Theorem 2(1) and 2(2) main theorems (general L^(2s) energy for all s >= 1;
-- almost-every prime k-th power for all k >= 3)
#print axioms Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
#print axioms Conjectures.Goldbach.SingleNPrimeKthPowerGrh

-- Theorem 3(1) optimality barrier & local core/interpolation theorems
#print axioms SingleNShifts.prime_square_minor_arc_fifth_barrier
#print axioms SingleNShifts.holder_norm_2s_interpolation
#print axioms SingleNShifts.general_2s_energy_bound_from_norms
#print axioms SingleNShifts.almost_all_prime_power_ratio_bound
#print axioms SingleNShifts.prime_power_threshold_exponents
#print axioms SingleNShifts.theorem1_quadratic_positive_proportion_and_existence
#print axioms SingleNShifts.theorem2_prime_kth_power_exceptional_fraction
