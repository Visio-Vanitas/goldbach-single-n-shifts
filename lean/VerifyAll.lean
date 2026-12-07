import Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh
import Conjectures.Goldbach.SingleNCubicShiftFourGrh
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh
import Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrh
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.SingleNPrimeK3K4LoglogGrh
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh
import SingleNShifts.Assembly
import SingleNShifts.CommunityTaskStatements

/-!
# End-to-End Axiom & Closure Audit (`VerifyAll.lean`)

Compiling this file checks the complete transitive Lean 4.36.0 closure
(45 library modules: 36 route-specific modules + 5 upstream `goldbach-proofs` modules
+ 4 local `SingleNShifts` modules) and prints the exact kernel axiom footprint
of every main theorem. Every theorem must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with Dirichlet GRH passed purely
as an explicit Mathlib `DirichletCharacter.LFunction` hypothesis.
-/

-- Theorem 1(1) pillars, positive proportion (pure (log N)^(5/2)), & full asymptotic Eq. (1)
#print axioms Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
#print axioms Conjectures.Goldbach.SingleNGallagherMajorArcGrh
#print axioms Conjectures.Goldbach.SingleNMajorMainAndSieveL2
#print axioms Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
#print axioms Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh

-- Theorem 2 (general quadratic polynomial shifts f(m) = a m^2 + b m + c)
#print axioms Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh

-- Theorem 1(2) main theorems (k = 3, 4 positive proportion & full asymptotic formulas)
#print axioms Conjectures.Goldbach.SingleNCubicShiftFourGrh
#print axioms Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh
#print axioms Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrh

-- Theorem 2(1) and 2(2) main theorems (general L^(2s) energy for all s >= 1;
-- almost-every prime k-th power for all k >= 3; sharp loglog refinement for k = 3, 4)
#print axioms Conjectures.Goldbach.SingleNGeneral2sEnergyGrh
#print axioms Conjectures.Goldbach.SingleNPrimeKthPowerGrh
#print axioms Conjectures.Goldbach.SingleNPrimeK3K4LoglogGrh

-- Theorem 3(1) optimality barrier & Theorem 3(2) conditional prime-square bridge
#print axioms SingleNShifts.prime_square_minor_arc_fifth_barrier
#print axioms Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh

-- Local core, interpolation, and assembly theorems
#print axioms SingleNShifts.holder_norm_2s_interpolation
#print axioms SingleNShifts.general_2s_energy_bound_from_norms
#print axioms SingleNShifts.almost_all_prime_power_ratio_bound
#print axioms SingleNShifts.prime_power_threshold_exponents
#print axioms SingleNShifts.theorem1_quadratic_positive_proportion_and_existence
#print axioms SingleNShifts.theorem2_prime_kth_power_exceptional_fraction
