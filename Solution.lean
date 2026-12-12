module

public import Unconditional773.Main

/-!
# Proofs for Erdős problem 773

`Unconditional773.Main` supplies `unconditional`, `explicit_bound` and
`no_almost_full`. We also expose the stronger assertion used before passing
from roots to the extremal function.
-/

public section

namespace IndependentPowerAudit

/-- Every sufficiently large set of roots at the specified threshold contains
four distinct elements giving the same sum of two squares. -/
theorem four_distinct_roots : RootClaim :=
  reduction (assemble (weight_reduction prime_proved continuity_proved fibers_proved
    (inverse_from_cube Cube.cube_goal Recovery.recovery_goal)
    (projection_from_gram (gram_of_model model_verified))))

#check @unconditional
#check @explicit_bound
#check @no_almost_full
#check @four_distinct_roots

#print axioms unconditional
#print axioms explicit_bound
#print axioms no_almost_full
#print axioms four_distinct_roots

end IndependentPowerAudit
