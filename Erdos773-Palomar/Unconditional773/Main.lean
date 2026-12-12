module

public import Unconditional773.Inverse
public import Unconditional773.ModelProof
public import Unconditional773.Statement

@[expose] public section

/-! The fixed-power bound and its consequence for Erdős Problem 773. -/

namespace IndependentPowerAudit

theorem unconditional : Target :=
  power_from_cube Cube.cube_goal Recovery.recovery_goal model_verified

theorem explicit_bound : Explicit773 :=
  target_exact.mp unconditional

theorem no_almost_full : ¬ AlmostFull :=
  negative_answer unconditional

#print δ
#print squares
#print Sidon
#print F
#print Target
#print Explicit773
#print AlmostFull

#check @Cube.cube_goal
#check @Recovery.recovery_goal
#check @model_verified
#check @unconditional
#check @explicit_bound
#check @no_almost_full

#print axioms Cube.cube_goal
#print axioms Recovery.recovery_goal
#print axioms model_verified
#print axioms unconditional
#print axioms explicit_bound
#print axioms no_almost_full

end IndependentPowerAudit
