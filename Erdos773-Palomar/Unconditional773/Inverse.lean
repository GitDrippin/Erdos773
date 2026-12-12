module

public import Unconditional773.Recovery

@[expose] public section

namespace IndependentPowerAudit

/-- Every slot of the full rotation law, with the small mean-square test in that slot. -/
theorem inverse_unconditional : InverseGoal :=
  inverse_from_cube Cube.cube_goal Recovery.recovery_goal

#print axioms inverse_unconditional
#check @inverse_unconditional

end IndependentPowerAudit
