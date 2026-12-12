module

public import Unconditional773.Angular

@[expose] public section

namespace IndependentPowerAudit

/-- One common projected real function for each tensor, with simultaneous
    first moments and all pairwise comparisons at the stated budget scales. -/
theorem model_verified : ModelGoal :=
  Model.model_of_exact Model.Angle.angular Model.Angle.residue_law Model.Columns.finite_projection

#print axioms model_verified

end IndependentPowerAudit
