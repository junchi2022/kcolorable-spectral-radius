module

public import KColorable.FullLayerBalance
public import KColorable.OneSidedReduction
public import KColorable.BoundaryEstimatePoints
public import KColorable.BoundaryInterpolation

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem one_sided_layer : OneSidedLayerGoal :=
  one_sided_layer_of_full_layer full_layer_balance

theorem boundary_estimate : BoundaryEstimateGoal := by
  apply boundary_estimate_of_points
  intro c s j hs hsc hj hjs
  exact boundary_point_positive hs hsc hj hjs

end KColorable
