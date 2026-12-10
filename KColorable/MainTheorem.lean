module

public import KColorable.ExtremalSmoothing
public import KColorable.ExtremalReduction
public import KColorable.BalancedColorIso
public import KColorable.LayerAndBoundary
public import KColorable.PureCrossSigns

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem pure_cross_layer : PureCrossLayerGoal :=
  pure_cross_of_one_sided one_sided_layer

theorem extremal_balanced : ExtremalBalancedGoal :=
  extremal_balanced_of_layer_goals full_layer_balance one_sided_layer pure_cross_layer

theorem main_theorem : MainStatement :=
  main_of_extremal_balanced extremal_balanced balanced_isomorphism

end KColorable
