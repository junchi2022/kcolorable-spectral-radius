module

public import KColorable.BalancedColorIso
public import KColorable.ExtremalReduction
public import KColorable.HighPowerBalance

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem main_of_two_le {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 2 ≤ p) (hn : (r - 1) * k < n)
    (G : Hypergraph n) (huniform : IsUniform r G) (hcolorable : Colorable k G) :
    spectralRadius r p G ≤ spectralRadius r p (balancedComplete n k r) ∧
      (spectralRadius r p G = spectralRadius r p (balancedComplete n k r) ↔
        Isomorphic G (balancedComplete n k r)) := by
  have hp1 : 1 ≤ p := by linarith
  exact spectral_bound_and_equality_of_balance hr hk hp1 hn
    (extremal_balanced_of_two_le hr hk hp hn) balanced_isomorphism G huniform hcolorable

end KColorable
