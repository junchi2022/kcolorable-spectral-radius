module

public import KColorable.Definitions

@[expose] public section


set_option autoImplicit false

namespace KColorable

def MainStatement : Prop :=
  ∀ (n k r : ℕ) (p : ℝ),
    3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ G : Hypergraph n, IsUniform r G → Colorable k G →
      spectralRadius r p G ≤ spectralRadius r p (balancedComplete n k r) ∧
        (spectralRadius r p G = spectralRadius r p (balancedComplete n k r) ↔
          Isomorphic G (balancedComplete n k r))

end KColorable
