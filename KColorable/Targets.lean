module

public import KColorable.MainStatement
public import KColorable.LocalDefinitions
public import KColorable.Boundary
public import KColorable.StopLossEndpoint

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

def VariationalSpecificationGoal : Prop :=
  ∀ (n r : ℕ) (p : ℝ), 0 < n → 1 ≤ p →
    ∀ G : Hypergraph n, IsUniform r G →
      ∃ x : Fin n → ℝ, Nonnegative x ∧ Feasible p x ∧
        polyform r G x = spectralRadius r p G ∧
        ∀ y : Fin n → ℝ, Feasible p y → polyform r G y ≤ spectralRadius r p G

def CompletePositivityGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p →
    ∀ (color : Fin n → Fin k), (completeColorable r color).Nonempty →
      ∀ x : Fin n → ℝ,
        Nonnegative x → IsMaximizer r p (completeColorable r color) x →
          Positive x ∧ ClassConstant color x

def StrictSubgraphGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p →
    ∀ (color : Fin n → Fin k), (completeColorable r color).Nonempty →
      ∀ H : Hypergraph n, H ⊂ completeColorable r color →
        spectralRadius r p H < spectralRadius r p (completeColorable r color)

def MinClassGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ color : Fin n → Fin k, ExtremalColoring r p color →
      ∀ i : Fin k, r - 1 ≤ classSize color i

def OppositeOrderGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ color : Fin n → Fin k, ExtremalColoring r p color →
      ∀ (x : Fin n → ℝ) (a : Fin k → ℝ),
        Positive x → IsMaximizer r p (completeColorable r color) x →
        (∀ v : Fin n, x v = a (color v)) →
          ∀ i j : Fin k, classSize color j ≤ classSize color i → a i ≤ a j

def CoefficientOrderingGoal : Prop :=
  ∀ (ell small : ℕ) (t : ℝ), small ≤ ell → 1 ≤ t →
    ∀ z w : ℕ, max 1 ell ≤ z → z ≤ w →
      coefficientF ell small t z ≤ coefficientF ell small t w ∧
      (small < ell → z < w → ¬ (ell = 1 ∧ small = 0 ∧ t = 1) →
        coefficientF ell small t z < coefficientF ell small t w)

def StrictMassSwitchGoal : Prop :=
  ∀ (n k r : ℕ) (t : ℝ), 3 ≤ r → 1 ≤ t →
    ∀ (color : Fin n → Fin k) (i j : Fin k) (x : Fin n → ℝ) (a b : ℝ),
      i ≠ j → classSize color j < classSize color i →
      r - 1 ≤ classSize color j → Nonnegative x → 0 < a → 0 < b →
      (∀ v : Fin n, color v = i → x v = a) →
      (∀ v : Fin n, color v = j → x v = b) →
      (classSize color i : ℝ) * a ^ t < (classSize color j : ℝ) * b ^ t →
        lpMass t (switchedVector color i j a b t x) = lpMass t x ∧
        polyform r (completeColorable r color) x <
          polyform r (completeColorable r color) (switchedVector color i j a b t x)

def MassOrderGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ color : Fin n → Fin k, ExtremalColoring r p color →
      ∀ (x : Fin n → ℝ) (a : Fin k → ℝ),
        Positive x → IsMaximizer r p (completeColorable r color) x →
        (∀ v : Fin n, x v = a (color v)) →
          ∀ i j : Fin k, classSize color j ≤ classSize color i →
            (classSize color j : ℝ) * a j ^ p ≤ (classSize color i : ℝ) * a i ^ p

def OneVertexMoveGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ color : Fin n → Fin k, ExtremalColoring r p color →
      ∀ (x : Fin n → ℝ) (a : Fin k → ℝ),
        Positive x → IsMaximizer r p (completeColorable r color) x →
        (∀ v : Fin n, x v = a (color v)) →
          ∀ i j : Fin k,
            (∀ u : Fin k, classSize color u ≤ classSize color i) →
            classSize color j < classSize color i →
              a i * (((classSize color i : ℝ) - 1) / (classSize color j : ℝ)) ≤ a j

def FullLayerGoal : Prop :=
  ∀ (m s : ℕ) (p A B : ℝ), LocalHypothesis m p A B →
    fullLayer (m + 2) m s p A B ≤ fullLayer (m + 1) (m + 1) s p A B

def OneSidedLayerGoal : Prop :=
  ∀ (m s : ℕ) (p A B : ℝ), LocalHypothesis m p A B →
    oneSidedLayer (m + 2) m s p A B ≤ oneSidedLayer (m + 1) (m + 1) s p A B

def StopLossPowerGoal : Prop :=
  ∀ (a b : ℕ) (A x : Fin a → ℝ) (B y : Fin b → ℝ) (α : ℝ),
    0 < α → α < 1 →
    (∀ i : Fin a, 0 < A i ∧ 0 < x i) →
    (∀ j : Fin b, 0 < B j ∧ 0 < y j) →
    (∀ T : ℝ, 0 ≤ T → 0 ≤ truncatedDifference A x B y T) →
      0 ≤ momentDifference A x B y α ∧
      ((∃ T : ℝ, 0 < T ∧ 0 < truncatedDifference A x B y T) →
        0 < momentDifference A x B y α)

def DescartesRayGoal : Prop :=
  ∀ f : Polynomial ℝ, f ≠ 0 → 0 < f.leadingCoeff → coefficientSignChanges f ≤ 1 →
    ∀ X0 : ℝ, 0 < X0 → 0 < f.eval X0 →
      ∀ X : ℝ, X0 ≤ X → 0 < f.eval X

def BoundaryIdentityGoal : Prop :=
  ∀ c s j : ℕ, 3 ≤ s → s ≤ c → 1 ≤ j → j < s →
    boundaryNormalized c s j = correctedYFormula c s j

def BoundaryEstimateGoal : Prop :=
  ∀ c s : ℕ, 3 ≤ s → s ≤ c →
    (∀ T : ℝ, 0 ≤ T → 0 ≤ boundaryH c s T) ∧
      0 < boundaryH c s (boundaryYPoint c s 1)

def PureCrossLayerGoal : Prop :=
  ∀ (m s : ℕ) (p A B : ℝ), 2 ≤ s → LocalHypothesis m p A B →
    pureCrossLayer (m + 2) m s p A B ≤ pureCrossLayer (m + 1) (m + 1) s p A B ∧
      (s - 1 ≤ m → ¬ (s = 2 ∧ p = 1) →
        pureCrossLayer (m + 2) m s p A B < pureCrossLayer (m + 1) (m + 1) s p A B)

def ExtremalBalancedGoal : Prop :=
  ∀ (n k r : ℕ) (p : ℝ), 3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ color : Fin n → Fin k, ExtremalColoring r p color → BalancedColoring color

def ResidueColorBalancedGoal : Prop :=
  ∀ (n k : ℕ) (hk : 0 < k), BalancedColoring (residueColor n k hk)

def BalancedIsomorphismGoal : Prop :=
  ∀ (n k r : ℕ) (color : Fin n → Fin k), 0 < k → BalancedColoring color →
    Isomorphic (completeColorable r color) (balancedComplete n k r)

end KColorable
