module

public import Mathlib

/-! The unique maximizer of the p-spectral radius among k-colorable uniform hypergraphs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace KColorable

abbrev Hypergraph (n : ℕ) := Finset (Finset (Fin n))

def IsUniform {n : ℕ} (r : ℕ) (G : Hypergraph n) : Prop :=
  ∀ e ∈ G, e.card = r

def Monochromatic {n k : ℕ} (color : Fin n → Fin k)
    (e : Finset (Fin n)) : Prop :=
  ∃ i : Fin k, ∀ v ∈ e, color v = i

def ProperColoring {n k : ℕ} (G : Hypergraph n)
    (color : Fin n → Fin k) : Prop :=
  ∀ e ∈ G, ¬ Monochromatic color e

def Colorable {n : ℕ} (k : ℕ) (G : Hypergraph n) : Prop :=
  ∃ color : Fin n → Fin k, ProperColoring G color

def completeColorable {n k : ℕ} (r : ℕ)
    (color : Fin n → Fin k) : Hypergraph n := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun e => ¬ Monochromatic color e)

def residueColor (n k : ℕ) (hk : 0 < k) : Fin n → Fin k :=
  fun v => ⟨v.val % k, Nat.mod_lt v.val hk⟩

def balancedComplete (n k r : ℕ) : Hypergraph n :=
  if hk : 0 < k then completeColorable r (residueColor n k hk) else ∅

def Isomorphic {n : ℕ} (G H : Hypergraph n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    ∀ e : Finset (Fin n), e ∈ G ↔ e.map σ.toEmbedding ∈ H

def polyform {n : ℕ} (r : ℕ) (G : Hypergraph n) (x : Fin n → ℝ) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ G, ∏ v ∈ e, x v

def lpMass {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, |x v| ^ p

def Feasible {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : Prop :=
  lpMass p x = 1

def spectralValues {n : ℕ} (r : ℕ) (p : ℝ) (G : Hypergraph n) : Set ℝ :=
  {z | ∃ x : Fin n → ℝ, Feasible p x ∧ z = polyform r G x}

def spectralRadius {n : ℕ} (r : ℕ) (p : ℝ) (G : Hypergraph n) : ℝ :=
  sSup (spectralValues r p G)


def MainStatement : Prop :=
  ∀ (n k r : ℕ) (p : ℝ),
    3 ≤ r → 2 ≤ k → 1 ≤ p → (r - 1) * k < n →
    ∀ G : Hypergraph n, IsUniform r G → Colorable k G →
      spectralRadius r p G ≤ spectralRadius r p (balancedComplete n k r) ∧
        (spectralRadius r p G = spectralRadius r p (balancedComplete n k r) ↔
          Isomorphic G (balancedComplete n k r))

set_option warningAsError false in
/-- The upper bound is attained precisely by copies of the balanced complete hypergraph. -/
theorem main_theorem : MainStatement := by
  sorry

end KColorable
