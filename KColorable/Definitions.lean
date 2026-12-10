module

public import Mathlib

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

def classSize {n k : ℕ} (color : Fin n → Fin k) (i : Fin k) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun v => color v = i)).card

def BalancedColoring {n k : ℕ} (color : Fin n → Fin k) : Prop :=
  ∀ i j : Fin k, classSize color i ≤ classSize color j + 1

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

def Nonnegative {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ v, 0 ≤ x v

def Positive {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ v, 0 < x v

def spectralValues {n : ℕ} (r : ℕ) (p : ℝ) (G : Hypergraph n) : Set ℝ :=
  {z | ∃ x : Fin n → ℝ, Feasible p x ∧ z = polyform r G x}

def spectralRadius {n : ℕ} (r : ℕ) (p : ℝ) (G : Hypergraph n) : ℝ :=
  sSup (spectralValues r p G)

def IsMaximizer {n : ℕ} (r : ℕ) (p : ℝ) (G : Hypergraph n)
    (x : Fin n → ℝ) : Prop :=
  Feasible p x ∧ ∀ y : Fin n → ℝ,
    Feasible p y → polyform r G y ≤ polyform r G x

def ClassConstant {n k : ℕ} (color : Fin n → Fin k)
    (x : Fin n → ℝ) : Prop :=
  ∀ u v : Fin n, color u = color v → x u = x v

def ExtremalColoring {n k : ℕ} (r : ℕ) (p : ℝ)
    (color : Fin n → Fin k) : Prop :=
  ∀ other : Fin n → Fin k,
    spectralRadius r p (completeColorable r other) ≤
      spectralRadius r p (completeColorable r color)

end KColorable
