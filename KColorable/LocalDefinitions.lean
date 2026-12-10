module

public import KColorable.Definitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def coefficientF (ell small : ℕ) (t : ℝ) (z : ℕ) : ℝ :=
  ((z.choose ell : ℝ) / (z.choose small : ℝ)) *
    (z : ℝ) ^ (-(((ell : ℝ) - (small : ℝ)) / t))

def switchedVector {n k : ℕ} (color : Fin n → Fin k)
    (i j : Fin k) (a b t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun v => if color v = i then
      (((classSize color j : ℝ) * b ^ t) / (classSize color i : ℝ)) ^ (1 / t)
    else if color v = j then
      (((classSize color i : ℝ) * a ^ t) / (classSize color j : ℝ)) ^ (1 / t)
    else x v

def fullLayer (N M s : ℕ) (p A B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (s + 1),
    (N.choose j : ℝ) * (M.choose (s - j) : ℝ) *
      (A / (N : ℝ)) ^ ((j : ℝ) / p) *
      (B / (M : ℝ)) ^ (((s - j : ℕ) : ℝ) / p)

def monoLayer (N s : ℕ) (p A : ℝ) : ℝ :=
  (N.choose s : ℝ) * (A / (N : ℝ)) ^ ((s : ℝ) / p)

def oneSidedLayer (N M s : ℕ) (p A B : ℝ) : ℝ :=
  fullLayer N M s p A B - monoLayer N s p A

def pureCrossLayer (N M s : ℕ) (p A B : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (s - 1),
    (N.choose (v + 1) : ℝ) * (M.choose (s - (v + 1)) : ℝ) *
      (A / (N : ℝ)) ^ (((v + 1 : ℕ) : ℝ) / p) *
      (B / (M : ℝ)) ^ (((s - (v + 1) : ℕ) : ℝ) / p)

def LocalHypothesis (m : ℕ) (p A B : ℝ) : Prop :=
  1 ≤ m ∧ 1 ≤ p ∧ 0 < A ∧ 0 < B ∧
    ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ B / A

def adjacentSignChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: tail => (if a * b < 0 then 1 else 0) + adjacentSignChanges (b :: tail)

def coefficientSignChanges (f : Polynomial ℝ) : ℕ :=
  adjacentSignChanges (((List.range (f.natDegree + 1)).map f.coeff).filter
    (fun a => decide (a ≠ 0)))

end KColorable
