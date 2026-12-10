module

public import KColorable.Boundary
public import KColorable.StopLossEndpoint
public import KColorable.LocalDefinitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def omittedWeightYFormula (c s j : ℕ) : ℝ :=
  (∑ v ∈ Finset.range (j - 1), (boundaryA c s (v + 1) - boundaryB c s (v + 1))) +
    ∑ v ∈ Finset.range (s - j),
      (boundaryQ c ^ v * boundaryA c s (j + v) * boundaryBeta c ^ (s - (j + v)) -
        boundaryB c s (j + v))

theorem boundary_331_value : boundaryNormalized 3 3 1 = (4 : ℝ) / 9 := by
  norm_num [boundaryNormalized, boundaryH, boundaryA, boundaryB,
    boundaryX, boundaryYPoint, Finset.sum_range_succ]
  norm_num [show Nat.choose 4 2 = 6 by decide]

theorem corrected_formula_331 : correctedYFormula 3 3 1 = (4 : ℝ) / 9 := by
  norm_num [correctedYFormula, boundaryA, boundaryB, boundaryQ, boundaryBeta,
    Finset.sum_range_succ]
  norm_num [show Nat.choose 4 2 = 6 by decide]

theorem omitted_formula_331 : omittedWeightYFormula 3 3 1 = (-32 : ℝ) / 9 := by
  norm_num [omittedWeightYFormula, boundaryA, boundaryB, boundaryQ, boundaryBeta,
    Finset.sum_range_succ]
  norm_num [show Nat.choose 4 2 = 6 by decide]

theorem omitted_formula_is_not_identity :
    boundaryNormalized 3 3 1 ≠ omittedWeightYFormula 3 3 1 := by
  rw [boundary_331_value, omitted_formula_331]
  norm_num

theorem truncation_counterexample_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ 2 * min T 1 - min T 2 := by
  by_cases h1 : T ≤ 1
  · have h2 : T ≤ 2 := by linarith
    rw [min_eq_left h1, min_eq_left h2]
    linarith
  · have h1' : 1 ≤ T := (lt_of_not_ge h1).le
    rw [min_eq_right h1']
    by_cases h2 : T ≤ 2
    · rw [min_eq_left h2]
      linarith
    · rw [min_eq_right (lt_of_not_ge h2).le]
      norm_num

theorem truncation_counterexample_at_one :
    0 < (2 : ℝ) * min 1 1 - min 1 2 := by
  norm_num

theorem truncation_counterexample_at_infinity {T : ℝ} (hT : 2 ≤ T) :
    (2 : ℝ) * min T 1 - min T 2 = 0 := by
  rw [min_eq_right (show 1 ≤ T by linarith), min_eq_right hT]
  ring

theorem rank_two_linear_layer (N M : ℕ) (A B : ℝ)
    (hN : 0 < N) (hM : 0 < M) : pureCrossLayer N M 2 1 A B = A * B := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  calc
    pureCrossLayer N M 2 1 A B = (N : ℝ) * (M : ℝ) * (A / N) * (B / M) := by
      norm_num [pureCrossLayer, Finset.sum_range_succ, Nat.choose_one_right, Real.rpow_one]
    _ = (A / N * N) * (B / M * M) := by ring
    _ = A * B := by rw [div_mul_cancel₀ _ hNr, div_mul_cancel₀ _ hMr]

end KColorable
