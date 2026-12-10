module

public import Mathlib

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def truncatedDifference {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ) (T : ℝ) : ℝ :=
  (∑ i : Fin a, A i * min T (x i)) -
    ∑ j : Fin b, B j * min T (y j)

def momentDifference {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ) (α : ℝ) : ℝ :=
  (∑ i : Fin a, A i * (x i) ^ α) -
    ∑ j : Fin b, B j * (y j) ^ α

def commonCutoff {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) : ℝ :=
  (∑ i : Fin a, |x i|) + ∑ j : Fin b, |y j|

theorem cutoff_nonneg {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    0 ≤ commonCutoff x y := by
  exact add_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (x i)))
    (Finset.sum_nonneg (fun j _ => abs_nonneg (y j)))

theorem le_cutoff_left {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ)
    (i : Fin a) : x i ≤ commonCutoff x y := by
  have hsingle : |x i| ≤ ∑ u : Fin a, |x u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg (x u)) (Finset.mem_univ i)
  have hy : 0 ≤ ∑ j : Fin b, |y j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (y j))
  dsimp [commonCutoff]
  linarith [le_abs_self (x i)]

theorem le_cutoff_right {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ)
    (j : Fin b) : y j ≤ commonCutoff x y := by
  have hsingle : |y j| ≤ ∑ v : Fin b, |y v| :=
    Finset.single_le_sum (fun v _ => abs_nonneg (y v)) (Finset.mem_univ j)
  have hx : 0 ≤ ∑ i : Fin a, |x i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  dsimp [commonCutoff]
  linarith [le_abs_self (y j)]

theorem truncation_saturation {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ) {T : ℝ}
    (hx : ∀ i, x i ≤ T) (hy : ∀ j, y j ≤ T) :
    truncatedDifference A x B y T = momentDifference A x B y 1 := by
  unfold truncatedDifference momentDifference
  simp only [Real.rpow_one]
  have hleft : (∑ i : Fin a, A i * min T (x i)) =
      ∑ i : Fin a, A i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [min_eq_right (hx i)]
  have hright : (∑ j : Fin b, B j * min T (y j)) =
      ∑ j : Fin b, B j * y j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [min_eq_right (hy j)]
  rw [hleft, hright]

theorem saturation_after_cutoff {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ) {T : ℝ}
    (hT : commonCutoff x y ≤ T) :
    truncatedDifference A x B y T = momentDifference A x B y 1 := by
  exact truncation_saturation A x B y
    (fun i => (le_cutoff_left x y i).trans hT)
    (fun j => (le_cutoff_right x y j).trans hT)

theorem stopLoss_at_one {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ)
    (h : ∀ T : ℝ, 0 ≤ T → 0 ≤ truncatedDifference A x B y T) :
    0 ≤ momentDifference A x B y 1 := by
  have hT := h (commonCutoff x y) (cutoff_nonneg x y)
  rw [saturation_after_cutoff A x B y le_rfl] at hT
  exact hT

theorem stopLoss_at_one_strict_iff {a b : ℕ}
    (A x : Fin a → ℝ) (B y : Fin b → ℝ) :
    0 < momentDifference A x B y 1 ↔
      ∃ T0 : ℝ, 0 ≤ T0 ∧ ∀ T : ℝ,
        T0 ≤ T → 0 < truncatedDifference A x B y T := by
  constructor
  · intro h
    refine ⟨commonCutoff x y, cutoff_nonneg x y, ?_⟩
    intro T hT
    rw [saturation_after_cutoff A x B y hT]
    exact h
  · rintro ⟨T0, _, h⟩
    let T := max T0 (commonCutoff x y)
    have hpos := h T (le_max_left _ _)
    rw [saturation_after_cutoff A x B y (le_max_right _ _)] at hpos
    exact hpos

end KColorable
