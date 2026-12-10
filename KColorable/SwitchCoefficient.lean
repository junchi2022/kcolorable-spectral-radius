module

public import KColorable.CoefficientOrdering

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

def scaledChoose (n j : ℕ) (t : ℝ) : ℝ :=
  (n.choose j : ℝ) * (n : ℝ) ^ (-((j : ℝ) / t))

def switchCoeff (N M ell m : ℕ) (t : ℝ) : ℝ :=
  scaledChoose N ell t * scaledChoose M m t

private theorem scaledChoose_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ scaledChoose n j t :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem scaledChoose_pos {n j : ℕ} (t : ℝ) (hn : 0 < n) (hj : j ≤ n) :
    0 < scaledChoose n j t := by
  have hc : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact mul_pos hc (Real.rpow_pos_of_pos hn' _)

private theorem scaledChoose_factor {n m : ℕ} (ell : ℕ) (t : ℝ) (hn : 0 < n) (hm : m ≤ n) :
    scaledChoose n ell t = coefficientF ell m t n * scaledChoose n m t := by
  have hc : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hexp : -((ell : ℝ) / t) = -(((ell : ℝ) - (m : ℝ)) / t) + -((m : ℝ) / t) := by ring
  calc
    scaledChoose n ell t = (((n.choose ell : ℝ) / (n.choose m : ℝ)) * (n.choose m : ℝ)) *
        ((n : ℝ) ^ (-(((ell : ℝ) - (m : ℝ)) / t)) * (n : ℝ) ^ (-((m : ℝ) / t))) := by
      unfold scaledChoose
      rw [div_mul_cancel₀ _ hc.ne', ← Real.rpow_add hn', hexp]
    _ = coefficientF ell m t n * scaledChoose n m t := by
      unfold coefficientF scaledChoose
      ring

theorem switchCoeff_difference {N M m : ℕ} (ell : ℕ) (t : ℝ)
    (hM : 0 < M) (hMN : M ≤ N) (hmM : m ≤ M) :
    switchCoeff N M ell m t - switchCoeff N M m ell t =
      (coefficientF ell m t N - coefficientF ell m t M) *
      (scaledChoose N m t * scaledChoose M m t) := by
  unfold switchCoeff
  rw [scaledChoose_factor ell t (hM.trans_le hMN) (hmM.trans hMN),
    scaledChoose_factor ell t hM hmM]
  ring

theorem switchCoeff_le {N M ell m : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hM : 0 < M) (hMN : M ≤ N) (hm : m ≤ ell) :
    switchCoeff N M m ell t ≤ switchCoeff N M ell m t := by
  by_cases hfit : ell ≤ M
  · apply sub_nonneg.mp
    rw [switchCoeff_difference ell t hM hMN (hm.trans hfit)]
    have horder := (coefficient_ordering ell m t hm ht M N (max_le hM hfit) hMN).1
    exact mul_nonneg (sub_nonneg.mpr horder)
      (mul_nonneg (scaledChoose_nonneg N m t) (scaledChoose_nonneg M m t))
  · have hz : scaledChoose M ell t = 0 := by
      simp [scaledChoose, Nat.choose_eq_zero_of_lt (lt_of_not_ge hfit)]
    unfold switchCoeff
    rw [hz, mul_zero]
    exact mul_nonneg (scaledChoose_nonneg N ell t) (scaledChoose_nonneg M m t)

theorem switchCoeff_lt {N M ell m : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hM : 0 < M) (hMN : M < N) (hm : m < ell) (hfit : ell ≤ M)
    (hex : ¬ (ell = 1 ∧ m = 0 ∧ t = 1)) :
    switchCoeff N M m ell t < switchCoeff N M ell m t := by
  have hmM := hm.le.trans hfit
  apply sub_pos.mp
  rw [switchCoeff_difference ell t hM hMN.le hmM]
  have horder := (coefficient_ordering ell m t hm.le ht M N (max_le hM hfit) hMN.le).2 hm hMN hex
  exact mul_pos (sub_pos.mpr horder)
    (mul_pos (scaledChoose_pos t (hM.trans hMN) (hmM.trans hMN.le)) (scaledChoose_pos t hM hmM))

end KColorable
