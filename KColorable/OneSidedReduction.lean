module

public import KColorable.SwitchCoefficient

@[expose] public section


set_option autoImplicit false

namespace KColorable

private theorem monoLayer_factor (n s : ℕ) (p : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    monoLayer n s p A = scaledChoose n s p * A ^ ((s : ℝ) / p) := by
  unfold monoLayer scaledChoose
  rw [Real.div_rpow hA (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv]
  ring

theorem monoLayer_mono_size {m n s : ℕ} {p A : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hp : 1 ≤ p) (hA : 0 ≤ A) :
    monoLayer m s p A ≤ monoLayer n s p A := by
  have hcoeff := switchCoeff_le (ell := s) (m := 0) hp hm hmn (Nat.zero_le s)
  have hzero (k : ℕ) : scaledChoose k 0 p = 1 := by simp [scaledChoose]
  have hscale : scaledChoose m s p ≤ scaledChoose n s p := by
    simpa only [switchCoeff, hzero, one_mul, mul_one] using hcoeff
  rw [monoLayer_factor m s p hA, monoLayer_factor n s p hA]
  exact mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hA _)

theorem one_sided_layer_of_full_layer (hfull : FullLayerGoal) : OneSidedLayerGoal := by
  intro m s p A B h
  have hp : 1 ≤ p := h.2.1
  have hA : 0 < A := h.2.2.1
  exact one_sided_gain (hfull m s p A B h)
    (monoLayer_mono_size (s := s) (show 0 < m + 1 by omega)
      (show m + 1 ≤ m + 2 by omega) hp hA.le)

end KColorable
