module

public import KColorable.CoefficientRecurrence

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem coefficientF_one_zero_one {z : ℕ} (hz : 0 < z) :
    coefficientF 1 0 1 z = 1 := by
  have hpos : 0 < (z : ℝ) := by exact_mod_cast hz
  simpa only [coefficientF, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one,
    Nat.cast_zero, div_one, sub_zero, Real.rpow_neg_one] using mul_inv_cancel₀ hpos.ne'

end KColorable
