module

public import KColorable.Algebra

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem rpow_skew_factorization {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a b : ℝ) :
    v ^ a * u ^ b - v ^ b * u ^ a =
      (v ^ b * u ^ b) * (v ^ (a - b) - u ^ (a - b)) := by
  have huA : u ^ a = u ^ b * u ^ (a - b) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hvA : v ^ a = v ^ b * v ^ (a - b) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  rw [huA, hvA]
  ring

theorem rpow_skew_pos {u v a b : ℝ}
    (hu : 0 < u) (huv : u < v) (hab : b < a) :
    0 < v ^ a * u ^ b - v ^ b * u ^ a := by
  have hv : 0 < v := hu.trans huv
  rw [rpow_skew_factorization hu hv]
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hv b) (Real.rpow_pos_of_pos hu b))
    (sub_pos.mpr (Real.rpow_lt_rpow hu.le huv (sub_pos.mpr hab)))

theorem strict_paired_mass_gain {A B u v a b : ℝ}
    (hAB : B < A) (hu : 0 < u) (huv : u < v) (hab : b < a) :
    A * u ^ a * v ^ b + B * u ^ b * v ^ a <
      A * v ^ a * u ^ b + B * v ^ b * u ^ a := by
  apply sub_pos.mp
  rw [paired_switch_identity]
  exact mul_pos (sub_pos.mpr hAB) (rpow_skew_pos hu huv hab)

theorem block_root_mass {N S p : ℝ}
    (hN : 0 < N) (hS : 0 ≤ S) (hp : p ≠ 0) :
    N * ((S / N) ^ (1 / p)) ^ p = S := by
  have hbase : 0 ≤ S / N := div_nonneg hS hN.le
  have hexp : (1 / p) * p = 1 := by field_simp [hp]
  rw [← Real.rpow_mul hbase, hexp, Real.rpow_one]
  field_simp [ne_of_gt hN]

theorem swap_roots_preserve_mass {N M U V p : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hp : p ≠ 0) :
    N * ((V / N) ^ (1 / p)) ^ p +
      M * ((U / M) ^ (1 / p)) ^ p = U + V := by
  rw [block_root_mass hN hV hp, block_root_mass hM hU hp]
  ring

theorem smoothing_roots_preserve_mass {m A B p : ℝ}
    (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : p ≠ 0) :
    (m + 1) * ((A / (m + 1)) ^ (1 / p)) ^ p +
      (m + 1) * ((B / (m + 1)) ^ (1 / p)) ^ p = A + B := by
  have hM : 0 < m + 1 := by linarith
  rw [block_root_mass hM hA hp, block_root_mass hM hB hp]

theorem inverse_parameter_bounds {p : ℝ} (hp : 1 ≤ p) :
    0 < 1 / p ∧ 1 / p ≤ 1 := by
  have hpos : 0 < p := by linarith
  constructor
  · exact div_pos (by norm_num) hpos
  · exact (div_le_iff₀ hpos).mpr (by linarith)

end KColorable
