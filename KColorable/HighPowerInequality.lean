module

public import KColorable.RealPowers

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem impossible_gap_of_mass_and_move {N M p a b : ℝ}
    (hM : 0 < M) (hgap : M + 2 ≤ N) (hp : 2 ≤ p) (ha : 0 < a)
    (hmass : M * b ^ p ≤ N * a ^ p)
    (hmove : a * ((N - 1) / M) ≤ b) : False := by
  let t := (N - 1) / M
  have ht : 1 ≤ t := (le_div_iff₀ hM).mpr (by linarith)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have htM : t * M = N - 1 := div_mul_cancel₀ _ hM.ne'
  have hpow : a ^ p * t ^ p ≤ b ^ p := by
    rw [← Real.mul_rpow ha.le ht0]
    exact Real.rpow_le_rpow (mul_nonneg ha.le ht0) hmove (by linarith)
  have hprod : (M * t ^ p) * a ^ p ≤ N * a ^ p := calc
    (M * t ^ p) * a ^ p = M * (a ^ p * t ^ p) := by ring
    _ ≤ M * b ^ p := mul_le_mul_of_nonneg_left hpow hM.le
    _ ≤ N * a ^ p := hmass
  have htp : M * t ^ p ≤ N := by
    by_contra h
    exact (not_lt_of_ge hprod)
      (mul_lt_mul_of_pos_right (lt_of_not_ge h) (Real.rpow_pos_of_pos ha p))
  have hsq : t ^ (2 : ℕ) ≤ t ^ p := calc
    t ^ (2 : ℕ) = t ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le ht (by exact_mod_cast hp)
  have hsqM := (mul_le_mul_of_nonneg_left hsq hM.le).trans htp
  have hcross : (N - 1) ^ 2 ≤ N * M := calc
    (N - 1) ^ 2 = (t * M) ^ 2 := congrArg (fun z : ℝ => z ^ 2) htM.symm
    _ = (M * t ^ (2 : ℕ)) * M := by ring
    _ ≤ N * M := mul_le_mul_of_nonneg_right hsqM hM.le
  have hnonneg := mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ N - M - 2 by linarith)
  nlinarith only [hcross, hnonneg]

end KColorable
