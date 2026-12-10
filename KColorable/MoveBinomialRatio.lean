module

public import KColorable.CoefficientOrdering

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem weight_ratio_of_choose_bound {N M s : ℕ} {a b : ℝ}
    (hs : 0 < s) (hfit : s ≤ M) (hMN : M ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hcomp : (N.choose s : ℝ) * a ^ s ≤ (M.choose s : ℝ) * b ^ s) :
    a * ((N : ℝ) / M) ≤ b := by
  have hM : 0 < M := hs.trans_le hfit
  have hN : 0 < N := hM.trans_le hMN
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmon := (coefficient_ordering s 0 1 (Nat.zero_le s) le_rfl M N (max_le hM hfit) hMN).1
  have hK : 0 < coefficientF s 0 1 M := coefficientF_pos 1 (Nat.zero_le s) hfit hM
  have hcancel (q : ℕ) (c : ℝ) (hq : 0 < (q : ℝ)) :
      coefficientF s 0 1 q * (c * (q : ℝ)) ^ s = (q.choose s : ℝ) * c ^ s := by
    have hcoeff : coefficientF s 0 1 q = (q.choose s : ℝ) / (q : ℝ) ^ s := by
      simp only [coefficientF, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
        sub_zero, Real.rpow_neg hq.le, Real.rpow_natCast, div_eq_mul_inv, inv_one, mul_one]
    calc
      _ = ((q.choose s : ℝ) / (q : ℝ) ^ s * (q : ℝ) ^ s) * c ^ s := by
        rw [hcoeff, mul_pow]
        ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero s hq.ne')]
  have hchain : coefficientF s 0 1 M * (a * (N : ℝ)) ^ s ≤
      coefficientF s 0 1 M * (b * (M : ℝ)) ^ s := calc
    _ ≤ coefficientF s 0 1 N * (a * (N : ℝ)) ^ s :=
      mul_le_mul_of_nonneg_right hmon (pow_nonneg (mul_nonneg ha.le hNR.le) _)
    _ = (N.choose s : ℝ) * a ^ s := hcancel N a hNR
    _ ≤ (M.choose s : ℝ) * b ^ s := hcomp
    _ = _ := (hcancel M b hMR).symm
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hMR).mpr
  apply le_of_not_gt
  intro hlt
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hpow : (b * (M : ℝ)) ^ s < (a * (N : ℝ)) ^ s := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_lt_rpow (mul_nonneg hb.le hMR.le) hlt hsR
  exact (not_lt_of_ge hchain) (mul_lt_mul_of_pos_left hpow hK)

end KColorable
