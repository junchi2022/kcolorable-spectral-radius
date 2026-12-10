module

public import KColorable.CoefficientRecurrence

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

private theorem coefficientStep_factored (q z : ℕ) (t : ℝ) (hz : 0 < (z : ℝ)) :
    coefficientStep q t z =
      ((1 - (q : ℝ) / z) * (z : ℝ) ^ (1 - 1 / t)) / ((q : ℝ) + 1) := by
  have hbase : (1 - (q : ℝ) / z) * z = (z : ℝ) - q := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hz.ne']
  have hpow : (z : ℝ) ^ (1 - 1 / t) = (z : ℝ) * (z : ℝ) ^ (-(1 / t)) := by
    rw [sub_eq_add_neg, Real.rpow_add hz, Real.rpow_one]
  unfold coefficientStep
  rw [hpow, ← hbase]
  ring

private theorem compare_coefficientStep {q z w : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hq : q < z) (hzw : z ≤ w) :
    coefficientStep q t z ≤ coefficientStep q t w ∧
      (z < w → (0 < q ∨ 1 < t) → coefficientStep q t z < coefficientStep q t w) := by
  let A := fun s : ℕ => 1 - (q : ℝ) / s
  let B := fun s : ℕ => (s : ℝ) ^ (1 - 1 / t)
  have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqz : (q : ℝ) < z := by exact_mod_cast hq
  have hzw' : (z : ℝ) ≤ w := by exact_mod_cast hzw
  have hz : 0 < (z : ℝ) := hq₀.trans_lt hqz
  have hw : 0 < (w : ℝ) := hz.trans_le hzw'
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hinv : 1 / t ≤ 1 := (div_le_iff₀ htpos).mpr (by simpa only [one_mul] using ht)
  have hA : A z ≤ A w :=
    sub_le_sub_left ((div_le_div_iff₀ hw hz).mpr (mul_le_mul_of_nonneg_left hzw' hq₀)) 1
  have hAz : 0 < A z := sub_pos.mpr ((div_lt_iff₀ hz).mpr (by simpa only [one_mul] using hqz))
  have hB : B z ≤ B w := Real.rpow_le_rpow hz.le hzw' (sub_nonneg.mpr hinv)
  have hBz : 0 < B z := Real.rpow_pos_of_pos hz _
  have hden : 0 < (q : ℝ) + 1 := by linarith
  rw [coefficientStep_factored q z t hz, coefficientStep_factored q w t hw]
  change A z * B z / _ ≤ A w * B w / _ ∧
    (z < w → (0 < q ∨ 1 < t) → A z * B z / _ < A w * B w / _)
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul hA hB hBz.le (hAz.le.trans hA)) hden.le
  · intro hlt hstrict
    have hlt' : (z : ℝ) < w := by exact_mod_cast hlt
    apply div_lt_div_of_pos_right _ hden
    rcases hstrict with hqpos | htstrict
    · have hqpos' : 0 < (q : ℝ) := by exact_mod_cast hqpos
      have hAstrict : A z < A w :=
        sub_lt_sub_left ((div_lt_div_iff₀ hw hz).mpr (mul_lt_mul_of_pos_left hlt' hqpos')) 1
      exact (mul_lt_mul_of_pos_right hAstrict hBz).trans_le
        (mul_le_mul_of_nonneg_left hB (hAz.le.trans hA))
    · have hα : 0 < 1 - 1 / t := sub_pos.mpr
        ((div_lt_iff₀ htpos).mpr (by simpa only [one_mul] using htstrict))
      have hBstrict : B z < B w := Real.rpow_lt_rpow hz.le hlt' hα
      exact (mul_lt_mul_of_pos_left hBstrict hAz).trans_le
        (mul_le_mul_of_nonneg_right hA (hBz.le.trans hB))

theorem coefficientStep_le {q z w : ℕ} {t : ℝ} (ht : 1 ≤ t) (hq : q < z)
    (hzw : z ≤ w) : coefficientStep q t z ≤ coefficientStep q t w :=
  (compare_coefficientStep ht hq hzw).1

theorem coefficientStep_lt {q z w : ℕ} {t : ℝ} (ht : 1 ≤ t) (hq : q < z)
    (hzw : z < w) (hstrict : 0 < q ∨ 1 < t) :
    coefficientStep q t z < coefficientStep q t w :=
  (compare_coefficientStep ht hq hzw.le).2 hzw hstrict

end KColorable
