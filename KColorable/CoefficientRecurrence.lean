module

public import KColorable.LocalDefinitions

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

def coefficientStep (q : ℕ) (t : ℝ) (z : ℕ) : ℝ :=
  (((z : ℝ) - (q : ℝ)) / ((q : ℝ) + 1)) * (z : ℝ) ^ (-(1 / t))

theorem coefficientStep_pos {q z : ℕ} (t : ℝ) (hq : q < z) :
    0 < coefficientStep q t z := by
  have hqz : (q : ℝ) < (z : ℝ) := by exact_mod_cast hq
  have hzp : 0 < (z : ℝ) := (Nat.cast_nonneg q).trans_lt hqz
  exact mul_pos (div_pos (sub_pos.mpr hqz) (by positivity)) (Real.rpow_pos_of_pos hzp _)

theorem coefficientF_self {m z : ℕ} (t : ℝ) (hm : m ≤ z) :
    coefficientF m m t z = 1 := by
  have hc : 0 < (z.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  simp only [coefficientF, div_self (ne_of_gt hc), sub_self, zero_div, neg_zero,
    Real.rpow_zero, mul_one]

theorem coefficientF_pos {l m z : ℕ} (t : ℝ) (hml : m ≤ l) (hlz : l ≤ z)
    (hz : 0 < z) : 0 < coefficientF l m t z := by
  have hl : 0 < (z.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hlz
  have hm : 0 < (z.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (hml.trans hlz)
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz
  exact mul_pos (div_pos hl hm) (Real.rpow_pos_of_pos hzR _)

theorem coefficientF_succ {q m z : ℕ} {t : ℝ} (hm : m ≤ q) (hq : q < z) :
    coefficientF (q + 1) m t z = coefficientF q m t z * coefficientStep q t z := by
  have hz : 0 < (z : ℝ) := by
    exact_mod_cast ((Nat.zero_le m).trans hm).trans_lt hq
  have hqp : 0 < (q : ℝ) + 1 := by positivity
  have hmul : (z.choose (q + 1) : ℝ) * ((q : ℝ) + 1) =
      (z.choose q : ℝ) * ((z : ℝ) - (q : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq.le] using
      (congrArg (fun s : ℕ => (s : ℝ)) (Nat.choose_succ_right_eq z q))
  have hchoose : (z.choose (q + 1) : ℝ) =
      (z.choose q : ℝ) * (((z : ℝ) - (q : ℝ)) / ((q : ℝ) + 1)) := by
    rw [← mul_div_assoc]
    field_simp [ne_of_gt hqp]
    linarith only [hmul]
  have hexp : -((((q + 1 : ℕ) : ℝ) - (m : ℝ)) / t) =
      -(((q : ℝ) - (m : ℝ)) / t) + -(1 / t) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  unfold coefficientF coefficientStep
  rw [hexp, Real.rpow_add hz, hchoose]
  ring

end KColorable
