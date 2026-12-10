module

public import KColorable.Algebra

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem local_total_mass_identity {m : ℝ} (hm : 0 < m) (A B : ℝ) :
    (m + 2) * (A / (m + 2)) + m * (B / m) =
      (m + 1) * (A / (m + 1)) + (m + 1) * (B / (m + 1)) := by
  have h1 : m + 1 ≠ 0 := by linarith
  have h2 : m + 2 ≠ 0 := by linarith
  field_simp [ne_of_gt hm, h1, h2]

theorem high_tail_difference {m : ℝ} (hm : 0 < m) (t : ℝ) :
    t / (m + 2) - (t - 1) / (m + 1) =
      (m + 2 - t) / ((m + 1) * (m + 2)) := by
  have h1 : m + 1 ≠ 0 := by linarith
  have h2 : m + 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem high_tail_nonneg {m t : ℝ} (hm : 0 < m) (ht : t ≤ m + 2) :
    0 ≤ t / (m + 2) - (t - 1) / (m + 1) := by
  rw [high_tail_difference hm]
  apply div_nonneg (by linarith)
  positivity

theorem low_tail_factorization {m : ℝ} (hm : 0 < m) (t ρ : ℝ) :
    ρ + (t + 1) / (m + 2) - 1 - t * ρ / (m + 1) =
      ((m + 1 - t) / (m + 1)) * (ρ - (m + 1) / (m + 2)) := by
  have h1 : m + 1 ≠ 0 := by linarith
  have h2 : m + 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem low_tail_nonneg {m t ρ : ℝ} (hm : 0 < m)
    (ht : t ≤ m + 1) (hρ : (m + 1) / (m + 2) ≤ ρ) :
    0 ≤ ρ + (t + 1) / (m + 2) - 1 - t * ρ / (m + 1) := by
  rw [low_tail_factorization hm]
  apply mul_nonneg
  · exact div_nonneg (by linarith) (by linarith)
  · exact sub_nonneg.mpr hρ

theorem low_prefix_ratio_bound {m ρ : ℝ} (hm : 0 < m)
    (hρ : (m + 1) / (m + 2) ≤ ρ) :
    1 / (m + 1) ≤ ρ / m := by
  have h1 : 0 < m + 1 := by linarith
  have h2 : 0 < m + 2 := by linarith
  have hmul : m + 1 ≤ ρ * (m + 2) := (div_le_iff₀ h2).mp hρ
  have hprod : (m + 1) * (m + 1) ≤ ρ * (m + 2) * (m + 1) :=
    mul_le_mul_of_nonneg_right hmul h1.le
  apply (div_le_div_iff₀ h1 hm).mpr
  nlinarith

theorem low_middle_prefix_bound {m ρ : ℝ} (hm : 0 < m)
    (hρ : (m + 1) / (m + 2) ≤ ρ) :
    1 ≤ ρ + 1 / (m + 2) := by
  have hid : (m + 1) / (m + 2) + 1 / (m + 2) = 1 := by
    have h2 : m + 2 ≠ 0 := by linarith
    field_simp [h2]
    ring
  linarith

theorem local_ratio_of_structural_bound {a b A B : ℝ}
    (hb : 0 ≤ b) (hA : 0 < A) (hgap : b + 2 ≤ a)
    (hstructure : (a - 1) * A ≤ b * B) :
    (b + 1) / (b + 2) ≤ (b * B) / ((b + 2) * A) := by
  have hb2 : 0 < b + 2 := by linarith
  have hden : 0 < (b + 2) * A := mul_pos hb2 hA
  have hsmall : (b + 1) * A ≤ b * B := by
    nlinarith
  apply (div_le_div_iff₀ hb2 hden).mpr
  nlinarith [mul_nonneg hb2.le (sub_nonneg.mpr hsmall)]

end KColorable
