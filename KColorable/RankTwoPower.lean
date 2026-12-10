module

public import KColorable.RealPowers
public import KColorable.LocalDefinitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem size_times_rpow_ratio {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (q : ℝ) :
    D * (C / D) ^ q = D ^ (1 - q) * C ^ q := by
  rw [Real.div_rpow hC hD.le, Real.rpow_sub hD, Real.rpow_one]
  ring

theorem pureCrossLayer_two_factor (N M : ℕ) (p A B : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    pureCrossLayer N M 2 p A B =
      ((N : ℝ) * (M : ℝ)) ^ (1 - 1 / p) * (A * B) ^ (1 / p) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  calc
    pureCrossLayer N M 2 p A B =
        (N : ℝ) * (M : ℝ) * (A / N) ^ (1 / p) * (B / M) ^ (1 / p) := by
      norm_num [pureCrossLayer, Finset.sum_range_succ, Nat.choose_one_right]
    _ = ((N : ℝ) * (A / N) ^ (1 / p)) * ((M : ℝ) * (B / M) ^ (1 / p)) := by ring
    _ = ((N : ℝ) ^ (1 - 1 / p) * A ^ (1 / p)) * ((M : ℝ) ^ (1 - 1 / p) * B ^ (1 / p)) := by
      rw [size_times_rpow_ratio hNr hA, size_times_rpow_ratio hMr hB]
    _ = ((N : ℝ) * (M : ℝ)) ^ (1 - 1 / p) * (A * B) ^ (1 / p) := by
      rw [Real.mul_rpow hNr.le hMr.le, Real.mul_rpow hA hB]
      ring

theorem pureCrossLayer_two_comparison (m : ℕ) (p A B : ℝ)
    (hlocal : LocalHypothesis m p A B) :
    pureCrossLayer (m + 2) m 2 p A B ≤ pureCrossLayer (m + 1) (m + 1) 2 p A B ∧
    (1 < p → pureCrossLayer (m + 2) m 2 p A B < pureCrossLayer (m + 1) (m + 1) 2 p A B) := by
  obtain ⟨hm, hp, hA, hB, _⟩ := hlocal
  have hm1 : 0 < m + 1 := by omega
  have hm2 : 0 < m + 2 := by omega
  rw [pureCrossLayer_two_factor (m + 2) m p A B hm2 hm hA.le hB.le,
    pureCrossLayer_two_factor (m + 1) (m + 1) p A B hm1 hm1 hA.le hB.le]
  have heq : (m + 2) * m + 1 = (m + 1) * (m + 1) := by ring
  have hnat : (m + 2) * m < (m + 1) * (m + 1) := by omega
  have hgap : ((m + 2 : ℕ) : ℝ) * (m : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hbase : 0 ≤ ((m + 2 : ℕ) : ℝ) * (m : ℝ) := by positivity
  have hfactor := Real.rpow_pos_of_pos (mul_pos hA hB) (1 / p)
  have hexp : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (inverse_parameter_bounds hp).2
  refine ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase hgap.le hexp) hfactor.le, ?_⟩
  intro hstrict
  have hp0 : 0 < p := zero_lt_one.trans hstrict
  have hexp_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hbase hgap hexp_pos) hfactor

end KColorable
