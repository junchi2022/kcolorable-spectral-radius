module

public import Mathlib

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem averaging_gain_identity (A B C D u v : ℝ) :
    (A * ((u + v) / 2) + B * ((u + v) / 2) +
      C * ((u + v) / 2) * ((u + v) / 2) + D) -
      (A * u + B * v + C * u * v + D) =
        (u - v) * (B - A) / 2 + C * (u - v) ^ 2 / 4 := by
  ring

theorem averaging_gain_pos {A B C u v : ℝ}
    (hAB : A ≤ B) (hC : 0 < C) (huv : v < u) :
    0 < (u - v) * (B - A) / 2 + C * (u - v) ^ 2 / 4 := by
  have hfirst : 0 ≤ (u - v) * (B - A) / 2 := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr hAB))
      (by norm_num)
  have hsquare : 0 < (u - v) ^ 2 := pow_pos (sub_pos.mpr huv) 2
  have hlast : 0 < C * (u - v) ^ 2 / 4 :=
    div_pos (mul_pos hC hsquare) (by norm_num)
  linarith

theorem paired_switch_identity (A B uA uB vA vB : ℝ) :
    (A * vA * uB + B * vB * uA) -
      (A * uA * vB + B * uB * vA) =
        (A - B) * (vA * uB - vB * uA) := by
  ring

theorem paired_switch_pos_of_factors {A B U V : ℝ}
    (hAB : B < A) (hUV : V < U) : 0 < (A - B) * (U - V) :=
  mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hUV)

theorem one_sided_gain {F Fnew D Dnew : ℝ}
    (hF : F ≤ Fnew) (hD : Dnew ≤ D) : F - D ≤ Fnew - Dnew := by
  linarith

theorem old_new_size_sum (m : ℕ) : (m + 2) + m = (m + 1) + (m + 1) := by
  omega

theorem gap_two_square_gain (m : ℝ) : (m + 1) ^ 2 - m * (m + 2) = 1 := by
  ring

theorem leading_bracket_identity (c s q : ℝ) :
    (s - 2) * q - (c - s + 1) * (1 - q) =
      (c - 1) * q - (c - s + 1) := by
  ring

def prefixSum (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), d i

theorem prefixSum_succ (d : ℕ → ℝ) (n : ℕ) :
    prefixSum d (n + 1) = prefixSum d n + d (n + 1) := by
  exact Finset.sum_range_succ d (n + 1)

theorem telescoping_range (a : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (a (i + 1) - a i)) = a N - a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem abel_range (d : ℕ → ℝ) (q : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), d i * q ^ i) =
      prefixSum d N * q ^ N + (1 - q) *
        ∑ i ∈ Finset.range N, prefixSum d i * q ^ i := by
  induction N with
  | zero => simp [prefixSum]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, prefixSum_succ,
        Finset.sum_range_succ]
      simp only [pow_succ]
      ring

theorem sum_strict_of_one_strict {ι : Type*} (S : Finset ι)
    (f g : ι → ℝ) (h : ∀ i ∈ S, f i ≤ g i)
    (hstrict : ∃ i ∈ S, f i < g i) :
    ∑ i ∈ S, f i < ∑ i ∈ S, g i := by
  exact Finset.sum_lt_sum h hstrict

theorem bernoulli_lower (u : ℝ) (hu : -1 ≤ u) (N : ℕ) :
    1 + (N : ℝ) * u ≤ (1 + u) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hbase : 0 ≤ 1 + u := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih hbase
      have hsq := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg u)
      rw [pow_succ]
      push_cast
      nlinarith

end KColorable
