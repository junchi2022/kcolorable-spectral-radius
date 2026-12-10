module

public import KColorable.ColorDecomposition
public import KColorable.RealPowers
public import KColorable.LocalDefinitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem sum_constant_on_color {n k : ℕ} (color : Fin n → Fin k) (c : Fin k) (d : ℝ) :
    (∑ v : Fin n, if color v = c then d else 0) = (classSize color c : ℝ) * d := by
  classical
  calc
    _ = ∑ _v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => color v = c), d := by
      rw [Finset.sum_filter]
    _ = _ := by
      simp only [classSize, Finset.sum_const, nsmul_eq_mul]

theorem switchedVector_preserves_lpMass {n k : ℕ} (color : Fin n → Fin k)
    (i j : Fin k) (a b t : ℝ) (x : Fin n → ℝ) (hij : i ≠ j)
    (hi : 0 < classSize color i) (hj : 0 < classSize color j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (hxi : ∀ v, color v = i → x v = a) (hxj : ∀ v, color v = j → x v = b) :
    lpMass t (switchedVector color i j a b t x) = lpMass t x := by
  classical
  let N : ℝ := classSize color i
  let M : ℝ := classSize color j
  let A := (M * b ^ t / N) ^ (1 / t)
  let B := (N * a ^ t / M) ^ (1 / t)
  let y := switchedVector color i j a b t x
  have hN : 0 < N := by
    change 0 < (classSize color i : ℝ)
    exact_mod_cast hi
  have hM : 0 < M := by
    change 0 < (classSize color j : ℝ)
    exact_mod_cast hj
  have hU := mul_nonneg hN.le (Real.rpow_nonneg ha t)
  have hV := mul_nonneg hM.le (Real.rpow_nonneg hb t)
  have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg hV hN.le) _
  have hB : 0 ≤ B := Real.rpow_nonneg (div_nonneg hU hM.le) _
  have hAblock : N * A ^ t = M * b ^ t :=
    block_root_mass hN hV (zero_lt_one.trans_le ht).ne'
  have hBblock : M * B ^ t = N * a ^ t :=
    block_root_mass hM hU (zero_lt_one.trans_le ht).ne'
  have hterm (v : Fin n) : |y v| ^ t - |x v| ^ t =
      (if color v = i then A ^ t - a ^ t else 0) +
        (if color v = j then B ^ t - b ^ t else 0) := by
    have hy : y v = (if color v = i then A else if color v = j then B else x v) := rfl
    rw [hy]
    by_cases hvi : color v = i
    · have hvj : color v ≠ j := fun h => hij (hvi.symm.trans h)
      simp only [ite_eq_left hvi, ite_eq_right hvj, hxi v hvi, abs_of_nonneg hA, abs_of_nonneg ha,
        add_zero]
    · by_cases hvj : color v = j
      · simp only [ite_eq_right hvi, ite_eq_left hvj, hxj v hvj, abs_of_nonneg hB, abs_of_nonneg hb,
          zero_add]
      · simp only [ite_eq_right hvi, ite_eq_right hvj, sub_self, add_zero]
  apply sub_eq_zero.mp
  calc
    lpMass t y - lpMass t x = ∑ v : Fin n, (|y v| ^ t - |x v| ^ t) :=
      by simp only [Finset.sum_sub_distrib, lpMass]
    _ = ∑ v : Fin n, ((if color v = i then A ^ t - a ^ t else 0) +
          (if color v = j then B ^ t - b ^ t else 0)) :=
      Finset.sum_congr rfl (fun v _ => hterm v)
    _ = N * (A ^ t - a ^ t) + M * (B ^ t - b ^ t) := by
      rw [Finset.sum_add_distrib, sum_constant_on_color, sum_constant_on_color]
    _ = 0 := by linear_combination hAblock + hBblock

end KColorable
