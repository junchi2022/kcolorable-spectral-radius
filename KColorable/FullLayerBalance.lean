module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators
open Polynomial

namespace KColorable

private def rootFactor (α u : ℝ) : Polynomial ℝ := 1 + C (u ^ α) * X
private def CoeffLE (P Q : Polynomial ℝ) : Prop := ∀ i, P.coeff i ≤ Q.coeff i
private def CoeffNN (P : Polynomial ℝ) : Prop := ∀ i, 0 ≤ P.coeff i

private theorem rootFactor_pow_coeff (α u : ℝ) (N i : ℕ) :
    ((rootFactor α u) ^ N).coeff i = (N.choose i : ℝ) * (u ^ α) ^ i := by
  induction N generalizing i with
  | zero => cases i <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    have hexp : (rootFactor α u) ^ (n + 1) =
        (rootFactor α u) ^ n + ((rootFactor α u) ^ n * C (u ^ α)) * X := by
      rw [pow_succ]
      unfold rootFactor
      ring
    rw [hexp, coeff_add]
    cases i with
    | zero => simp [ih]
    | succ i =>
      rw [coeff_mul_X, coeff_mul_C, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem rootFactor_pow_nonneg {u : ℝ} (hu : 0 ≤ u) (α : ℝ) (n : ℕ) :
    CoeffNN (rootFactor α u ^ n) := by
  intro i
  rw [rootFactor_pow_coeff]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg hu _) _)

private theorem coeffNN_mul {P Q : Polynomial ℝ} (hP : CoeffNN P) (hQ : CoeffNN Q) :
    CoeffNN (P * Q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hP x.1) (hQ x.2))

private theorem coeffLE_mul {P Q R S : Polynomial ℝ} (hPQ : CoeffLE P Q) (hRS : CoeffLE R S)
    (hR : CoeffNN R) (hQ : CoeffNN Q) : CoeffLE (P * R) (Q * S) := by
  intro i
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul (hPQ x.1) (hRS x.2) (hR x.2) (hQ x.1))

private theorem coeffLE_pow {P Q : Polynomial ℝ} (hPQ : CoeffLE P Q)
    (hP : CoeffNN P) (hQ : CoeffNN Q) (n : ℕ) : CoeffLE (P ^ n) (Q ^ n) := by
  have hnQ (k : ℕ) : CoeffNN (Q ^ k) := by
    induction k with
    | zero => intro i; cases i <;> simp [Polynomial.coeff_one]
    | succ k ih => rw [pow_succ]; exact coeffNN_mul ih hQ
  induction n with
  | zero => intro i; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeffLE_mul ih hPQ hP (hnQ k)

private theorem root_pair_coordinates {α u v c d : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hu : 0 ≤ u) (huc : u ≤ c) (hcv : c ≤ v) (hsum : c + d = u + v) :
    u ^ α + v ^ α ≤ c ^ α + d ^ α ∧ u ^ α * v ^ α ≤ c ^ α * d ^ α := by
  have huv := huc.trans hcv
  have hd : 0 ≤ d := by linarith
  have hv := hu.trans huv
  constructor
  · rcases eq_or_lt_of_le huv with he | he
    · have hc : c = u := by linarith
      have hde : d = v := by linarith
      rw [hc, hde]
    · let t := (c - u) / (v - u)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr huc) (sub_nonneg.mpr huv)
      have ht1 : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith)
      have htMul : t * (v - u) = c - u := div_mul_cancel₀ _ (sub_ne_zero.mpr he.ne')
      have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hf := Real.concaveOn_rpow hα hα'
      have h1 := hf.2 hu hv ht' ht (show (1 - t) + t = 1 by ring)
      have h2 := hf.2 hu hv ht ht' (show t + (1 - t) = 1 by ring)
      change (1 - t) * u ^ α + t * v ^ α ≤ ((1 - t) * u + t * v) ^ α at h1
      change t * u ^ α + (1 - t) * v ^ α ≤ (t * u + (1 - t) * v) ^ α at h2
      rw [show (1 - t) * u + t * v = c by linarith only [htMul]] at h1
      rw [show t * u + (1 - t) * v = d by linarith only [htMul, hsum]] at h2
      linarith only [h1, h2]
  · rw [← Real.mul_rpow hu hv, ← Real.mul_rpow (hu.trans huc) hd]
    apply Real.rpow_le_rpow (mul_nonneg hu hv) _ hα
    have hde : d = u + v - c := by linarith
    rw [hde]
    nlinarith only [mul_nonneg (sub_nonneg.mpr huc) (sub_nonneg.mpr hcv)]

private theorem pair_root_factor_le {α u v c d : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hu : 0 ≤ u) (huc : u ≤ c) (hcv : c ≤ v) (hsum : c + d = u + v) :
    CoeffLE (rootFactor α u * rootFactor α v) (rootFactor α c * rootFactor α d) := by
  obtain ⟨hs, hp⟩ := root_pair_coordinates hα hα' hu huc hcv hsum
  have hexp (a b : ℝ) : rootFactor α a * rootFactor α b =
      1 + monomial 1 (a ^ α + b ^ α) + monomial 2 (a ^ α * b ^ α) := by
    simp only [rootFactor, ← C_mul_X_pow_eq_monomial, map_add, map_mul, pow_one]
    ring
  intro i
  rw [hexp, hexp]
  simp only [coeff_add, coeff_monomial]
  split_ifs <;> linarith

private theorem rootFactor_nn {u : ℝ} (hu : 0 ≤ u) (α : ℝ) : CoeffNN (rootFactor α u) := by
  simpa only [pow_one] using rootFactor_pow_nonneg hu α 1

private theorem average_repeated_root (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (n : ℕ) {u v q : ℝ} (hu : 0 ≤ u) (huq : u ≤ q) (hqv : q ≤ v)
    (havg : u + (n : ℝ) * v = ((n : ℝ) + 1) * q) :
    CoeffLE (rootFactor α u * rootFactor α v ^ n) (rootFactor α q ^ (n + 1)) := by
  induction n generalizing u with
  | zero =>
    have hueq : u = q := by simpa using havg
    intro i
    simp [hueq]
  | succ n ih =>
    rw [Nat.cast_succ] at havg
    let w := u + v - q
    have huw : u ≤ w := by dsimp [w]; linarith
    have hw : 0 ≤ w := hu.trans huw
    have havg' : w + (n : ℝ) * v = ((n : ℝ) + 1) * q := by
      dsimp only [w]
      linarith only [havg]
    have hwq : w ≤ q := by
      nlinarith only [havg', mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sub_nonneg.mpr hqv)]
    have hpair := pair_root_factor_le hα hα' hu huw (hwq.trans hqv)
      (show w + q = u + v by dsimp only [w]; ring)
    have hmid := coeffLE_mul hpair (fun _ => le_rfl : CoeffLE (rootFactor α v ^ n) (rootFactor α v ^ n))
      (rootFactor_pow_nonneg ((hu.trans huq).trans hqv) α n)
      (coeffNN_mul (rootFactor_nn hw α) (rootFactor_nn (hu.trans huq) α))
    have hih : CoeffLE (rootFactor α w * rootFactor α v ^ n) (rootFactor α q ^ (n + 1)) := by
      apply ih <;> assumption
    have hend := coeffLE_mul hih (fun _ => le_rfl : CoeffLE (rootFactor α q) (rootFactor α q))
      (rootFactor_nn (hu.trans huq) α) (rootFactor_pow_nonneg (hu.trans huq) α (n + 1))
    intro i
    calc
      _ = ((rootFactor α u * rootFactor α v) * rootFactor α v ^ n).coeff i := by
        apply congrArg (fun P : Polynomial ℝ => P.coeff i)
        rw [pow_succ (rootFactor α v) n]
        ring
      _ ≤ ((rootFactor α w * rootFactor α q) * rootFactor α v ^ n).coeff i := hmid i
      _ = ((rootFactor α w * rootFactor α v ^ n) * rootFactor α q).coeff i := by rw [mul_right_comm]
      _ ≤ ((rootFactor α q ^ (n + 1)) * rootFactor α q).coeff i := hend i
      _ = _ := by rw [pow_succ (rootFactor α q) (n + 1)]

private theorem fullLayer_as_coeff (N M s : ℕ) (p A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    fullLayer N M s p A B =
      (rootFactor (1 / p) (A / N) ^ N * rootFactor (1 / p) (B / M) ^ M).coeff s := by
  have hpow {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
      (z ^ (1 / p)) ^ j = z ^ ((j : ℝ) / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    congr 1
    ring
  rw [fullLayer, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootFactor_pow_coeff, rootFactor_pow_coeff,
    hpow (div_nonneg hA (Nat.cast_nonneg N)), hpow (div_nonneg hB (Nat.cast_nonneg M))]
  ring

theorem full_layer_balance : FullLayerGoal := by
  intro m s p A B h
  obtain ⟨hm, hp, hA, hB, hratio⟩ := h
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 : 0 < (m : ℝ) + 1 := by linarith
  have h2 : 0 < (m : ℝ) + 2 := by linarith
  let α := 1 / p
  have hα : 0 ≤ α := div_nonneg zero_le_one (by linarith)
  have hα' : α ≤ 1 := (div_le_iff₀ (by linarith : 0 < p)).mpr (by linarith)
  let u := A / ((m : ℝ) + 2)
  let v := B / (m : ℝ)
  let U := A / ((m : ℝ) + 1)
  let V := B / ((m : ℝ) + 1)
  let q := (u + B) / ((m : ℝ) + 1)
  have hu : 0 ≤ u := div_nonneg hA.le h2.le
  have huU : u ≤ U := (div_le_div_iff₀ h2 h1).mpr (by linarith)
  have huV : u ≤ V := (div_le_div_iff₀ h2 h1).mpr (by
    have he := (div_le_div_iff₀ h2 hA).mp hratio
    linarith only [he])
  have hVv : V ≤ v := (div_le_div_iff₀ h1 hm0).mpr (by linarith)
  have hv : 0 ≤ v := (hu.trans huV).trans hVv
  have hsum : U + V = u + q := by
    dsimp only [U, V, q, u]
    field_simp [h1.ne', h2.ne']
    ring
  have hUq : U ≤ q := by linarith only [hsum, huV]
  have huq := huU.trans hUq
  have hBv : B = (m : ℝ) * v := by
    calc
      B = B / (m : ℝ) * m := (div_mul_cancel₀ _ hm0.ne').symm
      _ = _ := mul_comm _ _
  have hqv : q ≤ v := (div_le_iff₀ h1).mpr (by linarith only [hBv, huV.trans hVv])
  have havg : u + (m : ℝ) * v = ((m : ℝ) + 1) * q := by
    calc
      u + (m : ℝ) * v = u + B := by rw [← hBv]
      _ = q * ((m : ℝ) + 1) := (div_mul_cancel₀ _ h1.ne').symm
      _ = _ := mul_comm _ _
  have hav := average_repeated_root α hα hα' m hu huq hqv havg
  have hpass := coeffLE_mul (fun _ => le_rfl : CoeffLE (rootFactor α u ^ (m + 1)) (rootFactor α u ^ (m + 1))) hav
    (coeffNN_mul (rootFactor_nn hu α) (rootFactor_pow_nonneg hv α m))
    (rootFactor_pow_nonneg hu α (m + 1))
  have hpairs := pair_root_factor_le hα hα' hu huU hUq hsum
  have hnew := coeffLE_pow hpairs
    (coeffNN_mul (rootFactor_nn hu α) (rootFactor_nn (hu.trans huq) α))
    (coeffNN_mul (rootFactor_nn (hu.trans huU) α) (rootFactor_nn (hu.trans huV) α)) (m + 1)
  rw [fullLayer_as_coeff _ _ _ _ _ _ hA.le hB.le, fullLayer_as_coeff _ _ _ _ _ _ hA.le hB.le]
  push_cast
  change (rootFactor α u ^ (m + 2) * rootFactor α v ^ m).coeff s ≤
    (rootFactor α U ^ (m + 1) * rootFactor α V ^ (m + 1)).coeff s
  calc
    _ = (rootFactor α u ^ (m + 1) * (rootFactor α u * rootFactor α v ^ m)).coeff s := by
      rw [pow_succ (rootFactor α u) (m + 1), mul_assoc]
    _ ≤ (rootFactor α u ^ (m + 1) * rootFactor α q ^ (m + 1)).coeff s := hpass s
    _ = ((rootFactor α u * rootFactor α q) ^ (m + 1)).coeff s := by rw [mul_pow]
    _ ≤ ((rootFactor α U * rootFactor α V) ^ (m + 1)).coeff s := hnew s
    _ = _ := by rw [mul_pow]

end KColorable
