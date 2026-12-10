module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem boundaryYPoint_pos {c : ℕ} (hc : 1 < c) (s u : ℕ) :
    0 < boundaryYPoint c s u := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hcm : 0 < (c : ℝ) - 1 := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  unfold boundaryYPoint
  positivity

private theorem boundaryQ_bounds {c : ℕ} (hc : 1 < c) :
    0 ≤ boundaryQ c ∧ boundaryQ c ≤ 1 := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  unfold boundaryQ
  exact ⟨div_nonneg (by linarith) hc0.le, (div_le_iff₀ hc0).mpr (by linarith)⟩

private theorem boundaryBeta_bounds {c : ℕ} (hc : 1 < c) :
    0 ≤ boundaryBeta c ∧ boundaryBeta c ≤ 1 := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hd : (0 : ℝ) < (c : ℝ)^2 := by positivity
  have hsq : (1 : ℝ) ≤ (c : ℝ)^2 := by nlinarith [sq_nonneg ((c : ℝ) - 1)]
  have hi : 1 / (c : ℝ)^2 ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  unfold boundaryBeta
  exact ⟨sub_nonneg.mpr hi, sub_le_self _ (by positivity)⟩

theorem boundaryYPoint_succ {c s u : ℕ} (hc : 1 < c) (hu : u < s) :
    boundaryYPoint c s (u + 1) = boundaryYPoint c s u * boundaryQ c := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (c : ℝ) ≠ 0 := by linarith
  have hcp : (c : ℝ) + 1 ≠ 0 := by linarith
  have hcm : (c : ℝ) - 1 ≠ 0 := by linarith
  let L : ℝ := 1 / ((c : ℝ) + 1)
  let R : ℝ := (c : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) - 1))
  have hbase : L = R * boundaryQ c := by
    dsimp [L, R, boundaryQ]
    field_simp [hc0, hcp, hcm]
  have hs : s - u = s - (u + 1) + 1 := by omega
  change L^(u + 1) * R^(s - (u + 1)) = (L^u * R^(s - u)) * boundaryQ c
  rw [hs, pow_succ L u, pow_succ R (s - (u + 1))]
  linear_combination (L^u * R^(s - (u + 1))) * hbase

theorem boundaryYPoint_add {c s j v : ℕ} (hc : 1 < c) (hv : j + v ≤ s) :
    boundaryYPoint c s (j + v) = boundaryYPoint c s j * boundaryQ c ^ v := by
  revert hv
  induction v with
  | zero =>
    intro _
    simp
  | succ v ih =>
    intro hv
    have hlt : j + v < s := hv
    calc
      boundaryYPoint c s (j + v.succ) =
          boundaryYPoint c s (j + v) * boundaryQ c :=
        boundaryYPoint_succ (c := c) (s := s) (u := j + v) hc hlt
      _ = _ := by rw [ih hlt.le, pow_succ, mul_assoc]

theorem boundaryX_reflected {c s u : ℕ} (hc : 1 < c) (hu : u ≤ s) :
    boundaryX c s (s - u) = boundaryYPoint c s u * boundaryBeta c^(s - u) := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (c : ℝ) ≠ 0 := by linarith
  have hcp : (c : ℝ) + 1 ≠ 0 := by linarith
  have hcm : (c : ℝ) - 1 ≠ 0 := by linarith
  let R : ℝ := (c : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) - 1))
  have hbase : 1 / (c : ℝ) = R * boundaryBeta c := by
    dsimp [R, boundaryBeta]
    field_simp [hc0, hcp, hcm]
    ring
  calc
    boundaryX c s (s - u) = (R * boundaryBeta c) ^ (s - u) *
        (1 / ((c : ℝ) + 1)) ^ u := by
      unfold boundaryX
      rw [show s - (s - u) = u by omega, hbase]
    _ = ((1 / ((c : ℝ) + 1)) ^ u * R ^ (s - u)) * boundaryBeta c ^ (s - u) := by
      rw [mul_pow]
      ring
    _ = _ := rfl

theorem boundaryQ_le_beta_pow {c d : ℕ} (hc : 1 < c) (hd : d ≤ c) :
    boundaryQ c ≤ boundaryBeta c ^ d := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hdc : (d : ℝ) ≤ c := by exact_mod_cast hd
  have hb := (boundaryBeta_bounds hc).1
  unfold boundaryBeta at hb
  have h := bernoulli_lower (-(1 / (c : ℝ)^2)) (by linarith) d
  have hber : 1 - (d : ℝ) * (1 / (c : ℝ)^2) ≤ boundaryBeta c ^ d := by
    simpa only [boundaryBeta, sub_eq_add_neg, mul_neg] using h
  have hconst : 1 - (c : ℝ) * (1 / (c : ℝ)^2) = boundaryQ c := by
    unfold boundaryQ
    field_simp [hc0.ne']
  rw [← hconst]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hdc (by positivity)) 1) hber

theorem boundaryYPoint_antitone {c s i j : ℕ} (hc : 1 < c) (hij : i ≤ j) (hjs : j ≤ s) :
    boundaryYPoint c s j ≤ boundaryYPoint c s i := by
  have hv : i + (j - i) = j := by omega
  have h := boundaryYPoint_add (c := c) (s := s) (j := i) (v := j - i) hc (by omega)
  rw [hv] at h
  rw [h]
  have hq := boundaryQ_bounds hc
  have hp : boundaryQ c ^ (j - i) ≤ 1 := pow_le_one₀ hq.1 hq.2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    hp (boundaryYPoint_pos hc s i).le

private theorem boundary_head_orders {c s u j : ℕ} (hc : 1 < c) (hsc : s ≤ c)
    (huj : u < j) (hjs : j ≤ s) :
    boundaryYPoint c s j ≤ boundaryX c s (s - u) ∧
      boundaryYPoint c s j ≤ boundaryYPoint c s u := by
  refine ⟨?_, boundaryYPoint_antitone hc huj.le hjs⟩
  calc
    boundaryYPoint c s j ≤ boundaryYPoint c s (u + 1) :=
      boundaryYPoint_antitone hc (by omega) hjs
    _ = boundaryYPoint c s u * boundaryQ c := boundaryYPoint_succ hc (by omega)
    _ ≤ boundaryYPoint c s u * boundaryBeta c ^ (s - u) :=
      mul_le_mul_of_nonneg_left (boundaryQ_le_beta_pow hc (by omega)) (boundaryYPoint_pos hc s u).le
    _ = _ := (boundaryX_reflected hc (by omega)).symm

private theorem boundary_tail_orders {c s u j : ℕ} (hc : 1 < c) (hju : j ≤ u) (hus : u ≤ s) :
    boundaryX c s (s - u) ≤ boundaryYPoint c s j ∧
      boundaryYPoint c s u ≤ boundaryYPoint c s j := by
  have hy := boundaryYPoint_antitone hc hju hus
  have hb := boundaryBeta_bounds hc
  refine ⟨?_, hy⟩
  rw [boundaryX_reflected hc hus]
  have hp : boundaryBeta c ^ (s - u) ≤ 1 := pow_le_one₀ hb.1 hb.2
  have hbound := mul_le_mul_of_nonneg_left hp (boundaryYPoint_pos hc s u).le
  rw [mul_one] at hbound
  exact hbound.trans hy

private theorem reflected_boundary_sum (c s : ℕ) (T : ℝ) :
    (∑ v ∈ Finset.range (s - 1), boundaryA c s (v + 1) * min T (boundaryX c s (v + 1))) =
      ∑ v ∈ Finset.range (s - 1), boundaryA c s (v + 1) * min T (boundaryX c s (s - (v + 1))) := by
  let f (v : ℕ) := boundaryA c s (v + 1) * min T (boundaryX c s (v + 1))
  calc
    _ = ∑ v ∈ Finset.range (s - 1), f (s - 1 - 1 - v) := (Finset.sum_range_reflect f (s - 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvs := Finset.mem_range.mp hv
      have hindex : s - 1 - 1 - v + 1 = s - (v + 1) := by omega
      have hsym : s - (s - (v + 1)) = v + 1 := by omega
      simp only [f, hindex, boundaryA, hsym]
      ring

theorem boundary_identity : BoundaryIdentityGoal := by
  intro c s j hs hsc hj hjs
  have hc : 1 < c := by omega
  let T := boundaryYPoint c s j
  let F (v : ℕ) := boundaryA c s (v + 1) * min T (boundaryX c s (s - (v + 1))) -
    boundaryB c s (v + 1) * min T (boundaryYPoint c s (v + 1))
  have hH : boundaryH c s T = ∑ v ∈ Finset.range (s - 1), F v := by
    unfold boundaryH
    rw [reflected_boundary_sum, ← Finset.sum_sub_distrib]
  have hsplit : (∑ v ∈ Finset.range (s - 1), F v) =
      (∑ v ∈ Finset.range (j - 1), F v) + ∑ v ∈ Finset.range (s - j), F (j - 1 + v) := by
    have heq : j - 1 + (s - j) = s - 1 := by omega
    simpa only [heq] using Finset.sum_range_add F (j - 1) (s - j)
  have hhead : (∑ v ∈ Finset.range (j - 1), F v) =
       (∑ v ∈ Finset.range (j - 1), (boundaryA c s (v + 1) - boundaryB c s (v + 1))) * T := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hvj := Finset.mem_range.mp hv
    have ho := boundary_head_orders (c := c) (s := s) (u := v + 1) (j := j) hc hsc (by omega) hjs.le
    unfold F
    rw [min_eq_left (show T ≤ _ from ho.1), min_eq_left (show T ≤ _ from ho.2)]
    ring
  have htail : (∑ v ∈ Finset.range (s - j), F (j - 1 + v)) =
      (∑ v ∈ Finset.range (s - j), boundaryQ c ^ v *
        (boundaryA c s (j + v) * boundaryBeta c ^ (s - (j + v)) -
          boundaryB c s (j + v))) * T := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hvs := Finset.mem_range.mp hv
    have hindex : j - 1 + v + 1 = j + v := by omega
    have hfit : j + v ≤ s := by omega
    have ho := boundary_tail_orders (c := c) (s := s) (u := j + v) (j := j) hc (by omega) hfit
    unfold F
    rw [hindex, min_eq_right (show _ ≤ T from ho.1), min_eq_right (show _ ≤ T from ho.2),
      boundaryX_reflected hc hfit, boundaryYPoint_add hc hfit]
    change _ = _ * boundaryYPoint c s j
    ring
  change boundaryH c s T / T = correctedYFormula c s j
  apply (div_eq_iff (boundaryYPoint_pos hc s j).ne').mpr
  rw [hH, hsplit, hhead, htail]
  unfold correctedYFormula
  ring

end KColorable
