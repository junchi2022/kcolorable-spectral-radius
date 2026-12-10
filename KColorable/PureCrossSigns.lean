module

public import KColorable.PureCrossBoundaryPower
public import KColorable.PureCrossDecomposition
public import KColorable.RankTwoPower

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private def countSlope (c u d : ℝ) : ℝ := ((c + 1 - u) / (c + 1)) * (c / (c - d))

private theorem choose_up_count (n j : ℕ) (hj : j ≤ n + 1) :
    ((n + 1).choose j : ℝ) * ((n : ℝ) + 1 - j) = ((n : ℝ) + 1) * (n.choose j : ℝ) := by
  have hh : (n+1).choose j * ((n+1)-j) = (n+1) * n.choose j :=
    (Nat.choose_succ_right_eq (n+1) j).symm.trans (Nat.add_one_mul_choose_eq n j).symm
  simpa only [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℕ => (x : ℝ)) hh

private theorem boundary_count_ratio {c s u : ℕ} (hsc : s ≤ c) (hu : 1 ≤ u) (hus : u < s) :
    boundaryA c s u = boundaryB c s u * countSlope c u (s-u : ℕ) := by
  let d := s-u
  have hd : d < c := by dsimp [d]; omega
  have hc : 0 < c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hdR : (d : ℝ) < c := by exact_mod_cast hd
  have hcp : (c : ℝ) + 1 ≠ 0 := by linarith
  have hcm : c - 1 + 1 = c := by omega
  have hcR : ((c - 1 : ℕ) : ℝ) + 1 = c := by
    rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one, sub_add_cancel]
  have h₁ := choose_up_count c u (by omega)
  have h₂ := choose_up_count (c-1) d (by omega)
  rw [hcm, hcR] at h₂
  have hfirst : (c.choose u : ℝ) = ((c+1).choose u : ℝ) * (((c : ℝ)+1-u)/((c:ℝ)+1)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hcp).mpr
    linarith only [h₁]
  have hsecond : (c.choose d : ℝ) = ((c-1).choose d : ℝ) * ((c : ℝ)/((c : ℝ)-(d : ℝ))) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (sub_ne_zero.mpr hdR.ne')).mpr
    linarith only [h₂]
  change (c.choose u : ℝ) * (c.choose d : ℝ) =
    (((c+1).choose u : ℝ) * ((c-1).choose d : ℝ)) * countSlope c u d
  rw [hfirst, hsecond]
  unfold countSlope
  ring

private theorem countSlope_step {c u d : ℝ} (hc : 1 < c) (hu : 0 ≤ u) (huc : u ≤ c)
    (hd : 1 ≤ d) (hdc : d < c) :
    countSlope c (u+1) (d-1) * ((c+1)/(c-1)) ≤ countSlope c u d := by
  have hcp : 0 < c + 1 := by linarith
  have hcm : 0 < c - 1 := by linarith
  have hcd : 0 < c - d := by linarith
  have hcd' : 0 < c - (d-1) := by linarith
  have hineq : (c-u)/((c-(d-1))*(c-1)) ≤ (c+1-u)/((c+1)*(c-d)) := by
    apply (div_le_div_iff₀ (mul_pos hcd' hcm) (mul_pos hcp hcd)).mpr
    nlinarith only [mul_nonneg hu hcd.le, mul_nonneg (show 0 ≤ c+1-u by linarith) (sub_nonneg.mpr hd)]
  calc
    _ = c * ((c-u)/((c-(d-1))*(c-1))) := by
      unfold countSlope
      field_simp [hcp.ne', hcm.ne', hcd'.ne']
      ring
    _ ≤ c * ((c+1-u)/((c+1)*(c-d))) := mul_le_mul_of_nonneg_left hineq (by linarith)
    _ = _ := by
      unfold countSlope
      rw [div_mul_div_comm, ← mul_div_assoc, mul_comm c (c+1-u)]

private def momentRatio (c s u : ℕ) (α : ℝ) : ℝ :=
  countSlope c u (s-u : ℕ) * (boundaryX c s u / boundaryYPoint c s u) ^ α

private theorem boundary_X_positive {c : ℕ} (hc : 1 < c) (s u : ℕ) : 0 < boundaryX c s u := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  unfold boundaryX
  positivity

private theorem boundary_location_step {c s u : ℕ} (hc : 1 < c) (hus : u < s) :
    boundaryX c s (u+1) / boundaryYPoint c s (u+1) =
      (boundaryX c s u / boundaryYPoint c s u) * (((c : ℝ)+1)/((c : ℝ)-1)) := by
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc
  have hcp : (c : ℝ) + 1 ≠ 0 := by linarith
  have hc0 : (c : ℝ) ≠ 0 := by linarith
  have hx : boundaryX c s (u+1) = boundaryX c s u * (((c : ℝ)+1)/c) := by
    have hsplit : s-u = (s-(u+1))+1 := by omega
    unfold boundaryX
    rw [hsplit, pow_succ (1/(c : ℝ)) u, pow_succ (1/((c : ℝ)+1)) (s-(u+1))]
    have ha : (1/((c : ℝ)+1)) * (((c : ℝ)+1)/c) = 1/(c : ℝ) := by
      field_simp [hcp, hc0]
    linear_combination -(1/(c:ℝ))^u * (1/((c:ℝ)+1))^(s-(u+1)) * ha
  rw [hx, boundaryYPoint_succ hc hus]
  unfold boundaryQ
  rw [← div_mul_div_comm, div_div_div_cancel_right₀ hc0]

private theorem momentRatio_step {c s u : ℕ} {α : ℝ} (hs : 3 ≤ s) (hsc : s ≤ c)
    (hu : 1 ≤ u) (hus : u+1 < s) (ha : α ≤ 1) :
    momentRatio c s (u+1) α ≤ momentRatio c s u α := by
  have hc : 1 < c := by omega
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc
  have huR : (u : ℝ) ≤ c := by exact_mod_cast (show u ≤ c by omega)
  let d := s-u
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdc : d < c := by dsimp [d]; omega
  have hdcR : (d : ℝ) < c := by exact_mod_cast hdc
  have hdec : ((s-(u+1) : ℕ) : ℝ) = (d : ℝ)-1 := by
    rw [show s-(u+1) = d-1 by dsimp [d]; omega, Nat.cast_sub hd, Nat.cast_one]
  let K := ((c : ℝ)+1)/((c : ℝ)-1)
  have hK : 1 ≤ K := (le_div_iff₀ (by linarith : 0 < (c:ℝ)-1)).mpr (by linarith)
  have hp : K ^ α ≤ K := by
    calc
      _ ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK ha
      _ = K := Real.rpow_one K
  let R := boundaryX c s u / boundaryYPoint c s u
  have hR : 0 ≤ R := div_nonneg (boundary_X_positive hc s u).le (boundaryYPoint_pos hc s u).le
  have hc' : 0 ≤ countSlope c ((u:ℝ)+1) ((d:ℝ)-1) := by
    unfold countSlope
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  unfold momentRatio
  rw [boundary_location_step hc (by omega : u < s),
    Real.mul_rpow hR (zero_le_one.trans hK), Nat.cast_add, Nat.cast_one, hdec]
  change countSlope c ((u:ℝ)+1) ((d:ℝ)-1) * (R ^ α * K ^ α) ≤ countSlope c u d * R ^ α
  calc
    _ = (countSlope c ((u:ℝ)+1) ((d:ℝ)-1) * K ^ α) * R ^ α := by ring
    _ ≤ (countSlope c ((u:ℝ)+1) ((d:ℝ)-1) * K) * R ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc') (Real.rpow_nonneg hR _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (countSlope_step hcR (Nat.cast_nonneg u) huR hd0 hdcR) (Real.rpow_nonneg hR _)

private theorem positive_ray_of_ratio (N : ℕ) (W R : ℕ → ℝ) {Y : ℝ} (hY : 1 ≤ Y)
    (hW : ∀ i < N, 0 ≤ W i) (hR : ∀ i j : ℕ, i ≤ j → j < N → R j ≤ R i)
    (hbase : 0 < ∑ i ∈ Finset.range N, W i * (R i - 1)) :
    0 < ∑ i ∈ Finset.range N, (W i * (R i - 1)) * Y ^ (N-i) := by
  classical
  have hex : ∃ j : ℕ, j = N ∨ (j < N ∧ R j ≤ 1) := ⟨N, Or.inl rfl⟩
  let j := Nat.find hex
  have hj : j = N ∨ (j < N ∧ R j ≤ 1) := Nat.find_spec hex
  have ht (i : ℕ) (hi : i ∈ Finset.range N) :
      (W i * (R i - 1)) * Y ^ (N-j) ≤ (W i * (R i - 1)) * Y ^ (N-i) := by
    have hiN := Finset.mem_range.mp hi
    by_cases hij : i < j
    · have hg : 1 ≤ R i := by
        by_contra hn
        have hfind : j ≤ i := Nat.find_min' hex (Or.inr ⟨hiN, (lt_of_not_ge hn).le⟩)
        omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega : N-j ≤ N-i))
        (mul_nonneg (hW i hiN) (sub_nonneg.mpr hg))
    · have hji : j ≤ i := by omega
      have hgj : R j ≤ 1 := (hj.resolve_left (by omega)).2
      have hg := (hR j i hji hiN).trans hgj
      exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ hY (by omega : N-i ≤ N-j))
        (mul_nonpos_of_nonneg_of_nonpos (hW i hiN) (sub_nonpos.mpr hg))
  have hscaled := mul_pos hbase (pow_pos (zero_lt_one.trans_le hY) (N-j))
  rw [Finset.sum_mul] at hscaled
  exact hscaled.trans_le (Finset.sum_le_sum ht)

theorem boundary_scaled_sum_pos {c s : ℕ} {α Y : ℝ} (hs : 3 ≤ s) (hsc : s ≤ c)
    (_ha : 0 < α) (ha1 : α ≤ 1) (hY : 1 ≤ Y)
    (hbase : 0 < (∑ v ∈ Finset.range (s-1), boundaryA c s (v+1) * boundaryX c s (v+1)^α) -
      ∑ v ∈ Finset.range (s-1), boundaryB c s (v+1) * boundaryYPoint c s (v+1)^α) :
    0 < ∑ v ∈ Finset.range (s-1), (boundaryA c s (v+1) * boundaryX c s (v+1)^α -
      boundaryB c s (v+1) * boundaryYPoint c s (v+1)^α) * Y ^ (s-(v+1)) := by
  classical
  let N := s-1
  let W := fun v : ℕ => boundaryB c s (v+1) * boundaryYPoint c s (v+1)^α
  let R := fun v : ℕ => momentRatio c s (v+1) α
  have hc : 1 < c := by omega
  have hterm (v : ℕ) (hv : v < N) :
      boundaryA c s (v+1) * boundaryX c s (v+1)^α -
        boundaryB c s (v+1) * boundaryYPoint c s (v+1)^α = W v * (R v - 1) := by
    have hus : v+1<s := by dsimp only [N] at hv; omega
    have hy := boundaryYPoint_pos hc s (v+1)
    have hx := boundary_X_positive hc s (v+1)
    have hxy : boundaryYPoint c s (v+1) * (boundaryX c s (v+1) / boundaryYPoint c s (v+1)) =
        boundaryX c s (v+1) := by rw [mul_comm, div_mul_cancel₀ _ hy.ne']
    have hmul :
        (boundaryYPoint c s (v+1) * (boundaryX c s (v+1) / boundaryYPoint c s (v+1))) ^ α =
          boundaryYPoint c s (v+1) ^ α * (boundaryX c s (v+1) / boundaryYPoint c s (v+1)) ^ α :=
      Real.mul_rpow hy.le (div_nonneg hx.le hy.le)
    rw [hxy] at hmul
    dsimp only [W, R, momentRatio]
    rw [boundary_count_ratio hsc (by omega : 1 ≤ v+1) hus, hmul]
    ring
  have hW (i : ℕ) (_ : i<N) : 0 ≤ W i := by
    dsimp only [W, boundaryB]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (boundaryYPoint_pos hc s (i+1)).le _)
  have hR (i j : ℕ) (hij : i ≤ j) : j<N → R j ≤ R i := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      have hj' : j+1+1 < s := by dsimp only [N] at hj; omega
      exact (momentRatio_step hs hsc (by omega : 1 ≤ j+1) hj' ha1).trans (ih (by omega))
  have hbase' : 0 < ∑ i ∈ Finset.range N, W i * (R i - 1) := by
    rw [← Finset.sum_sub_distrib] at hbase
    have heq : (∑ i ∈ Finset.range N, (boundaryA c s (i+1) * boundaryX c s (i+1)^α -
        boundaryB c s (i+1) * boundaryYPoint c s (i+1)^α)) = ∑ i ∈ Finset.range N, W i * (R i - 1) :=
      Finset.sum_congr rfl (fun i hi => hterm i (Finset.mem_range.mp hi))
    exact hbase.trans_eq heq
  have h := positive_ray_of_ratio N W R hY hW hR hbase'
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [hterm i (Finset.mem_range.mp hi), show s-(i+1) = N-i by dsimp [N]; omega]

private theorem pure_cross_large_strict {m s : ℕ} {p A B : ℝ} (hs : 3 ≤ s)
    (hfit : s-1 ≤ m) (hlocal : LocalHypothesis m p A B) :
    pureCrossLayer (m+2) m s p A B < pureCrossLayer (m+1) (m+1) s p A B := by
  obtain ⟨_, hp, hA, hB, hratio⟩ := hlocal
  let c := m+1
  have hsc : s ≤ c := by dsimp only [c]; omega
  have hc : 1 < c := by omega
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hcp : 0 < (c : ℝ)+1 := by linarith
  have hrat : (c : ℝ)/((c:ℝ)+1) ≤ B/A := by
    dsimp only [c]
    rw [Nat.cast_add, Nat.cast_one, show (m:ℝ)+1+1 = m+2 by ring]
    exact hratio
  let D := (B/A) / ((c:ℝ)/((c:ℝ)+1))
  have hD : 1 ≤ D := (le_div_iff₀ (div_pos hc0 hcp)).mpr (by simpa only [one_mul] using hrat)
  have ha := inverse_parameter_bounds hp
  have hY : 1 ≤ D ^ (1/p) := by
    calc
      (1:ℝ) = D ^ (0:ℝ) := (Real.rpow_zero D).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD ha.1.le
  have h := boundary_scaled_sum_pos hs hsc ha.1 ha.2 hY (boundary_power_moment_pos hs hsc ha.1 ha.2)
  have hpos := mul_pos (Real.rpow_pos_of_pos hA ((s:ℝ)/p)) h
  rw [← pureCross_scaled_difference hc hA hB] at hpos
  have hsizes : c-1 = m := by dsimp [c]
  rw [hsizes] at hpos
  exact sub_pos.mp hpos

theorem pure_cross_of_one_sided (hOne : OneSidedLayerGoal) : PureCrossLayerGoal := by
  intro m s p A B hs hlocal
  by_cases hs2 : s = 2
  · subst s
    have h := pureCrossLayer_two_comparison m p A B hlocal
    refine ⟨h.1, ?_⟩
    intro _ hex
    have hne : p ≠ 1 := fun he => hex ⟨rfl, he⟩
    exact h.2 (lt_of_le_of_ne hlocal.2.1 hne.symm)
  · by_cases hfit : s-1 ≤ m
    · have h := pure_cross_large_strict (by omega : 3 ≤ s) hfit hlocal
      exact ⟨h.le, fun _ _ => h⟩
    · exact ⟨pureCrossLayer_le_of_small_block hOne m s p A B hs (by omega) hlocal,
        fun h _ => (hfit h).elim⟩

end KColorable
