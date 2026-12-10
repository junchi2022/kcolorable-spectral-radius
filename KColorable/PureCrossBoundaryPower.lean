module

public import KColorable.BoundaryEstimatePoints
public import KColorable.BoundaryInterpolation
public import KColorable.StopLossPower

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem boundary_power_moment_pos {c s : ℕ} {α : ℝ}
    (hs : 3 ≤ s) (hsc : s ≤ c) (ha : 0 < α) (ha1 : α ≤ 1) :
    0 < (∑ v ∈ Finset.range (s - 1), boundaryA c s (v + 1) * boundaryX c s (v + 1) ^ α) -
      ∑ v ∈ Finset.range (s - 1), boundaryB c s (v + 1) * boundaryYPoint c s (v + 1) ^ α := by
  have hc : 1 < c := by omega
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  let A (i : Fin (s - 1)) := boundaryA c s (i.val + 1)
  let x (i : Fin (s - 1)) := boundaryX c s (i.val + 1)
  let B (i : Fin (s - 1)) := boundaryB c s (i.val + 1)
  let y (i : Fin (s - 1)) := boundaryYPoint c s (i.val + 1)
  have hA (i : Fin (s - 1)) : 0 < A i ∧ 0 < x i := by
    have hi := i.isLt
    have hl : 0 < (c.choose (i.val + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i.val + 1 ≤ c)
    have hr : 0 < (c.choose (s - (i.val + 1)) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : s - (i.val + 1) ≤ c)
    refine ⟨mul_pos hl hr, ?_⟩
    dsimp only [x, boundaryX]
    positivity
  have hB (i : Fin (s - 1)) : 0 < B i ∧ 0 < y i := by
    have hi := i.isLt
    have hl : 0 < ((c + 1).choose (i.val + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : i.val + 1 ≤ c + 1)
    have hr : 0 < ((c - 1).choose (s - (i.val + 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s - (i.val + 1) ≤ c - 1)
    exact ⟨mul_pos hl hr, boundaryYPoint_pos hc s (i.val + 1)⟩
  have ht (T : ℝ) : truncatedDifference A x B y T = boundaryH c s T := by
    exact congrArg₂ (fun a b : ℝ => a - b)
      (Fin.sum_univ_eq_sum_range (fun v => boundaryA c s (v + 1) * min T (boundaryX c s (v + 1))) (s - 1))
      (Fin.sum_univ_eq_sum_range (fun v => boundaryB c s (v + 1) * min T (boundaryYPoint c s (v + 1))) (s - 1))
  have hm (γ : ℝ) : momentDifference A x B y γ =
      (∑ v ∈ Finset.range (s - 1), boundaryA c s (v + 1) * boundaryX c s (v + 1) ^ γ) -
      ∑ v ∈ Finset.range (s - 1), boundaryB c s (v + 1) * boundaryYPoint c s (v + 1) ^ γ := by
    exact congrArg₂ (fun a b : ℝ => a - b)
      (Fin.sum_univ_eq_sum_range (fun v => boundaryA c s (v + 1) * boundaryX c s (v + 1) ^ γ) (s - 1))
      (Fin.sum_univ_eq_sum_range (fun v => boundaryB c s (v + 1) * boundaryYPoint c s (v + 1) ^ γ) (s - 1))
  rw [← hm α]
  have hknots : BoundaryEstimateGoal := boundary_estimate_of_points
    (fun hs' hsc' hj hjs => boundary_point_positive hs' hsc' hj hjs)
  obtain ⟨hn, hp⟩ := hknots c s hs hsc
  let T := boundaryYPoint c s 1
  have hT : 0 < T := boundaryYPoint_pos hc s 1
  have hw : 0 < truncatedDifference A x B y T := by rw [ht]; exact hp
  rcases lt_or_eq_of_le ha1 with hlt | heq
  · apply (stop_loss_power (s - 1) (s - 1) A x B y α ha hlt hA hB
      (fun t ht' => (ht t).symm ▸ hn t ht')).2
    exact ⟨T, hT, hw⟩
  · subst α
    have hyr (i : Fin (s - 1)) : y i ≤ T := by
      have hi := i.isLt
      exact boundaryYPoint_antitone (c := c) (s := s) (i := 1) (j := i.val + 1) hc (by omega) (by omega)
    have hleft : (∑ i, A i * min T (x i)) ≤ ∑ i, A i * x i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right T (x i)) (hA i).1.le
    have hright : (∑ i, B i * min T (y i)) = ∑ i, B i * y i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [min_eq_right (hyr i)]
    unfold truncatedDifference at hw
    rw [hright] at hw
    unfold momentDifference
    simp only [Real.rpow_one]
    exact hw.trans_le (sub_le_sub_right hleft _)

private theorem weighted_base_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u d : ℕ) (α : ℝ) :
    (x ^ u * y ^ d) ^ α = x ^ ((u : ℝ) * α) * y ^ ((d : ℝ) * α) := by
  rw [Real.mul_rpow (pow_nonneg hx u) (pow_nonneg hy d), Real.rpow_mul hx, Real.rpow_mul hy,
    Real.rpow_natCast, Real.rpow_natCast]

private theorem homogeneous_boundary_term {A D x y : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {u d s : ℕ} (hus : u + d = s) (p : ℝ) :
    (A * x) ^ ((u : ℝ) / p) * ((A * D) * y) ^ ((d : ℝ) / p) =
      A ^ ((s : ℝ) / p) * (x ^ u * y ^ d) ^ (1 / p) * (D ^ (1 / p)) ^ d := by
  have hsum : (u : ℝ) / p + (d : ℝ) / p = (s : ℝ) / p := by
    rw [← add_div]
    exact congrArg (fun z : ℝ => z / p) (by exact_mod_cast hus)
  have hDpow : (D ^ (1 / p)) ^ d = D ^ ((d : ℝ) / p) := by
    calc
      _ = (D ^ (1 / p)) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      _ = D ^ ((1 / p) * (d : ℝ)) := (Real.rpow_mul hD _ _).symm
      _ = _ := congrArg (fun z : ℝ => D ^ z) (by ring)
  rw [Real.mul_rpow hA.le hx, Real.mul_rpow (mul_nonneg hA.le hD) hy, Real.mul_rpow hA.le hD,
    weighted_base_power hx hy, hDpow, ← hsum, Real.rpow_add hA]
  have hU : (u : ℝ) * (1 / p) = (u : ℝ) / p := by ring
  have hV : (d : ℝ) * (1 / p) = (d : ℝ) / p := by ring
  rw [hU, hV]
  ring

theorem pureCross_scaled_difference {c s : ℕ} {p A B : ℝ} (hc : 1 < c) (hA : 0 < A) (hB : 0 < B) :
    pureCrossLayer c c s p A B - pureCrossLayer (c + 1) (c - 1) s p A B =
      A ^ ((s : ℝ) / p) * ∑ v ∈ Finset.range (s - 1),
        (boundaryA c s (v + 1) * boundaryX c s (v + 1) ^ (1 / p) -
          boundaryB c s (v + 1) * boundaryYPoint c s (v + 1) ^ (1 / p)) *
          (((B / A) / ((c : ℝ) / ((c : ℝ) + 1))) ^ (1 / p)) ^ (s - (v + 1)) := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hcp : 0 < (c : ℝ) + 1 := by linarith
  have hcm : 0 < (c : ℝ) - 1 := by linarith
  let D := (B / A) / ((c : ℝ) / ((c : ℝ) + 1))
  have hρ : 0 < (c : ℝ) / ((c : ℝ) + 1) := div_pos hc0 hcp
  have hD : 0 < D := div_pos (div_pos hB hA) hρ
  have hDρ : D * ((c : ℝ) / ((c : ℝ) + 1)) = B / A := div_mul_cancel₀ _ hρ.ne'
  have hmass : (A * D) * ((c : ℝ) / ((c : ℝ) + 1)) = B := by
    calc
      _ = (D * ((c : ℝ) / ((c : ℝ) + 1))) * A := by ring
      _ = B := by rw [hDρ, div_mul_cancel₀ _ hA.ne']
  have hlo : B / (c : ℝ) = (A * D) * (1 / ((c : ℝ) + 1)) := by
    apply (div_eq_iff hc0.ne').mpr
    calc
      B = (A * D) * ((c : ℝ) / ((c : ℝ) + 1)) := hmass.symm
      _ = _ := by ring
  have hhi : B / ((c : ℝ) - 1) = (A * D) * ((c : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) - 1))) := by
    apply (div_eq_iff hcm.ne').mpr
    calc
      B = (A * D) * ((c : ℝ) / ((c : ℝ) + 1)) := hmass.symm
      _ = ((A * D) * (((c : ℝ) / ((c : ℝ) + 1)) / ((c : ℝ) - 1))) * ((c : ℝ) - 1) := by
        rw [mul_assoc (A * D) (((c : ℝ) / ((c : ℝ) + 1)) / ((c : ℝ) - 1)) ((c : ℝ) - 1),
          div_mul_cancel₀ _ hcm.ne']
      _ = _ := by rw [div_div (c : ℝ) ((c : ℝ) + 1) ((c : ℝ) - 1)]
  unfold pureCrossLayer
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.mp hv
  let u := v + 1
  let d := s - u
  have hus : u + d = s := by dsimp only [u, d]; omega
  have hnew := homogeneous_boundary_term hA hD.le (show 0 ≤ 1 / (c : ℝ) by positivity)
    (show 0 ≤ 1 / ((c : ℝ) + 1) by positivity) hus p
  have hold := homogeneous_boundary_term hA hD.le (show 0 ≤ 1 / ((c : ℝ) + 1) by positivity)
    (show 0 ≤ (c : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) - 1)) by positivity) hus p
  have hnu : A / (c : ℝ) = A * (1 / (c : ℝ)) := by ring
  have hou : A / ((c : ℝ) + 1) = A * (1 / ((c : ℝ) + 1)) := by ring
  rw [← hnu, ← hlo] at hnew
  rw [← hou, ← hhi] at hold
  change boundaryA c s u * (A / (c : ℝ)) ^ ((u : ℝ) / p) * (B / (c : ℝ)) ^ ((d : ℝ) / p) -
    boundaryB c s u * (A / ((c + 1 : ℕ) : ℝ)) ^ ((u : ℝ) / p) *
      (B / ((c - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / p) = _
  have hcPlus : ((c + 1 : ℕ) : ℝ) = (c : ℝ) + 1 := by simp
  have hcMinus : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_one]
  rw [hcPlus, hcMinus]
  change (A / (c : ℝ)) ^ ((u : ℝ) / p) * (B / (c : ℝ)) ^ ((d : ℝ) / p) =
    A ^ ((s : ℝ) / p) * boundaryX c s u ^ (1 / p) * (D ^ (1 / p)) ^ d at hnew
  change (A / ((c : ℝ) + 1)) ^ ((u : ℝ) / p) * (B / ((c : ℝ) - 1)) ^ ((d : ℝ) / p) =
    A ^ ((s : ℝ) / p) * boundaryYPoint c s u ^ (1 / p) * (D ^ (1 / p)) ^ d at hold
  change _ = A ^ ((s : ℝ) / p) *
    ((boundaryA c s u * boundaryX c s u ^ (1 / p) -
      boundaryB c s u * boundaryYPoint c s u ^ (1 / p)) * (D ^ (1 / p)) ^ d)
  linear_combination (boundaryA c s u) * hnew - (boundaryB c s u) * hold

theorem pureCross_boundary_strict {c s : ℕ} {p : ℝ} (hs : 3 ≤ s) (hsc : s ≤ c) (hp : 1 ≤ p) :
    pureCrossLayer (c + 1) (c - 1) s p 1 ((c : ℝ) / ((c : ℝ) + 1)) <
      pureCrossLayer c c s p 1 ((c : ℝ) / ((c : ℝ) + 1)) := by
  have hc : 1 < c := by omega
  have hc' : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hρ : 0 < (c : ℝ) / ((c : ℝ) + 1) := div_pos hc' (by positivity)
  have hp' : 0 < p := by linarith
  have ha : 0 < 1 / p := one_div_pos.mpr hp'
  have ha' : 1 / p ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
  have he := pureCross_scaled_difference (s := s) (p := p) hc zero_lt_one hρ
  simp only [div_one, div_self hρ.ne', Real.one_rpow, one_pow, mul_one, one_mul] at he
  rw [Finset.sum_sub_distrib] at he
  exact sub_pos.mp ((boundary_power_moment_pos hs hsc ha ha').trans_eq he.symm)

end KColorable
