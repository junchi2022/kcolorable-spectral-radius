module

public import KColorable.BoundaryNormalized

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def boundaryFlux (c s u : ℕ) : ℝ :=
  (c.choose u : ℝ) * ((c - 1).choose (s - u - 1) : ℝ)

theorem boundary_difference_succ {c s v : ℕ} (hc : 0 < c) (hv : v + 1 < s) :
    boundaryA c s (v + 1) - boundaryB c s (v + 1) =
      boundaryFlux c s (v + 1) - boundaryFlux c s v := by
  have hC : c - 1 + 1 = c := by omega
  have hS : s - (v + 1) - 1 + 1 = s - (v + 1) := by omega
  have hA0 := Nat.choose_succ_succ (c - 1) (s - (v + 1) - 1)
  simp only [Nat.succ_eq_add_one, hC, hS] at hA0
  have hA : (c.choose (s - (v + 1)) : ℝ) =
      ((c - 1).choose (s - (v + 1) - 1) : ℝ) + ((c - 1).choose (s - (v + 1)) : ℝ) := by
    exact_mod_cast hA0
  have hB : ((c + 1).choose (v + 1) : ℝ) = (c.choose v : ℝ) + (c.choose (v + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ c v
  have hidx : s - v - 1 = s - (v + 1) := by omega
  unfold boundaryA boundaryB boundaryFlux
  rw [hA, hB, hidx]
  ring

theorem boundary_flux_weight {c s u : ℕ} (hc : 0 < c) (hu : u < s) :
    (c : ℝ) * boundaryFlux c s u = ((s - u : ℕ) : ℝ) * boundaryA c s u := by
  have hC : c - 1 + 1 = c := by omega
  have hS : s - u - 1 + 1 = s - u := by omega
  have hz := Nat.add_one_mul_choose_eq (c - 1) (s - u - 1)
  simp only [hC, hS] at hz
  have h : (c : ℝ) * ((c - 1).choose (s - u - 1) : ℝ) =
      (c.choose (s - u) : ℝ) * ((s - u : ℕ) : ℝ) := by exact_mod_cast hz
  unfold boundaryFlux boundaryA
  linear_combination (c.choose u : ℝ) * h

private theorem boundary_Q_eq_sub {c : ℕ} (hc : 0 < c) :
    boundaryQ c = 1 - 1 / (c : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold boundaryQ
  field_simp [hc'.ne']

private theorem boundary_loss_bernoulli {c : ℕ} (hc : 1 < c) (t : ℕ) :
    1 - (t : ℝ) / (c : ℝ)^2 ≤ boundaryBeta c ^ t := by
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hsq : (1 : ℝ) ≤ (c : ℝ)^2 := by nlinarith [sq_nonneg ((c : ℝ) - 1)]
  have hp : (0 : ℝ) < (c : ℝ)^2 := by linarith
  have hInv : 1 / (c : ℝ)^2 ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := bernoulli_lower (-(1 / (c : ℝ)^2)) (by linarith) t
  simpa only [boundaryBeta, sub_eq_add_neg, mul_neg, div_eq_mul_inv, one_mul] using h

private theorem boundary_tail_flux_bound {c s v : ℕ} (hc : 1 < c) (hv : v + 1 < s) :
    boundaryQ c * boundaryFlux c s (v + 1) - boundaryFlux c s v ≤
      boundaryA c s (v + 1) * boundaryBeta c ^ (s - (v + 1)) - boundaryB c s (v + 1) := by
  have hc0 : 0 < c := by omega
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hscale := boundary_flux_weight hc0 hv
  have hdiv : boundaryA c s (v + 1) * (((s - (v + 1) : ℕ) : ℝ) / (c : ℝ)^2) =
      boundaryFlux c s (v + 1) / (c : ℝ) := by
    calc
      _ = (((s - (v + 1) : ℕ) : ℝ) * boundaryA c s (v + 1)) / (c : ℝ)^2 := by ring
      _ = ((c : ℝ) * boundaryFlux c s (v + 1)) / (c : ℝ)^2 := by rw [hscale]
      _ = _ := by
        field_simp [hc'.ne']
  have hA : 0 ≤ boundaryA c s (v + 1) := by unfold boundaryA; positivity
  have hpower := mul_le_mul_of_nonneg_left (boundary_loss_bernoulli hc (s - (v + 1))) hA
  calc
    _ = (boundaryA c s (v + 1) - boundaryB c s (v + 1)) -
        boundaryA c s (v + 1) * (((s - (v + 1) : ℕ) : ℝ) / (c : ℝ)^2) := by
      rw [hdiv, boundary_difference_succ hc0 hv, boundary_Q_eq_sub hc0]
      ring
    _ = boundaryA c s (v + 1) * (1 - ((s - (v + 1) : ℕ) : ℝ) / (c : ℝ)^2) -
        boundaryB c s (v + 1) := by ring
    _ ≤ _ := sub_le_sub_right hpower _

theorem boundary_flux_lower {c s j : ℕ} (hs : 3 ≤ s) (hsc : s ≤ c) (hj : 1 ≤ j) (hjs : j < s) :
    boundaryQ c ^ (s - j) * boundaryFlux c s (s - 1) - boundaryFlux c s 0 ≤
      boundaryNormalized c s j := by
  have hc : 1 < c := by omega
  have hc0 : 0 < c := by omega
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  have hq : 0 ≤ boundaryQ c := by
    unfold boundaryQ
    exact div_nonneg (by linarith) (by linarith)
  let G := boundaryFlux c s
  let W (v : ℕ) := boundaryQ c ^ v * G (j - 1 + v)
  have hhead : G (j - 1) - G 0 =
      ∑ v ∈ Finset.range (j - 1), (boundaryA c s (v + 1) - boundaryB c s (v + 1)) := by
    calc
      _ = ∑ v ∈ Finset.range (j - 1), (G (v + 1) - G v) := (telescoping_range G (j - 1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        have hidx := Finset.mem_range.mp hv
        exact (boundary_difference_succ hc0 (by omega)).symm
  have htail : W (s - j) - W 0 ≤ ∑ v ∈ Finset.range (s - j), boundaryQ c ^ v *
      (boundaryA c s (j + v) * boundaryBeta c ^ (s - (j + v)) - boundaryB c s (j + v)) := by
    calc
      _ = ∑ v ∈ Finset.range (s - j), (W (v + 1) - W v) := (telescoping_range W (s - j)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        have hidx := Finset.mem_range.mp hv
        have hI : j - 1 + v + 1 = j + v := by omega
        have hI' : j - 1 + (v + 1) = j + v := by omega
        have ht := boundary_tail_flux_bound (c := c) (s := s) (v := j - 1 + v) hc (by omega)
        rw [hI] at ht
        have hterm := mul_le_mul_of_nonneg_left ht (pow_nonneg hq v)
        change boundaryQ c ^ (v + 1) * boundaryFlux c s (j - 1 + (v + 1)) -
          boundaryQ c ^ v * boundaryFlux c s (j - 1 + v) ≤ _
        rw [hI']
        calc
          _ = boundaryQ c ^ v * (boundaryQ c * boundaryFlux c s (j + v) -
              boundaryFlux c s (j - 1 + v)) := by rw [pow_succ]; ring
          _ ≤ _ := hterm
  have hI : j - 1 + (s - j) = s - 1 := by omega
  have hW0 : W 0 = G (j - 1) := by simp [W]
  have hWN : W (s - j) = boundaryQ c ^ (s - j) * G (s - 1) := by
    dsimp only [W]
    rw [hI]
  rw [hW0, hWN] at htail
  rw [boundary_identity c s j hs hsc hj hjs]
  unfold correctedYFormula
  change boundaryQ c ^ (s - j) * G (s - 1) - G 0 ≤ _
  linarith only [hhead, htail]

private theorem boundary_flux_ends {c s : ℕ} (hs : 3 ≤ s) :
    boundaryFlux c s (s - 1) = (c.choose (s - 1) : ℝ) ∧
    boundaryFlux c s 0 = ((c - 1).choose (s - 1) : ℝ) := by
  have ht : s - (s - 1) - 1 = 0 := by omega
  simp [boundaryFlux, ht]

theorem boundary_flux_trace {c s j : ℕ} (hs : 3 ≤ s) (hsc : s ≤ c) (hj : 1 ≤ j) (hjs : j < s) :
    (((c - 1).choose (s - 2) : ℝ) / ((s : ℝ) - 1)) *
        (((c : ℝ) - 1) * (1 - 1 / (c : ℝ)) ^ (s - 1 - j) - ((c : ℝ) - (s : ℝ) + 1)) ≤
      boundaryNormalized c s j := by
  have hc : 0 < c := by omega
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hC : c - 1 + 1 = c := by omega
  have hS : s - 2 + 1 = s - 1 := by omega
  let E : ℝ := ((c - 1).choose (s - 2) : ℝ)
  let G : ℝ := (c.choose (s - 1) : ℝ)
  let K : ℝ := ((c - 1).choose (s - 1) : ℝ)
  have h0 := Nat.choose_succ_succ (c - 1) (s - 2)
  simp only [Nat.succ_eq_add_one, hC, hS] at h0
  have hPas : G = E + K := by dsimp only [G, E, K]; exact_mod_cast h0
  have h1 := Nat.add_one_mul_choose_eq (c - 1) (s - 2)
  simp only [hC, hS] at h1
  have hNat : 1 ≤ s := by omega
  have hprod : (c : ℝ) * E = G * ((s : ℝ) - 1) := by
    have hh : (c : ℝ) * E = G * ((s - 1 : ℕ) : ℝ) := by
      dsimp only [E, G]
      exact_mod_cast h1
    simpa only [Nat.cast_sub hNat, Nat.cast_one] using hh
  have hsne : (s : ℝ) - 1 ≠ 0 := by linarith
  have hG : G = (c : ℝ) * E / ((s : ℝ) - 1) := (eq_div_iff hsne).mpr hprod.symm
  have hK : K = G - E := by linarith only [hPas]
  have hm : s - j = (s - 1 - j) + 1 := by omega
  have hEnds := boundary_flux_ends (c := c) hs
  have ht := boundary_flux_lower hs hsc hj hjs
  rw [hEnds.1, hEnds.2] at ht
  change boundaryQ c ^ (s - j) * G - K ≤ boundaryNormalized c s j at ht
  apply le_trans (le_of_eq ?_) ht
  change (E / ((s : ℝ) - 1)) * _ = _
  rw [hm, pow_succ, hK, hG, boundary_Q_eq_sub hc]
  field_simp [hc'.ne', hsne]
  ring

theorem boundary_point_positive {c s j : ℕ} (hs : 3 ≤ s) (hsc : s ≤ c) (hj : 1 ≤ j) (hjs : j < s) :
    0 < boundaryH c s (boundaryYPoint c s j) := by
  have hn := boundary_positive_of_trace hs hsc (show s - 1 - j ≤ s - 2 by omega)
    (boundary_flux_trace hs hsc hj hjs)
  have hy := boundaryYPoint_pos (c := c) (by omega) s j
  change 0 < boundaryH c s (boundaryYPoint c s j) / boundaryYPoint c s j at hn
  simpa only [zero_mul] using (lt_div_iff₀ hy).mp hn

end KColorable
