module

public import KColorable.PositiveSupport

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem lpMass_swap_midpoint_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (x : Fin n → ℝ) (hx : Nonnegative x) (u v : Fin n) :
    lpMass p (fun i => (x i + x (Equiv.swap u v i)) / 2) ≤ lpMass p x := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap u v
  have half : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hpoint (i : Fin n) :
      |(x i + x (σ i)) / 2| ^ p ≤ (|x i| ^ p + |x (σ i)| ^ p) / 2 := by
    have hmid : 0 ≤ (x i + x (σ i)) / 2 := div_nonneg (add_nonneg (hx i) (hx (σ i))) (by norm_num)
    rw [abs_of_nonneg hmid, abs_of_nonneg (hx i), abs_of_nonneg (hx (σ i))]
    have hJ := (convexOn_rpow hp).2 (show x i ∈ Set.Ici (0 : ℝ) from hx i)
      (show x (σ i) ∈ Set.Ici (0 : ℝ) from hx (σ i)) half half hhalf
    change ((1 / 2 : ℝ) * x i + (1 / 2) * x (σ i)) ^ p ≤
      (1 / 2) * (x i) ^ p + (1 / 2) * (x (σ i)) ^ p at hJ
    calc
      ((x i + x (σ i)) / 2) ^ p =
          ((1 / 2 : ℝ) * x i + (1 / 2) * x (σ i)) ^ p :=
        congrArg (fun t : ℝ => t ^ p) (by ring)
      _ ≤ (1 / 2) * (x i) ^ p + (1 / 2) * (x (σ i)) ^ p := hJ
      _ = ((x i) ^ p + (x (σ i)) ^ p) / 2 := by ring
  have hsum : (∑ i : Fin n, |x (σ i)| ^ p) = ∑ i : Fin n, |x i| ^ p :=
    Equiv.sum_comp σ (fun i => |x i| ^ p)
  change (∑ i : Fin n, |(x i + x (σ i)) / 2| ^ p) ≤ ∑ i : Fin n, |x i| ^ p
  calc
    _ ≤ ∑ i : Fin n, (|x i| ^ p + |x (σ i)| ^ p) / 2 := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ i : Fin n, |x i| ^ p := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
      ring

theorem polyform_le_of_mass_le_one {n r : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : 1 ≤ p) (G : Hypergraph n) (hG : IsUniform r G)
    (y : Fin n → ℝ) (hy : lpMass p y ≤ 1) :
    polyform r G y ≤ spectralRadius r p G := by
  obtain ⟨x, hx, _, hval, _⟩ := variational_specification n r p hn hp G hG
  have hrad : 0 ≤ spectralRadius r p G := (polyform_nonneg r G x hx).trans_eq hval
  have hm : 0 ≤ lpMass p y :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (y i)) p)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ht : (lpMass p y) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one hm hy (one_div_pos.mpr hp0).le
  have hpow : ((lpMass p y) ^ (1 / p)) ^ r ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Real.rpow_nonneg hm (1 / p)) ht r
  calc
    polyform r G y ≤ spectralRadius r p G * ((lpMass p y) ^ (1 / p)) ^ r :=
      polyform_le_spectralRadius_mul_norm_pow hn hp G hG y
    _ ≤ spectralRadius r p G * 1 := mul_le_mul_of_nonneg_left hpow hrad
    _ = spectralRadius r p G := mul_one _

end KColorable
