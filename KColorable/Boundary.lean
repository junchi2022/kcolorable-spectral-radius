module

public import KColorable.Algebra

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def boundaryA (c s u : ℕ) : ℝ := (c.choose u : ℝ) * (c.choose (s - u) : ℝ)

def boundaryB (c s u : ℕ) : ℝ :=
  ((c + 1).choose u : ℝ) * ((c - 1).choose (s - u) : ℝ)

def boundaryX (c s u : ℕ) : ℝ :=
  (1 / (c : ℝ)) ^ u * (1 / ((c : ℝ) + 1)) ^ (s - u)

def boundaryYPoint (c s u : ℕ) : ℝ :=
  (1 / ((c : ℝ) + 1)) ^ u *
    ((c : ℝ) / (((c : ℝ) + 1) * ((c : ℝ) - 1))) ^ (s - u)

def boundaryQ (c : ℕ) : ℝ := ((c : ℝ) - 1) / (c : ℝ)

def boundaryBeta (c : ℕ) : ℝ := 1 - 1 / (c : ℝ) ^ 2

def boundaryH (c s : ℕ) (T : ℝ) : ℝ :=
  (∑ v ∈ Finset.range (s - 1),
      boundaryA c s (v + 1) * min T (boundaryX c s (v + 1))) -
    ∑ v ∈ Finset.range (s - 1),
      boundaryB c s (v + 1) * min T (boundaryYPoint c s (v + 1))

def boundaryNormalized (c s j : ℕ) : ℝ :=
  boundaryH c s (boundaryYPoint c s j) / boundaryYPoint c s j

def correctedYFormula (c s j : ℕ) : ℝ :=
  (∑ v ∈ Finset.range (j - 1), (boundaryA c s (v + 1) - boundaryB c s (v + 1))) +
    ∑ v ∈ Finset.range (s - j), boundaryQ c ^ v *
      (boundaryA c s (j + v) * boundaryBeta c ^ (s - (j + v)) -
        boundaryB c s (j + v))

theorem weighted_tail_decomposition (N : ℕ) (A B z w : ℕ → ℝ) :
    (∑ v ∈ Finset.range N, w v * (A v * z v - B v)) =
      (∑ v ∈ Finset.range N, w v * (A v - B v)) -
        ∑ v ∈ Finset.range N, w v * A v * (1 - z v) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem boundary_bracket_lower {c : ℝ} {s M : ℕ}
    (hs : 3 ≤ s) (hcs : (s : ℝ) ≤ c) (hM : M ≤ s - 2) :
    ((s : ℝ) - 2) / c ≤
      (c - 1) * (1 - 1 / c) ^ M - (c - (s : ℝ) + 1) := by
  have hsreal : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by linarith
  have hc1 : 0 ≤ c - 1 := by linarith
  have hinv : 1 / c ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
  have hx : -1 ≤ -(1 / c) := by linarith
  have hber := bernoulli_lower (-(1 / c)) hx M
  have hNat : M + 2 ≤ s := by omega
  have hcast : (M : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hNat
  have hscale := mul_le_mul_of_nonneg_right
    (show (M : ℝ) ≤ (s : ℝ) - 2 by linarith)
    (show 0 ≤ 1 / c by positivity)
  have hpow : 1 - ((s : ℝ) - 2) / c ≤ (1 - 1 / c) ^ M := by
    calc
      1 - ((s : ℝ) - 2) / c = 1 - ((s : ℝ) - 2) * (1 / c) := by
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ 1 - (M : ℝ) * (1 / c) := sub_le_sub_left hscale 1
      _ ≤ (1 - 1 / c) ^ M := by
        simpa only [sub_eq_add_neg, mul_neg] using hber
  have hmul := mul_le_mul_of_nonneg_left hpow hc1
  have hid : (c - 1) * (1 - ((s : ℝ) - 2) / c) -
      (c - (s : ℝ) + 1) = ((s : ℝ) - 2) / c := by
    field_simp [ne_of_gt hc]
    ring
  linarith

theorem boundary_positive_of_trace {c s M : ℕ} {Y : ℝ}
    (hs : 3 ≤ s) (hcs : s ≤ c) (hM : M ≤ s - 2)
    (htrace :
      (((c - 1).choose (s - 2) : ℝ) / ((s : ℝ) - 1)) *
          (((c : ℝ) - 1) * (1 - 1 / (c : ℝ)) ^ M -
            ((c : ℝ) - (s : ℝ) + 1)) ≤ Y) : 0 < Y := by
  have hsreal : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hcsreal : (s : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcs
  have hc : (0 : ℝ) < c := by linarith
  have hchoose : 0 < (c - 1).choose (s - 2) := Nat.choose_pos (by omega)
  have hD : (0 : ℝ) < ((c - 1).choose (s - 2) : ℝ) := by
    exact_mod_cast hchoose
  have hbracket := boundary_bracket_lower hs hcsreal hM
  have hpositive : 0 <
      ((c : ℝ) - 1) * (1 - 1 / (c : ℝ)) ^ M -
        ((c : ℝ) - (s : ℝ) + 1) :=
    lt_of_lt_of_le (div_pos (by linarith) hc) hbracket
  have hfactor : 0 < ((c - 1).choose (s - 2) : ℝ) / ((s : ℝ) - 1) :=
    div_pos hD (by linarith)
  exact lt_of_lt_of_le (mul_pos hfactor hpositive) htrace

end KColorable
