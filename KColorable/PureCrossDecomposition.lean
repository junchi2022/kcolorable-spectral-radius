module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem fullLayer_eq_pureCross_add_mono {s : ℕ} (hs : 1 ≤ s)
    (N M : ℕ) (p A B : ℝ) :
    fullLayer N M s p A B = pureCrossLayer N M s p A B + monoLayer N s p A +
      monoLayer M s p B := by
  cases s with
  | zero => omega
  | succ d =>
    let t (j : ℕ) : ℝ :=
      (N.choose j : ℝ) * (M.choose (d + 1 - j) : ℝ) *
        (A / (N : ℝ)) ^ ((j : ℝ) / p) * (B / (M : ℝ)) ^ (((d + 1 - j : ℕ) : ℝ) / p)
    have hsmall : t 0 = monoLayer M (d + 1) p B := by simp [t, monoLayer]
    have hlarge : t (d + 1) = monoLayer N (d + 1) p A := by simp [t, monoLayer]
    have hmiddle : (∑ j ∈ Finset.range d, t (j + 1)) = pureCrossLayer N M (d + 1) p A B := rfl
    calc
      fullLayer N M (d + 1) p A B = (∑ j ∈ Finset.range (d + 1), t j) + t (d + 1) :=
        Finset.sum_range_succ t (d + 1)
      _ = ((∑ j ∈ Finset.range d, t (j + 1)) + t 0) + t (d + 1) :=
        congrArg (fun z : ℝ => z + t (d + 1)) (Finset.sum_range_succ' t d)
      _ = pureCrossLayer N M (d + 1) p A B + monoLayer N (d + 1) p A + monoLayer M (d + 1) p B := by
        rw [hmiddle, hsmall, hlarge]
        exact add_right_comm _ _ _

theorem pureCrossLayer_eq_oneSided_of_small_block (N M s : ℕ) (p A B : ℝ) (hMs : M < s) :
    pureCrossLayer N M s p A B = oneSidedLayer N M s p A B := by
  have hmono : monoLayer M s p B = 0 := by simp [monoLayer, Nat.choose_eq_zero_of_lt hMs]
  unfold oneSidedLayer
  rw [fullLayer_eq_pureCross_add_mono (s := s) (by omega) N M p A B, hmono]
  ring

theorem pureCrossLayer_le_of_small_block (hOne : OneSidedLayerGoal) (m s : ℕ) (p A B : ℝ)
    (hs : 2 ≤ s) (hsmall : m ≤ s - 2) (hlocal : LocalHypothesis m p A B) :
    pureCrossLayer (m + 2) m s p A B ≤ pureCrossLayer (m + 1) (m + 1) s p A B := by
  calc
    _ = oneSidedLayer (m + 2) m s p A B :=
      pureCrossLayer_eq_oneSided_of_small_block (m + 2) m s p A B (by omega)
    _ ≤ oneSidedLayer (m + 1) (m + 1) s p A B := hOne m s p A B hlocal
    _ = _ := (pureCrossLayer_eq_oneSided_of_small_block (m + 1) (m + 1) s p A B (by omega)).symm

end KColorable
