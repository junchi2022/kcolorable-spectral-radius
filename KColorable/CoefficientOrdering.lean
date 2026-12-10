module

public import KColorable.CoefficientStepOrder
public import KColorable.CoefficientConstant
public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem coefficient_ordering : CoefficientOrderingGoal := by
  intro ell
  induction ell with
  | zero =>
    intro m t hm _ z w _ _
    have hm0 : m = 0 := by omega
    subst m
    constructor
    · exact ((coefficientF_self t (Nat.zero_le z)).trans
        (coefficientF_self t (Nat.zero_le w)).symm).le
    · exact fun h => (Nat.lt_irrefl 0 h).elim
  | succ q ih =>
    intro m t hm ht z w hz hzw
    have hqz : q < z := (le_max_right 1 (q + 1)).trans hz
    have hqw : q < w := hqz.trans_le hzw
    by_cases heq : m = q + 1
    · subst m
      constructor
      · exact ((coefficientF_self t (show q + 1 ≤ z from hqz)).trans
          (coefficientF_self t (show q + 1 ≤ w from hqw)).symm).le
      · exact fun h => (Nat.lt_irrefl (q + 1) h).elim
    · have hmq : m ≤ q := by omega
      have hsmall : max 1 q ≤ z :=
        max_le ((le_max_left 1 (q + 1)).trans hz) hqz.le
      have hzpos : 0 < z := by omega
      have hFz := coefficientF_pos t hmq hqz.le hzpos
      have hprev := (ih m t hmq ht z w hsmall hzw).1
      have hcarry := mul_le_mul_of_nonneg_right hprev (coefficientStep_pos t hqw).le
      constructor
      · rw [coefficientF_succ (t := t) hmq hqz, coefficientF_succ (t := t) hmq hqw]
        exact (mul_le_mul_of_nonneg_left (coefficientStep_le ht hqz hzw) hFz.le).trans hcarry
      · intro _ hlt hnot
        have hstrict : 0 < q ∨ 1 < t := by
          by_cases hq : 0 < q
          · exact Or.inl hq
          · right
            apply lt_of_le_of_ne ht
            intro heqt
            exact hnot ⟨by omega, by omega, heqt.symm⟩
        rw [coefficientF_succ (t := t) hmq hqz, coefficientF_succ (t := t) hmq hqw]
        exact (mul_lt_mul_of_pos_left (coefficientStep_lt ht hqz hlt hstrict) hFz).trans_le hcarry

end KColorable
