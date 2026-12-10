module

public import KColorable.ColorSwapDifference
public import KColorable.MinClass

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem opposite_order : OppositeOrderGoal := by
  classical
  intro n k r p hr hk hp hn color hext x a hx hmax hclass i j hsize
  have hvertex (c : Fin k) : ∃ w : Fin n, color w = c := by
    have hmin := min_class n k r p hr hk hp hn color hext c
    have hpos : 0 < classSize color c := by omega
    change 0 < (colorFiber color c).card at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (mem_colorFiber color c w).mp hw⟩
  obtain ⟨u, hu⟩ := hvertex i
  obtain ⟨v, hv⟩ := hvertex j
  have hxu : x u = a i := (hclass u).trans (congrArg a hu)
  have hxv : x v = a j := (hclass v).trans (congrArg a hv)
  by_contra hbad
  have hlt : a j < a i := lt_of_not_ge hbad
  have hij : i ≠ j := fun h => hbad (le_of_eq (congrArg a h))
  have hdiff : color u ≠ color v := fun h => hij (hu.symm.trans (h.trans hv))
  have hprod : r - 1 ≤ (r - 1) * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r - 1) (show 1 ≤ k by omega)
  have hne := completeColorable_nonempty_of_two_colors (r := r) color (by omega) (by omega) u v hdiff
  let d := r - 1
  have hRank : d + 1 = r := by dsimp [d]; omega
  have hcount := Nat.choose_le_choose d (Nat.sub_le_sub_right hsize 1)
  have hreal : (((classSize color j - 1).choose d : ℕ) : ℝ) ≤
      (((classSize color i - 1).choose d : ℕ) : ℝ) := by exact_mod_cast hcount
  have haj : 0 ≤ a j := (hx v).le.trans_eq hxv
  have hpow : a j ^ d ≤ a i ^ d := pow_le_pow_left₀ haj hlt.le d
  have hterm : (((classSize color j - 1).choose d : ℕ) : ℝ) * a j ^ d ≤
      (((classSize color i - 1).choose d : ℕ) : ℝ) * a i ^ d :=
    mul_le_mul hreal hpow (pow_nonneg haj d) (Nat.cast_nonneg _)
  have hid := color_swap_polyform_difference d color x a hclass u v hu hv hij
  rw [hRank] at hid
  have hswap : polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (fun w => x (Equiv.swap u v w)) := by
    apply sub_nonneg.mp
    rw [hid]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlt.le)) (sub_nonneg.mpr hterm)
  have heq := complete_maximizer_eq_of_swap_le hr hp color hne x (fun w => (hx w).le) hmax u v hswap
  exact hbad (hxu.symm.trans (heq.trans hxv)).le

theorem equal_weight_of_equal_class_size {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hmax : IsMaximizer r p (completeColorable r color) x)
    (hclass : ∀ w, x w = a (color w)) (i j : Fin k)
    (hsize : classSize color i = classSize color j) : a i = a j := by
  have horder := opposite_order n k r p hr hk hp hn color hext x a hx hmax hclass
  exact le_antisymm (horder i j hsize.ge) (horder j i hsize.le)

end KColorable
