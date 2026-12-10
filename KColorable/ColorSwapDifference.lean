module

public import KColorable.FullLayerSwap
public import KColorable.LayerSwap

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem color_swap_polyform_difference {n k : ℕ} (d : ℕ)
    (color : Fin n → Fin k) (x : Fin n → ℝ) (a : Fin k → ℝ)
    (hx : ∀ w, x w = a (color w)) (u v : Fin n) {i j : Fin k}
    (hu : color u = i) (hv : color v = j) (hij : i ≠ j) :
    polyform (d + 1) (completeColorable (d + 1) color) (fun w => x (Equiv.swap u v w)) -
      polyform (d + 1) (completeColorable (d + 1) color) x =
        ((d + 1).factorial : ℝ) * (a i - a j) *
          ((((classSize color i - 1).choose d : ℕ) : ℝ) * a i ^ d -
            (((classSize color j - 1).choose d : ℕ) : ℝ) * a j ^ d) := by
  classical
  let z := fun w => x (Equiv.swap u v w)
  let D := fun c => orderedLayer (d + 1) (colorFiber color c) z -
    orderedLayer (d + 1) (colorFiber color c) x
  let W := fun c => (((classSize color c - 1).choose d : ℕ) : ℝ) * a c ^ d
  have hfix (w : Fin n) (hwu : w ≠ u) (hwv : w ≠ v) : z w = x w :=
    congrArg x (Equiv.swap_apply_of_ne_of_ne hwu hwv)
  have hchange (c : Fin k) (t b : Fin n) (ht : color t = c) (hb : color b ≠ c)
      (hfixed : ∀ w, w ≠ t → w ≠ b → z w = x w) :
      D c = (z t - x t) * W c := by
    have hxc (w : Fin n) (hw : w ∈ colorFiber color c) : x w = a c :=
      (hx w).trans (congrArg a ((mem_colorFiber color c w).mp hw))
    have hzc (w : Fin n) (hw : w ∈ colorFiber color c) (hwt : w ≠ t) : z w = a c := by
      have hwb : w ≠ b := by
        intro heq
        subst w
        exact hb ((mem_colorFiber color c b).mp hw)
      exact (hfixed w hwt hwb).trans (hxc w hw)
    have h := orderedLayer_sub_of_one_change (d := d) (colorFiber color c) x z t (a c)
      ((mem_colorFiber color c t).mpr ht) (fun w hw _ => hxc w hw) hzc
    change D c = (z t - x t) * (((classSize color c - 1).choose d : ℕ) : ℝ) * a c ^ d at h
    exact h.trans (mul_assoc _ _ _)
  have hxu : x u = a i := (hx u).trans (congrArg a hu)
  have hxv : x v = a j := (hx v).trans (congrArg a hv)
  have hzu : z u = a j := (congrArg x (Equiv.swap_apply_left u v)).trans hxv
  have hzv : z v = a i := (congrArg x (Equiv.swap_apply_right u v)).trans hxu
  have hi : D i = (a j - a i) * W i := by
    simpa only [hzu, hxu] using hchange i u v hu (fun h => hij (h.symm.trans hv)) hfix
  have hj : D j = (a i - a j) * W j := by
    simpa only [hzv, hxv] using hchange j v u hv (fun h => hij (hu.symm.trans h))
      (fun w hwv hwu => hfix w hwu hwv)
  have hrest (c : Fin k) (hci : c ≠ i) (hcj : c ≠ j) : D c = 0 := by
    apply sub_eq_zero.mpr
    apply orderedLayer_congr_on
    intro w hw
    have hc := (mem_colorFiber color c w).mp hw
    exact hfix w (fun h => hci (hc.symm.trans ((congrArg color h).trans hu)))
      (fun h => hcj (hc.symm.trans ((congrArg color h).trans hv)))
  have hsum : (∑ c, D c) = D i + D j := by
    calc
      _ = ∑ c : Fin k, ((if c = i then D i else 0) + (if c = j then D j else 0)) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hci : c = i
        · subst c
          simp [hij]
        · by_cases hcj : c = j
          · subst c
            simp [Ne.symm hij]
          · simp [hci, hcj, hrest c hci hcj]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlayers : (∑ c, orderedLayer (d + 1) (colorFiber color c) z) -
      (∑ c, orderedLayer (d + 1) (colorFiber color c) x) =
      (a j - a i) * W i + (a i - a j) * W j := by
    rw [← Finset.sum_sub_distrib]
    change (∑ c, D c) = _
    rw [hsum, hi, hj]
  have hfull : orderedLayer (d + 1) Finset.univ z = orderedLayer (d + 1) Finset.univ x :=
    orderedLayer_univ_swap (d + 1) x u v
  change polyform (d + 1) (completeColorable (d + 1) color) z -
    polyform (d + 1) (completeColorable (d + 1) color) x =
      ((d + 1).factorial : ℝ) * (a i - a j) * (W i - W j)
  rw [polyform_complete_layer_sub (Nat.succ_pos d) color z,
    polyform_complete_layer_sub (Nat.succ_pos d) color x, hfull]
  linear_combination -((d + 1).factorial : ℝ) * hlayers

end KColorable
