module

public import KColorable.MassSwitch
public import KColorable.OppositeOrder

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem mass_order : MassOrderGoal := by
  classical
  intro n k r p hr hk hp hn color hext x a hx hmax hclass i j hsize
  have hmin := min_class n k r p hr hk hp hn color hext
  have hpos (c : Fin k) : 0 < a c := by
    have hrc := hmin c
    have hcard : 0 < classSize color c := by omega
    change 0 < (colorFiber color c).card at hcard
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    exact (hx w).trans_eq ((hclass w).trans (congrArg a ((mem_colorFiber color c w).mp hw)))
  by_cases heq : classSize color i = classSize color j
  · have ha := equal_weight_of_equal_class_size hr hk hp hn color hext x a hx hmax hclass i j heq
    exact le_of_eq (by rw [heq, ha])
  · have hlt : classSize color j < classSize color i := lt_of_le_of_ne hsize (Ne.symm heq)
    have hij : i ≠ j := fun h => heq (congrArg (classSize color) h)
    by_contra hbad
    obtain ⟨hmass, hgain⟩ := strict_mass_switch n k r p hr hp color i j x (a i) (a j)
      hij hlt (hmin j) (fun v => (hx v).le) (hpos i) (hpos j)
      (fun v h => (hclass v).trans (congrArg a h))
      (fun v h => (hclass v).trans (congrArg a h)) (lt_of_not_ge hbad)
    have hy : Feasible p (switchedVector color i j (a i) (a j) p x) := hmass.trans hmax.1
    exact (not_lt_of_ge (hmax.2 _ hy)) hgain

end KColorable
