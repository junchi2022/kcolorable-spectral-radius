module

public import KColorable.HighPowerInequality
public import KColorable.MassOrder
public import KColorable.OneVertexMove

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem extremal_balanced_of_two_le {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 2 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color) : BalancedColoring color := by
  classical
  have hp1 : 1 ≤ p := by linarith
  have hcard (c : Fin k) : 0 < classSize color c := by
    have hmin := min_class n k r p hr hk hp1 hn color hext c
    omega
  have hvertex (c : Fin k) : ∃ v : Fin n, color v = c := by
    have hpos := hcard c
    change 0 < (colorFiber color c).card at hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (mem_colorFiber color c v).mp hv⟩
  let rep : Fin k → Fin n := fun c => Classical.choose (hvertex c)
  have hrep (c : Fin k) : color (rep c) = c := Classical.choose_spec (hvertex c)
  intro i j
  by_contra hbad
  obtain ⟨big, _, hbig⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (classSize color) ⟨i, Finset.mem_univ i⟩
  have hbiggest (c : Fin k) : classSize color c ≤ classSize color big := hbig c (Finset.mem_univ c)
  have hgap : classSize color j + 2 ≤ classSize color big := by
    have hi := hbiggest i
    omega
  have hlt : classSize color j < classSize color big := by omega
  have hdifferent : big ≠ j := fun h => (ne_of_gt hlt) (congrArg (classSize color) h)
  have hcolors : color (rep big) ≠ color (rep j) := fun h =>
    hdifferent ((hrep big).symm.trans (h.trans (hrep j)))
  have hprod : r - 1 ≤ (r - 1) * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r - 1) (show 1 ≤ k by omega)
  have hrn : r ≤ n := by omega
  have hnonempty := completeColorable_nonempty_of_two_colors (r := r) color (by omega) hrn
    (rep big) (rep j) hcolors
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  obtain ⟨x, hx, hfeas, hval, hbound⟩ := variational_specification n r p hnpos hp1
    (completeColorable r color) (completeColorable_uniform color)
  have hmax : IsMaximizer r p (completeColorable r color) x :=
    ⟨hfeas, fun y hy => (hbound y hy).trans_eq hval.symm⟩
  obtain ⟨hxpos, hconst⟩ := complete_positivity n k r p hr hk hp1 color hnonempty x hx hmax
  let a : Fin k → ℝ := fun c => x (rep c)
  have hclass (v : Fin n) : x v = a (color v) :=
    hconst v (rep (color v)) (hrep (color v)).symm
  have hmass := mass_order n k r p hr hk hp1 hn color hext x a hxpos hmax hclass big j hlt.le
  have hmove := one_vertex_move n k r p hr hk hp1 hn color hext x a hxpos hmax hclass
    big j hbiggest hlt
  have hM : 0 < (classSize color j : ℝ) := by exact_mod_cast hcard j
  have hgapR : (classSize color j : ℝ) + 2 ≤ (classSize color big : ℝ) := by exact_mod_cast hgap
  exact impossible_gap_of_mass_and_move hM hgapR hp (hxpos (rep big)) hmass hmove

end KColorable
