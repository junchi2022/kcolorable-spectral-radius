module

public import KColorable.MoveColorDifference
public import KColorable.MoveBinomialRatio
public import KColorable.MinClass

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

private theorem vertex_in_extremal_class {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color) (i : Fin k) :
    ∃ u : Fin n, color u = i := by
  have hmin := min_class n k r p hr hk hp hn color hext i
  have hpos : 0 < classSize color i := by omega
  change 0 < (colorFiber color i).card at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (mem_colorFiber color i u).mp hu⟩

theorem one_vertex_move_choose_bound {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hmax : IsMaximizer r p (completeColorable r color) x)
    (hclass : ∀ w, x w = a (color w)) (i j : Fin k) (hij : i ≠ j) :
    (((classSize color i - 1).choose (r - 1) : ℕ) : ℝ) * (a i) ^ (r - 1) ≤
      (((classSize color j).choose (r - 1) : ℕ) : ℝ) * (a j) ^ (r - 1) := by
  obtain ⟨u, hu⟩ := vertex_in_extremal_class hr hk hp hn color hext i
  have hai : 0 < a i := (hx u).trans_eq ((hclass u).trans (congrArg a hu))
  let c' := recolorVertex color u j
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  obtain ⟨w, _, hw, hwval, _⟩ := variational_specification n r p hn0 hp
    (completeColorable r color) (completeColorable_uniform color)
  obtain ⟨_, _, _, _, hupper⟩ := variational_specification n r p hn0 hp
    (completeColorable r c') (completeColorable_uniform c')
  have hcap : polyform r (completeColorable r c') x ≤ polyform r (completeColorable r color) x := calc
    _ ≤ spectralRadius r p (completeColorable r c') := hupper x hmax.1
    _ ≤ spectralRadius r p (completeColorable r color) := hext c'
    _ = polyform r (completeColorable r color) w := hwval.symm
    _ ≤ _ := hmax.2 w hw
  have hd : r - 1 + 1 = r := by omega
  have hid := recolor_polyform_difference (r - 1) color x u hij hu (a i) (a j)
    (fun v hv => (hclass v).trans (congrArg a hv))
    (fun v hv => (hclass v).trans (congrArg a hv))
  rw [hd] at hid
  by_contra hfail
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hgain := mul_pos (mul_pos hf hai) (sub_pos.mpr (lt_of_not_ge hfail))
  rw [← hid] at hgain
  exact (not_lt_of_ge hcap) (sub_pos.mp hgain)

theorem one_vertex_move : OneVertexMoveGoal := by
  intro n k r p hr hk hp hn color hext x a hx hmax hclass i j _ hsize
  have hij : i ≠ j := by
    intro heq
    subst j
    exact (Nat.lt_irrefl _ hsize)
  have hweight (c : Fin k) : 0 < a c := by
    obtain ⟨u, hu⟩ := vertex_in_extremal_class hr hk hp hn color hext c
    exact (hx u).trans_eq ((hclass u).trans (congrArg a hu))
  have hchoose := one_vertex_move_choose_bound hr hk hp hn color hext x a hx hmax hclass i j hij
  have hfit := min_class n k r p hr hk hp hn color hext j
  have hN : 1 ≤ classSize color i := by omega
  have hratio := weight_ratio_of_choose_bound (N := classSize color i - 1)
    (M := classSize color j) (s := r - 1) (by omega) hfit (by omega)
    (hweight i) (hweight j) hchoose
  simpa only [Nat.cast_sub hN, Nat.cast_one] using hratio

end KColorable
