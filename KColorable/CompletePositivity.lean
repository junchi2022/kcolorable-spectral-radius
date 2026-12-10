module

public import KColorable.PairGain
public import KColorable.MidpointMass
public import KColorable.SwapComparison

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem complete_maximizer_eq_of_swap_le {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hp : 1 ≤ p) (color : Fin n → Fin k)
    (hne : (completeColorable r color).Nonempty)
    (x : Fin n → ℝ) (hx : Nonnegative x)
    (hmax : IsMaximizer r p (completeColorable r color) x) (u v : Fin n)
    (hswap : polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (fun i => x (Equiv.swap u v i))) :
    x u = x v := by
  by_contra hdiff
  have huv : u ≠ v := fun h => hdiff (congrArg x h)
  let G := completeColorable r color
  let z := fun i => x (Equiv.swap u v i)
  let y := fun i => (x i + x (Equiv.swap u v i)) / 2
  change polyform r G x ≤ polyform r G z at hswap
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hG : IsUniform r G := completeColorable_uniform color
  have hmass : lpMass p y ≤ 1 := (lpMass_swap_midpoint_le hp x hx u v).trans_eq hmax.1
  obtain ⟨w, _, hw, hwval, _⟩ := variational_specification n r p hn hp G hG
  have hcap : polyform r G y ≤ polyform r G x := calc
    polyform r G y ≤ spectralRadius r p G := polyform_le_of_mass_le_one hn hp G hG y hmass
    _ = polyform r G w := hwval.symm
    _ ≤ polyform r G x := hmax.2 w hw
  have hcoef : 0 < pairCoefficient r G x u v :=
    complete_pairCoefficient_pos hr hp color hne x hx hmax u v
  have hsquare : 0 < (x u - x v) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hdiff)))
  have hgain : 0 < pairCoefficient r G x u v * (x u - x v) ^ 2 / 4 :=
    div_pos (mul_pos hcoef hsquare) (by norm_num)
  have hid : polyform r G y = (polyform r G x + polyform r G z) / 2 +
      pairCoefficient r G x u v * (x u - x v) ^ 2 / 4 :=
    polyform_swap_midpoint_identity r G x huv
  linarith only [hcap, hswap, hid, hgain]

theorem complete_positivity : CompletePositivityGoal := by
  intro n k r p hr _ hp color hne x hx hmax
  have hclass : ClassConstant color x := by
    intro u v hc
    exact complete_maximizer_eq_of_swap_le hr hp color hne x hx hmax u v
      (complete_polyform_le_swap_of_color_eq r color x hc)
  refine ⟨?_, hclass⟩
  intro v
  by_contra hv
  have hv0 : x v = 0 := le_antisymm (le_of_not_gt hv) (hx v)
  have hzero (i : Fin n) (hc : color i = color v) : x i = 0 :=
    (hclass i v hc).trans hv0
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  have hG : IsUniform r (completeColorable r color) := completeColorable_uniform color
  obtain ⟨e, he, hxe⟩ := exists_positive_edge_of_maximizer hn hp hG hne x hx hmax
  have hcard : e.card = r := hG e he
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have heq : x u = x v := complete_maximizer_eq_of_swap_le hr hp color hne x hx hmax u v
    (complete_polyform_le_swap_of_zero_class (u := u) r color x hx hzero)
  exact (ne_of_gt (hxe u hu)) (heq.trans hv0)

theorem strict_subgraph : StrictSubgraphGoal :=
  strict_subgraph_of_complete_positivity complete_positivity

end KColorable
