module

public import KColorable.Basic
public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem continuous_lpMass {n : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (lpMass (n := n) p) := by
  unfold lpMass
  apply continuous_finsetSum
  intro i _
  have hi : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
  exact (Real.continuous_rpow_const hp).comp hi.abs

theorem continuous_polyform {n : ℕ} (r : ℕ) (G : Hypergraph n) :
    Continuous (polyform r G) := by
  unfold polyform
  apply continuous_const.mul
  apply continuous_finsetSum
  intro e _
  apply continuous_finsetProd
  intro i _
  exact continuous_apply i

theorem feasible_set_nonempty {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    ({x : Fin n → ℝ | Feasible p x} : Set (Fin n → ℝ)).Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨fun v => if v = i then 1 else 0, ?_⟩
  change (∑ v : Fin n, |(if v = i then (1 : ℝ) else 0)| ^ p) = 1
  calc
    _ = ∑ v : Fin n, if v = i then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v = i
      · simp [h]
      · simp [h, Real.zero_rpow hp.ne']
    _ = 1 := by simp

theorem feasible_set_compact {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IsCompact {x : Fin n → ℝ | Feasible p x} := by
  have hclosed : IsClosed {x : Fin n → ℝ | Feasible p x} :=
    isClosed_eq (continuous_lpMass (n := n) hp.le) continuous_const
  have hbox : IsCompact (Set.Icc (fun _ : Fin n => (-1 : ℝ))
      (fun _ : Fin n => (1 : ℝ))) := isCompact_Icc
  apply hbox.of_isClosed_subset hclosed
  intro x hx
  have hmass : (∑ v : Fin n, |x v| ^ p) = 1 := hx
  have habs (i : Fin n) : |x i| ≤ 1 := by
    have hterm : |x i| ^ p ≤ ∑ v : Fin n, |x v| ^ p :=
      Finset.single_le_sum (fun v _ => Real.rpow_nonneg (abs_nonneg (x v)) p)
        (Finset.mem_univ i)
    exact le_of_not_gt (fun h => (not_lt_of_ge (hterm.trans_eq hmass)) (Real.one_lt_rpow h hp))
  exact ⟨fun i => (abs_le.mp (habs i)).1, fun i => (abs_le.mp (habs i)).2⟩

theorem polyform_le_coordinate_abs {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) : polyform r G x ≤ polyform r G (fun i => |x i|) := by
  unfold polyform
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro e _
  simpa only [Finset.abs_prod] using (le_abs_self (∏ i ∈ e, x i))

theorem variational_specification : VariationalSpecificationGoal := by
  intro n r p hn hp G _
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have himage : spectralValues r p G =
      (polyform r G) '' {x : Fin n → ℝ | Feasible p x} := by
    ext z
    constructor
    · rintro ⟨x, hx, heq⟩
      exact ⟨x, hx, heq.symm⟩
    · rintro ⟨x, hx, heq⟩
      exact ⟨x, hx, heq.symm⟩
  have hcompact : IsCompact (spectralValues r p G) := by
    rw [himage]
    exact (feasible_set_compact (n := n) hp0).image (continuous_polyform r G)
  obtain ⟨u, hu⟩ := feasible_set_nonempty hn hp0
  have hne : (spectralValues r p G).Nonempty := ⟨polyform r G u, u, hu, rfl⟩
  have hgreat : IsGreatest (spectralValues r p G) (spectralRadius r p G) :=
    hcompact.isGreatest_sSup hne
  have hbound (y : Fin n → ℝ) (hy : Feasible p y) : polyform r G y ≤ spectralRadius r p G :=
    hgreat.2 (show polyform r G y ∈ spectralValues r p G from ⟨y, hy, rfl⟩)
  obtain ⟨x, hx, hval⟩ := hgreat.1
  have habs : Feasible p (fun i => |x i|) := (lpMass_abs p x).trans hx
  refine ⟨fun i => |x i|, fun i => abs_nonneg _, habs, ?_, hbound⟩
  apply le_antisymm (hbound _ habs)
  calc
    spectralRadius r p G = polyform r G x := hval
    _ ≤ polyform r G (fun i => |x i|) := polyform_le_coordinate_abs r G x

end KColorable
