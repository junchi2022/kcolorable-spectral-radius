module

public import KColorable.ClassCounting
public import KColorable.RecolorWitness
public import KColorable.CompletePositivity

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem exists_strict_recolor_of_small_class {n k r : ℕ}
    (color : Fin n → Fin k) (i : Fin k) (hr : 2 ≤ r)
    (hn : (r - 1) * k < n) (hi : classSize color i + 1 < r) :
    ∃ v : Fin n, completeColorable r color ⊂ completeColorable r (recolorVertex color v i) := by
  obtain ⟨j, hj⟩ := exists_classSize_ge_rank (r := r) color hn
  have hji : j ≠ i := by
    intro heq
    subst j
    omega
  obtain ⟨v, e, heNew, heOld⟩ := exists_new_edge_of_recolor color hji hr hj
  exact ⟨v, completeColorable_subset_recolor color v i hi, fun h => heOld (h heNew)⟩

theorem min_class : MinClassGoal := by
  intro n k r p hr hk hp hn color hmax i
  by_contra hsmall
  have hi : classSize color i + 1 < r := by omega
  obtain ⟨v, hsub⟩ := exists_strict_recolor_of_small_class (r := r) color i (by omega) hn hi
  let newColor := recolorVertex color v i
  change completeColorable r color ⊂ completeColorable r newColor at hsub
  obtain ⟨e, heNew, _⟩ := Finset.exists_of_ssubset hsub
  have hgain := strict_subgraph n k r p hr hk hp newColor ⟨e, heNew⟩
    (completeColorable r color) hsub
  exact (not_lt_of_ge (hmax newColor)) hgain

end KColorable
