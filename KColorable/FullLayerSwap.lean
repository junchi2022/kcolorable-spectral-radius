module

public import KColorable.ColorDecomposition

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem full_layer_as_card_sum {n : ℕ} (r : ℕ) (x : Fin n → ℝ) :
    orderedLayer r Finset.univ x =
      ∑ e : Finset (Fin n), if e.card = r then ∏ i ∈ e, x i else 0 := by
  classical
  let E := (Finset.univ : Finset (Fin n)).powersetCard r
  have hE (e : Finset (Fin n)) : e ∈ E ↔ e.card = r := by
    simp [E, Finset.mem_powersetCard]
  change (∑ e ∈ E, ∏ i ∈ e, x i) = _
  calc
    _ = ∑ e ∈ E, if e.card = r then ∏ i ∈ e, x i else 0 :=
      Finset.sum_congr rfl (fun e he => (ite_eq_left ((hE e).mp he)).symm)
    _ = _ := Finset.sum_subset (Finset.subset_univ E)
      (fun e _ he => ite_eq_right (fun hc => he ((hE e).mpr hc)))

theorem orderedLayer_univ_swap {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (u v : Fin n) :
    orderedLayer r Finset.univ (fun w => x (Equiv.swap u v w)) =
      orderedLayer r Finset.univ x := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap u v
  let term := fun e : Finset (Fin n) => if e.card = r then ∏ i ∈ e, x i else 0
  have hterm (e : Finset (Fin n)) :
      (if e.card = r then ∏ i ∈ e, x (σ i) else 0) = term (σ.finsetCongr e) := by
    change _ = (if (e.map σ.toEmbedding).card = r then ∏ i ∈ e.map σ.toEmbedding, x i else 0)
    simp only [Finset.card_map, Finset.prod_map]
    rfl
  rw [full_layer_as_card_sum r (fun w => x (Equiv.swap u v w)), full_layer_as_card_sum r x]
  calc
    _ = ∑ e, term (σ.finsetCongr e) := Finset.sum_congr rfl (fun e _ => hterm e)
    _ = ∑ e, term e := Equiv.sum_comp σ.finsetCongr term

theorem completeColorable_nonempty_of_two_colors {n k r : ℕ} (color : Fin n → Fin k)
    (hr : 2 ≤ r) (hrn : r ≤ n) (u v : Fin n) (hc : color u ≠ color v) :
    (completeColorable r color).Nonempty := by
  classical
  let s : Finset (Fin n) := insert u {v}
  have hsmall : s.card ≤ r := by
    have hle := Finset.card_insert_le u ({v} : Finset (Fin n))
    have hone : ({v} : Finset (Fin n)).card = 1 := Finset.card_singleton v
    change (insert u ({v} : Finset (Fin n))).card ≤ r
    omega
  have hlarge : r ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hrn
  obtain ⟨e, hs, _, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsmall hlarge
  have hu : u ∈ e := hs (by simp [s])
  have hv : v ∈ e := hs (by simp [s])
  refine ⟨e, (mem_completeColorable_iff color e).mpr ⟨hcard, ?_⟩⟩
  rintro ⟨j, hj⟩
  exact hc ((hj u hu).trans (hj v hv).symm)

end KColorable
