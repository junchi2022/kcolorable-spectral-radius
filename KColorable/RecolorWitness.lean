module

public import KColorable.RecolorEdges

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem exists_new_edge_of_recolor {n k r : ℕ} (color : Fin n → Fin k)
    {i j : Fin k} (hji : j ≠ i) (hr : 2 ≤ r) (hlarge : r ≤ classSize color j) :
    ∃ v : Fin n, ∃ e : Finset (Fin n),
      e ∈ completeColorable r (recolorVertex color v i) ∧
        e ∉ completeColorable r color := by
  classical
  let C := (Finset.univ : Finset (Fin n)).filter (fun w => color w = j)
  have hC : r ≤ C.card := hlarge
  obtain ⟨e, hsub, hcard⟩ := Finset.exists_subset_card_eq hC
  have hcolor (a : Fin n) (ha : a ∈ e) : color a = j :=
    (Finset.mem_filter.mp (hsub ha)).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hrest : 0 < (e.erase v).card := by
    rw [Finset.card_erase_of_mem hv, hcard]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hrest
  obtain ⟨hwv, hwe⟩ := Finset.mem_erase.mp hw
  refine ⟨v, e, (mem_completeColorable_iff _ e).mpr ⟨hcard, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    have hi : i = c := by simpa [recolorVertex] using hc v hv
    have hj : j = c := by simpa [recolorVertex, hwv, hcolor w hwe] using hc w hwe
    exact hji (hj.trans hi.symm)
  · intro he
    exact ((mem_completeColorable_iff color e).mp he).2 ⟨j, hcolor⟩

end KColorable
