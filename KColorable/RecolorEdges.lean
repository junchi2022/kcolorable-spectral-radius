module

public import KColorable.Basic

@[expose] public section


set_option autoImplicit false

namespace KColorable

def recolorVertex {n k : ℕ} (color : Fin n → Fin k) (v : Fin n) (i : Fin k) :
    Fin n → Fin k := fun w => if w = v then i else color w

theorem completeColorable_subset_recolor {n k r : ℕ} (color : Fin n → Fin k)
    (v : Fin n) (i : Fin k) (hsmall : classSize color i + 1 < r) :
    completeColorable r color ⊆ completeColorable r (recolorVertex color v i) := by
  classical
  intro e he
  obtain ⟨hcard, hnonmono⟩ := (mem_completeColorable_iff color e).mp he
  refine (mem_completeColorable_iff (recolorVertex color v i) e).mpr ⟨hcard, ?_⟩
  rintro ⟨j, hmono⟩
  by_cases hv : v ∈ e
  · have hij : i = j := by simpa [recolorVertex] using hmono v hv
    let C := (Finset.univ : Finset (Fin n)).filter (fun w => color w = i)
    have hsub : e ⊆ insert v C := by
      intro w hw
      by_cases hwv : w = v
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · have hcol : color w = j := by
          simpa only [recolorVertex, ite_eq_right hwv] using hmono w hw
        exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcol.trans hij.symm⟩))
    have hbound : e.card ≤ classSize color i + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le v C)
    rw [hcard] at hbound
    exact (not_lt_of_ge hbound) hsmall
  · apply hnonmono
    refine ⟨j, ?_⟩
    intro w hw
    have hwv : w ≠ v := fun h => hv (h ▸ hw)
    simpa only [recolorVertex, ite_eq_right hwv] using hmono w hw

end KColorable
