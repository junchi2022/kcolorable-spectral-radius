module

public import KColorable.Basic

@[expose] public section


set_option autoImplicit false

open scoped BigOperators

namespace KColorable

theorem sum_classSize {n k : ℕ} (color : Fin n → Fin k) :
    (∑ j : Fin k, classSize color j) = n := by
  classical
  have hcard (j : Fin k) :
      classSize color j = ∑ v : Fin n, if color v = j then (1 : ℕ) else 0 := by
    calc
      classSize color j =
          ∑ _v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => color v = j), (1 : ℕ) := by
        simp [classSize]
      _ = _ := by rw [Finset.sum_filter]
  calc
    (∑ j : Fin k, classSize color j) =
        ∑ j : Fin k, ∑ v : Fin n, if color v = j then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun j _ => hcard j)
    _ = ∑ v : Fin n, ∑ j : Fin k, if color v = j then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = n := by simp

theorem exists_classSize_ge_rank {n k r : ℕ} (color : Fin n → Fin k)
    (hsize : (r - 1) * k < n) : ∃ j : Fin k, r ≤ classSize color j := by
  by_contra h
  have hbound (j : Fin k) : classSize color j ≤ r - 1 := by
    have hlt : ¬ r ≤ classSize color j := fun hj => h ⟨j, hj⟩
    omega
  have hsum : (∑ j : Fin k, classSize color j) ≤ ∑ _ : Fin k, (r - 1) :=
    Finset.sum_le_sum (fun j _ => hbound j)
  rw [sum_classSize] at hsum
  have hn : n ≤ (r - 1) * k := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  exact (not_lt_of_ge hn) hsize

end KColorable
