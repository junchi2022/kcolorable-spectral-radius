module

public import KColorable.Definitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem mem_completeColorable_iff {n k r : ℕ}
    (color : Fin n → Fin k) (e : Finset (Fin n)) :
    e ∈ completeColorable r color ↔
      e.card = r ∧ ¬ Monochromatic color e := by
  classical
  simp [completeColorable, Finset.mem_powersetCard]

theorem completeColorable_uniform {n k r : ℕ}
    (color : Fin n → Fin k) : IsUniform r (completeColorable r color) := by
  intro e he
  exact ((mem_completeColorable_iff color e).mp he).1

theorem completeColorable_proper {n k r : ℕ}
    (color : Fin n → Fin k) :
    ProperColoring (completeColorable r color) color := by
  intro e he
  exact ((mem_completeColorable_iff color e).mp he).2

theorem subgraph_of_coloring {n k r : ℕ} {G : Hypergraph n}
    (color : Fin n → Fin k) (hG : IsUniform r G)
    (hc : ProperColoring G color) : G ⊆ completeColorable r color := by
  intro e he
  exact (mem_completeColorable_iff color e).mpr ⟨hG e he, hc e he⟩

theorem polyform_nonneg {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) (hx : Nonnegative x) : 0 ≤ polyform r G x := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro e _
  exact Finset.prod_nonneg (fun v _ => hx v)

theorem polyform_mono_on_nonnegative {n : ℕ} (r : ℕ)
    {G H : Hypergraph n} (hGH : G ⊆ H)
    (x : Fin n → ℝ) (hx : Nonnegative x) :
    polyform r G x ≤ polyform r H x := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum_of_subset_of_nonneg hGH
  intro e _ _
  exact Finset.prod_nonneg (fun v _ => hx v)

theorem lpMass_abs {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpMass p (fun v => |x v|) = lpMass p x := by
  simp [lpMass]

theorem not_maximizer_of_improvement {n : ℕ} {r : ℕ} {p : ℝ}
    {G : Hypergraph n} {x y : Fin n → ℝ}
    (hy : Feasible p y) (hgain : polyform r G x < polyform r G y) :
    ¬ IsMaximizer r p G x := by
  intro hx
  exact (not_lt_of_ge (hx.2 y hy)) hgain

end KColorable
