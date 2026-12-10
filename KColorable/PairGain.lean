module

public import KColorable.PositiveSupport

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem split_edge_product {n : ℕ} (e : Finset (Fin n)) (z : Fin n → ℝ)
    {u v : Fin n} (huv : u ≠ v) :
    (∏ i ∈ e, z i) =
      ((if u ∈ e then z u else 1) * (if v ∈ e then z v else 1)) *
        ∏ i ∈ (e.erase u).erase v, z i := by
  have hremove (t : Finset (Fin n)) (i : Fin n) :
      (∏ j ∈ t, z j) = (if i ∈ t then z i else 1) * ∏ j ∈ t.erase i, z j := by
    by_cases hi : i ∈ t
    · simpa only [ite_eq_left hi] using (Finset.mul_prod_erase t z hi).symm
    · simp [hi]
  calc
    (∏ i ∈ e, z i) = (if u ∈ e then z u else 1) * ∏ i ∈ e.erase u, z i :=
      hremove e u
    _ = (if u ∈ e then z u else 1) * ((if v ∈ e.erase u then z v else 1) *
        ∏ i ∈ (e.erase u).erase v, z i) :=
      congrArg (fun a : ℝ => (if u ∈ e then z u else 1) * a) (hremove (e.erase u) v)
    _ = _ := by
      by_cases hv : v ∈ e
      · have hve : v ∈ e.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
        simp only [ite_eq_left hve, ite_eq_left hv, mul_assoc]
      · have hve : v ∉ e.erase u := fun h => hv (Finset.mem_erase.mp h).2
        simp only [ite_eq_right hve, ite_eq_right hv, mul_assoc]

theorem polyform_swap_midpoint_identity {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) {u v : Fin n} (huv : u ≠ v) :
    polyform r G (fun i => (x i + x (Equiv.swap u v i)) / 2) =
      (polyform r G x + polyform r G (fun i => x (Equiv.swap u v i))) / 2 +
        pairCoefficient r G x u v * (x u - x v) ^ 2 / 4 := by
  classical
  let s := fun i => x (Equiv.swap u v i)
  let m := fun i => (x i + s i) / 2
  have hsu : s u = x v := congrArg x (Equiv.swap_apply_left u v)
  have hsv : s v = x u := congrArg x (Equiv.swap_apply_right u v)
  have hmu : m u = (x u + x v) / 2 := by
    change (x u + s u) / 2 = _
    rw [hsu]
  have hmv : m v = (x v + x u) / 2 := by
    change (x v + s v) / 2 = _
    rw [hsv]
  have hsother (i : Fin n) (hiu : i ≠ u) (hiv : i ≠ v) : s i = x i :=
    congrArg x (Equiv.swap_apply_of_ne_of_ne hiu hiv)
  have hmother (i : Fin n) (hiu : i ≠ u) (hiv : i ≠ v) : m i = x i := by
    change (x i + s i) / 2 = x i
    rw [hsother i hiu hiv]
    ring
  let rest := fun e : Finset (Fin n) => ∏ i ∈ (e.erase u).erase v, x i
  have hrest (e : Finset (Fin n)) (z : Fin n → ℝ)
      (hz : ∀ i, i ≠ u → i ≠ v → z i = x i) :
      (∏ i ∈ (e.erase u).erase v, z i) = rest e := by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨hiv, hi'⟩ := Finset.mem_erase.mp hi
    exact hz i (Finset.mem_erase.mp hi').1 hiv
  have hedge (e : Finset (Fin n)) :
      4 * (∏ i ∈ e, m i) = 2 * (∏ i ∈ e, x i) + 2 * (∏ i ∈ e, s i) +
        (x u - x v) ^ 2 * (if u ∈ e ∧ v ∈ e then rest e else 0) := by
    rw [split_edge_product e m huv, split_edge_product e x huv, split_edge_product e s huv,
      hrest e m hmother, hrest e s hsother]
    change 4 * (((if u ∈ e then m u else 1) * (if v ∈ e then m v else 1)) * rest e) =
      2 * (((if u ∈ e then x u else 1) * (if v ∈ e then x v else 1)) * rest e) +
      2 * (((if u ∈ e then s u else 1) * (if v ∈ e then s v else 1)) * rest e) +
      (x u - x v) ^ 2 * (if u ∈ e ∧ v ∈ e then rest e else 0)
    rw [hmu, hmv, hsu, hsv]
    by_cases hu : u ∈ e <;> by_cases hv : v ∈ e
    all_goals simp [hu, hv]
    all_goals ring
  have hsum : (∑ e ∈ G, 4 * (∏ i ∈ e, m i)) =
      ∑ e ∈ G, (2 * (∏ i ∈ e, x i) + 2 * (∏ i ∈ e, s i) +
        (x u - x v) ^ 2 * (if u ∈ e ∧ v ∈ e then rest e else 0)) :=
    Finset.sum_congr rfl (fun e _ => hedge e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change (r.factorial : ℝ) * (∑ e ∈ G, ∏ i ∈ e, m i) =
    ((r.factorial : ℝ) * (∑ e ∈ G, ∏ i ∈ e, x i) +
      (r.factorial : ℝ) * (∑ e ∈ G, ∏ i ∈ e, s i)) / 2 +
    ((r.factorial : ℝ) * (∑ e ∈ G.filter (fun e => u ∈ e ∧ v ∈ e), rest e)) *
      (x u - x v) ^ 2 / 4
  rw [Finset.sum_filter]
  linear_combination (r.factorial : ℝ) / 4 * hsum

end KColorable
