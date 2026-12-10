module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private def powerSecant (α d u : ℝ) : ℝ := (u ^ α - d ^ α) / (u - d)

private theorem powerSecant_mul {α d u : ℝ} (hdu : d < u) :
    powerSecant α d u * (u - d) = u ^ α - d ^ α :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hdu.ne')

private theorem powerSecant_pos {α d u : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hdu : d < u) :
    0 < powerSecant α d u :=
  div_pos (sub_pos.mpr (Real.rpow_lt_rpow hd hdu hα)) (sub_pos.mpr hdu)

private theorem powerSecant_decreases {α d x u : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hd : 0 ≤ d) (hdx : d < x) (hxu : x < u) :
    powerSecant α x u < powerSecant α d x := by
  have hconc : StrictConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ α) :=
    Real.strictConcaveOn_rpow hα hα'
  exact (strictConcaveOn_iff_slope_strict_anti_adjacent.mp hconc).2 hd
    ((hd.trans hdx.le).trans hxu.le) hdx hxu

private theorem interpolate_power_knots {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (S : Finset ℝ) : ∀ (u : ℝ), 0 < u → (∀ t ∈ S, 0 < t) → (∀ t ∈ S, t < u) →
      ∃ (d : ℝ) (W : ℝ → ℝ), 0 ≤ d ∧ d < u ∧ (∀ t ∈ S, 0 < W t) ∧
        ∀ z ∈ insert u S, z ^ α = powerSecant α d u * z + ∑ t ∈ S, W t * min t z := by
  classical
  refine Finset.induction_on_max S ?_ ?_
  · intro u hu _ _
    refine ⟨0, fun _ => 0, le_rfl, hu, by simp, ?_⟩
    intro z hz
    have hzu : z = u := by simpa using hz
    subst z
    have he := powerSecant_mul (α := α) hu
    simpa [Real.zero_rpow hα.ne'] using he.symm
  · intro x S htop ih u _ hpos hupper
    have hx : 0 < x := hpos x (Finset.mem_insert_self _ _)
    have hxu : x < u := hupper x (Finset.mem_insert_self _ _)
    have hneg : x ∉ S := fun h => (lt_irrefl x) (htop x h)
    obtain ⟨d, W, hd, hdx, hW, hrep⟩ :=
      ih x hx (fun t ht => hpos t (Finset.mem_insert_of_mem ht)) htop
    let c := powerSecant α d x
    let c' := powerSecant α x u
    have hlt : c' < c := powerSecant_decreases hα hα' hd hdx hxu
    let W' := fun t : ℝ => if t = x then c - c' else W t
    refine ⟨x, W', hx.le, hxu, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simpa only [W', ite_eq_left rfl] using (sub_pos.mpr hlt)
      · simpa only [W', ite_eq_right (htop t ht).ne] using hW t ht
    · have hsum (z : ℝ) : (∑ t ∈ insert x S, W' t * min t z) =
          (c - c') * min x z + ∑ t ∈ S, W t * min t z := by
        rw [Finset.sum_insert hneg]
        have hwx : W' x = c - c' := ite_eq_left rfl
        rw [hwx]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        rw [show W' t = W t from ite_eq_right (htop t ht).ne]
      intro z hz
      change z ^ α = c' * z + ∑ t ∈ insert x S, W' t * min t z
      rw [hsum]
      rcases Finset.mem_insert.mp hz with hzu | hz
      · rw [hzu, min_eq_left hxu.le]
        have hsum' : (∑ t ∈ S, W t * min t u) = ∑ t ∈ S, W t * min t x := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [min_eq_left ((htop t ht).le.trans hxu.le), min_eq_left (htop t ht).le]
        rw [hsum']
        have hux : c' * (u - x) = u ^ α - x ^ α := powerSecant_mul hxu
        have hxx : x ^ α = c * x + ∑ t ∈ S, W t * min t x :=
          hrep x (Finset.mem_insert_self _ _)
        linarith only [hux, hxx]
      · have hzx : z ≤ x := by
          rcases Finset.mem_insert.mp hz with rfl | h
          · exact le_rfl
          · exact (htop z h).le
        rw [min_eq_right hzx]
        calc
          z ^ α = c * z + ∑ t ∈ S, W t * min t z := hrep z hz
          _ = _ := by ring

private theorem positive_power_kernel {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (S : Finset ℝ) (hne : S.Nonempty) (hpos : ∀ t ∈ S, 0 < t) :
    ∃ (K : Finset ℝ) (W : ℝ → ℝ), S ⊆ K ∧ (∀ t ∈ K, 0 < t ∧ 0 < W t) ∧
      ∀ z ∈ S, z ^ α = ∑ t ∈ K, W t * min t z := by
  classical
  let u := S.max' hne + 1
  have htop (t : ℝ) (ht : t ∈ S) : t < u := by
    have hle := S.le_max' t ht
    dsimp only [u]
    linarith
  have hu : 0 < u := (hpos _ (S.max'_mem hne)).trans (htop _ (S.max'_mem hne))
  obtain ⟨d, w, hd, hdu, hw, hrep⟩ := interpolate_power_knots hα hα' S u hu hpos htop
  have hnu : u ∉ S := fun h => (lt_irrefl u) (htop u h)
  let W := fun t : ℝ => if t = u then powerSecant α d u else w t
  refine ⟨insert u S, W, Finset.subset_insert _ _, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hu, by simpa only [W, ite_eq_left rfl] using powerSecant_pos hα hd hdu⟩
    · exact ⟨hpos t ht, by simpa only [W, ite_eq_right (htop t ht).ne] using hw t ht⟩
  · intro z hz
    rw [Finset.sum_insert hnu, min_eq_right (htop z hz).le,
      show W u = powerSecant α d u from ite_eq_left rfl]
    rw [hrep z (Finset.mem_insert_of_mem hz)]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [show W t = w t from ite_eq_right (htop t ht).ne]

private theorem weighted_power_kernel {a : ℕ} {α : ℝ} (A x : Fin a → ℝ)
    (K : Finset ℝ) (W : ℝ → ℝ)
    (hrep : ∀ i, (x i) ^ α = ∑ t ∈ K, W t * min t (x i)) :
    (∑ i : Fin a, A i * (x i) ^ α) = ∑ t ∈ K, W t * ∑ i : Fin a, A i * min t (x i) := by
  classical
  calc
    (∑ i : Fin a, A i * (x i) ^ α) = ∑ i : Fin a, ∑ t ∈ K, A i * (W t * min t (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrep i, Finset.mul_sum]
    _ = ∑ t ∈ K, ∑ i : Fin a, A i * (W t * min t (x i)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem stop_loss_power : StopLossPowerGoal := by
  classical
  intro a b A x B y α hα hα' hx hy htr
  have bound_at (T : ℝ) (hT : 0 < T) : 0 ≤ momentDifference A x B y α ∧
      (0 < truncatedDifference A x B y T → 0 < momentDifference A x B y α) := by
    let S : Finset ℝ := insert T (Finset.univ.image x ∪ Finset.univ.image y)
    have hTS : T ∈ S := Finset.mem_insert_self _ _
    have hxs (i : Fin a) : x i ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
    have hys (j : Fin b) : y j ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))
    have hpos (t : ℝ) (ht : t ∈ S) : 0 < t := by
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact hT
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (hx i).2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
        exact (hy j).2
    obtain ⟨K, W, hSK, hposK, hrep⟩ := positive_power_kernel hα hα' S ⟨T, hTS⟩ hpos
    have hidentity : momentDifference A x B y α = ∑ t ∈ K, W t * truncatedDifference A x B y t := by
      unfold momentDifference
      rw [weighted_power_kernel A x K W (fun i => hrep _ (hxs i)),
        weighted_power_kernel B y K W (fun j => hrep _ (hys j)), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      unfold truncatedDifference
      ring
    have hterm (t : ℝ) (ht : t ∈ K) : 0 ≤ W t * truncatedDifference A x B y t :=
      mul_nonneg (hposK t ht).2.le (htr t (hposK t ht).1.le)
    rw [hidentity]
    refine ⟨Finset.sum_nonneg hterm, ?_⟩
    intro hstrict
    exact (mul_pos (hposK T (hSK hTS)).2 hstrict).trans_le (Finset.single_le_sum hterm (hSK hTS))
  constructor
  · exact (bound_at 1 zero_lt_one).1
  · rintro ⟨T, hT, hstrict⟩
    exact (bound_at T hT).2 hstrict

end KColorable
