module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private def finiteTruncationGap {ι κ : Type*} (L : Finset ι) (R : Finset κ)
    (A x : ι → ℝ) (B y : κ → ℝ) (T : ℝ) : ℝ :=
  (∑ i ∈ L, A i * min T (x i)) - ∑ j ∈ R, B j * min T (y j)

private theorem truncation_chord {l u t θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ht : (1 - θ) * l + θ * u = t) (z : ℝ) :
    (1 - θ) * min l z + θ * min u z ≤ min t z := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'
  apply le_min
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left l z) h1)
      (mul_le_mul_of_nonneg_left (min_le_left u z) hθ)).trans_eq ht
  · calc
      _ ≤ (1 - θ) * z + θ * z := add_le_add (mul_le_mul_of_nonneg_left (min_le_right l z) h1)
        (mul_le_mul_of_nonneg_left (min_le_right u z) hθ)
      _ = z := by ring

private theorem gap_on_knot_interval {ι κ : Type*} (L : Finset ι) (R : Finset κ)
    (A x : ι → ℝ) (B y : κ → ℝ) (hA : ∀ i ∈ L, 0 ≤ A i) {l t u : ℝ}
    (hlt : l ≤ t) (htu : t < u) (hk : ∀ j ∈ R, y j ≤ l ∨ u ≤ y j)
    (hl : 0 ≤ finiteTruncationGap L R A x B y l) (hu : 0 ≤ finiteTruncationGap L R A x B y u) :
    0 ≤ finiteTruncationGap L R A x B y t := by
  let θ := (t - l) / (u - l)
  have hu0 : 0 < u - l := sub_pos.mpr (lt_of_le_of_lt hlt htu)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlt) hu0.le
  have hθ' : θ ≤ 1 := (div_le_iff₀ hu0).mpr (by linarith)
  have hid : θ * (u - l) = t - l := div_mul_cancel₀ _ hu0.ne'
  have ht : (1 - θ) * l + θ * u = t := calc
    _ = l + θ * (u - l) := by ring
    _ = t := by rw [hid]; ring
  have hleft :
      (1 - θ) * (∑ i ∈ L, A i * min l (x i)) + θ * (∑ i ∈ L, A i * min u (x i))
        ≤ ∑ i ∈ L, A i * min t (x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    calc
      _ = A i * ((1 - θ) * min l (x i) + θ * min u (x i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (truncation_chord hθ hθ' ht (x i)) (hA i hi)
  have hright :
      (1 - θ) * (∑ j ∈ R, B j * min l (y j)) + θ * (∑ j ∈ R, B j * min u (y j))
        = ∑ j ∈ R, B j * min t (y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases hk j hj with h | h
    · rw [min_eq_right h, min_eq_right (h.trans hlt), min_eq_right (h.trans (hlt.trans htu.le))]
      ring
    · rw [min_eq_left (hlt.trans (htu.le.trans h)), min_eq_left h, min_eq_left (htu.le.trans h)]
      calc
        _ = B j * ((1 - θ) * l + θ * u) := by ring
        _ = _ := congrArg (fun z : ℝ => B j * z) ht
  calc
    0 ≤ (1 - θ) * finiteTruncationGap L R A x B y l + θ * finiteTruncationGap L R A x B y u :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hθ') hl) (mul_nonneg hθ hu)
    _ = ((1 - θ) * (∑ i ∈ L, A i * min l (x i)) + θ * (∑ i ∈ L, A i * min u (x i))) -
        ((1 - θ) * (∑ j ∈ R, B j * min l (y j)) + θ * (∑ j ∈ R, B j * min u (y j))) := by
      unfold finiteTruncationGap
      ring
    _ ≤ finiteTruncationGap L R A x B y t := sub_le_sub hleft hright.ge

private theorem finite_truncation_test {ι κ : Type*} (L : Finset ι) (R : Finset κ)
    (A x : ι → ℝ) (B y : κ → ℝ) (hA : ∀ i ∈ L, 0 ≤ A i)
    (h0 : 0 ≤ finiteTruncationGap L R A x B y 0)
    (hknot : ∀ j ∈ R, 0 ≤ finiteTruncationGap L R A x B y (y j))
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ finiteTruncationGap L R A x B y t := by
  classical
  let K := insert (0 : ℝ) (R.image y)
  have hz : (0 : ℝ) ∈ K := Finset.mem_insert_self _ _
  have hy (j : κ) (hj : j ∈ R) : y j ∈ K :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hK (v : ℝ) (hv : v ∈ K) : 0 ≤ finiteTruncationGap L R A x B y v := by
    rcases Finset.mem_insert.mp hv with hv | hv
    · subst v
      exact h0
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hknot j hj
  let Lo := K.filter (fun v => v ≤ t)
  have hLo : Lo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hz, ht⟩⟩
  obtain ⟨l, hlLo, hmax⟩ := Finset.exists_max_image Lo id hLo
  have hlK : l ∈ K := (Finset.mem_filter.mp hlLo).1
  have hlt : l ≤ t := (Finset.mem_filter.mp hlLo).2
  have hlow (z : ℝ) (hzK : z ∈ K) (hzt : z ≤ t) : z ≤ l :=
    hmax z (Finset.mem_filter.mpr ⟨hzK, hzt⟩)
  let Hi := K.filter (fun v => t < v)
  by_cases hHi : Hi.Nonempty
  · obtain ⟨u, huHi, hmin⟩ := Finset.exists_min_image Hi id hHi
    have huK : u ∈ K := (Finset.mem_filter.mp huHi).1
    have htu : t < u := (Finset.mem_filter.mp huHi).2
    refine gap_on_knot_interval L R A x B y hA hlt htu ?_ (hK l hlK) (hK u huK)
    intro j hj
    by_cases h : y j ≤ t
    · exact Or.inl (hlow (y j) (hy j hj) h)
    · exact Or.inr (hmin (y j) (Finset.mem_filter.mpr ⟨hy j hj, lt_of_not_ge h⟩))
  · have hcut (j : κ) (hj : j ∈ R) : y j ≤ l := by
      apply hlow (y j) (hy j hj)
      by_contra hb
      exact hHi ⟨y j, Finset.mem_filter.mpr ⟨hy j hj, lt_of_not_ge hb⟩⟩
    have hleft : (∑ i ∈ L, A i * min l (x i)) ≤ ∑ i ∈ L, A i * min t (x i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_min_right (x i) hlt) (hA i hi)
    have hright : (∑ j ∈ R, B j * min l (y j)) = ∑ j ∈ R, B j * min t (y j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [min_eq_right (hcut j hj), min_eq_right ((hcut j hj).trans hlt)]
    have hl := hK l hlK
    unfold finiteTruncationGap at hl ⊢
    linarith only [hl, hleft, hright]

theorem boundary_estimate_of_points
    (hknots : ∀ {c s j : ℕ}, 3 ≤ s → s ≤ c → 1 ≤ j → j < s →
      0 < boundaryH c s (boundaryYPoint c s j)) : BoundaryEstimateGoal := by
  intro c s hs hsc
  have hc : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hc0 : 0 < (c : ℝ) := by linarith
  have hc1 : 0 < (c : ℝ) - 1 := by linarith
  have hx (v : ℕ) : 0 ≤ boundaryX c s (v + 1) := by
    unfold boundaryX
    positivity
  have hy (v : ℕ) : 0 ≤ boundaryYPoint c s (v + 1) := by
    unfold boundaryYPoint
    positivity
  have hzero : boundaryH c s 0 = 0 := by
    have hxmin (v : ℕ) : min 0 (boundaryX c s (v + 1)) = 0 := min_eq_left (hx v)
    have hymin (v : ℕ) : min 0 (boundaryYPoint c s (v + 1)) = 0 := min_eq_left (hy v)
    simp [boundaryH, hxmin, hymin]
  refine ⟨?_, hknots (j := 1) hs hsc (by omega) (by omega)⟩
  intro t ht
  refine finite_truncation_test (Finset.range (s - 1)) (Finset.range (s - 1))
    (fun v => boundaryA c s (v + 1)) (fun v => boundaryX c s (v + 1))
    (fun v => boundaryB c s (v + 1)) (fun v => boundaryYPoint c s (v + 1)) ?_ ?_ ?_ t ht
  · intro v _
    unfold boundaryA
    positivity
  · exact le_of_eq hzero.symm
  · intro v hv
    have hvs := Finset.mem_range.mp hv
    exact (hknots hs hsc (show 1 ≤ v + 1 by omega) (by omega)).le

end KColorable
