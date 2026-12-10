module

public import KColorable.MajorizationArithmetic
public import KColorable.MassOrder
public import KColorable.OneVertexMove

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem mass_lower_from_vertex_move {N M p a b : ℝ}
    (hM : 0 < M) (hNM : M + 1 ≤ N) (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hmove : a * ((N - 1) / M) ≤ b) : (N - 1) * a ^ p ≤ M * b ^ p := by
  let t := (N - 1) / M
  have ht : 1 ≤ t := (le_div_iff₀ hM).mpr (by linarith)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have htM : t * M = N - 1 := div_mul_cancel₀ _ hM.ne'
  have htp : t ≤ t ^ p := calc
    t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le ht hp
  have hab : a ^ p * t ^ p ≤ b ^ p := by
    rw [← Real.mul_rpow ha ht0]
    exact Real.rpow_le_rpow (mul_nonneg ha ht0) hmove (zero_le_one.trans hp)
  calc
    (N - 1) * a ^ p = (t * M) * a ^ p := congrArg (fun z : ℝ => z * a ^ p) htM.symm
    _ = M * (a ^ p * t) := by ring
    _ ≤ M * (a ^ p * t ^ p) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htp (Real.rpow_nonneg ha p)) hM.le
    _ ≤ M * b ^ p := mul_le_mul_of_nonneg_left hab hM.le

private theorem size_weight_positive {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hclass : ∀ v, x v = a (color v)) (c : Fin k) : 0 < classSize color c ∧ 0 < a c := by
  classical
  have hmin := min_class n k r p hr hk hp hn color hext c
  have hs : 0 < classSize color c := by omega
  refine ⟨hs, ?_⟩
  change 0 < (colorFiber color c).card at hs
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hs
  exact (hx v).trans_eq ((hclass v).trans (congrArg a ((mem_colorFiber color c v).mp hv)))

theorem extremal_class_mass_bounds {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hmax : IsMaximizer r p (completeColorable r color) x) (hclass : ∀ v, x v = a (color v))
    (i j : Fin k) (hbig : ∀ c, classSize color c ≤ classSize color i) :
    ((classSize color i : ℝ) - 1) * (a i) ^ p ≤ (classSize color j : ℝ) * (a j) ^ p ∧
    (classSize color j : ℝ) * (a j) ^ p ≤ (classSize color i : ℝ) * (a i) ^ p := by
  have hpos := size_weight_positive hr hk hp hn color hext x a hx hclass
  refine ⟨?_, mass_order n k r p hr hk hp hn color hext x a hx hmax hclass i j (hbig j)⟩
  by_cases heq : classSize color i = classSize color j
  · have hweight := equal_weight_of_equal_class_size hr hk hp hn color hext x a hx hmax hclass i j heq
    rw [← heq, ← hweight]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Real.rpow_nonneg (hpos i).2.le p)
  · have hlt : classSize color j < classSize color i := lt_of_le_of_ne (hbig j) (Ne.symm heq)
    have hstep : classSize color j + 1 ≤ classSize color i := by omega
    have hstepR : (classSize color j : ℝ) + 1 ≤ (classSize color i : ℝ) := by exact_mod_cast hstep
    have hM : 0 < (classSize color j : ℝ) := by exact_mod_cast (hpos j).1
    exact mass_lower_from_vertex_move hM hstepR hp (hpos i).2.le
      (one_vertex_move n k r p hr hk hp hn color hext x a hx hmax hclass i j hbig hlt)

theorem extremal_local_hypothesis_of_gap {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hmax : IsMaximizer r p (completeColorable r color) x) (hclass : ∀ v, x v = a (color v))
    (i j : Fin k) (hbig : ∀ c, classSize color c ≤ classSize color i)
    (hgap : classSize color j + 2 ≤ classSize color i) :
    LocalHypothesis (classSize color j) p (((classSize color j : ℝ) + 2) * (a i) ^ p)
      ((classSize color j : ℝ) * (a j) ^ p) := by
  have hpos := size_weight_positive hr hk hp hn color hext x a hx hclass
  have hM : 0 < (classSize color j : ℝ) := by exact_mod_cast (hpos j).1
  have hM2 : 0 < (classSize color j : ℝ) + 2 := by linarith
  have hA := Real.rpow_pos_of_pos (hpos i).2 p
  have hB := Real.rpow_pos_of_pos (hpos j).2 p
  have hgapR : (classSize color j : ℝ) + 2 ≤ (classSize color i : ℝ) := by exact_mod_cast hgap
  have hbounds := extremal_class_mass_bounds hr hk hp hn color hext x a hx hmax hclass i j hbig
  exact ⟨(hpos j).1, hp, mul_pos hM2 hA, mul_pos hM hB,
    local_ratio_of_structural_bound hM.le hA hgapR hbounds.1⟩

theorem exists_smoothing_block_of_class_gap {n k : ℕ} (color : Fin n → Fin k) (i j : Fin k)
    (hgap : classSize color j + 2 ≤ classSize color i) :
    ∃ C : Finset (Fin n), C ⊆ colorFiber color i ∧ C.card = classSize color j + 2 ∧
      (colorFiber color i \ C).card = classSize color i - (classSize color j + 2) := by
  classical
  have hfit : classSize color j + 2 ≤ (colorFiber color i).card := hgap
  obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hfit
  refine ⟨C, hC, hc, ?_⟩
  calc
    (colorFiber color i \ C).card = (colorFiber color i).card - C.card :=
      by
        have hcard := Finset.card_sdiff_add_card_eq_card hC
        omega
    _ = classSize color i - (classSize color j + 2) :=
      congrArg (fun z : ℕ => classSize color i - z) hc

end KColorable
