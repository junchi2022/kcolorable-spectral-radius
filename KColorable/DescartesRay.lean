module

public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private def PositiveStaysNonnegative (a b : ℝ) : Prop := 0 < a → 0 ≤ b

private theorem changes_le_prepend (a : ℝ) (L : List ℝ) :
    adjacentSignChanges L ≤ adjacentSignChanges (a :: L) := by
  cases L with
  | nil => simp [adjacentSignChanges]
  | cons b T =>
    change adjacentSignChanges (b :: T) ≤
      (if a * b < 0 then 1 else 0) + adjacentSignChanges (b :: T)
    omega

private theorem changes_from_negative_to_positive (L : List ℝ) (p : ℝ) (hp : 0 < p) :
    ∀ a : ℝ, a < 0 → (∀ c ∈ L, c ≠ 0) → 0 < adjacentSignChanges (a :: (L ++ [p])) := by
  induction L with
  | nil =>
    intro a ha _
    simp [adjacentSignChanges, mul_neg_of_neg_of_pos ha hp]
  | cons b T ih =>
    intro a ha hn
    change 0 < (if a * b < 0 then 1 else 0) + adjacentSignChanges (b :: (T ++ [p]))
    by_cases hb : b < 0
    · have hnext := ih b hb (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      omega
    · have hbp : 0 < b := lt_of_le_of_ne (le_of_not_gt hb) (hn b (by simp)).symm
      rw [ite_eq_left (mul_neg_of_neg_of_pos ha hbp)]
      omega

private theorem ordered_nonzero_list (L : List ℝ) (p : ℝ) (hp : 0 < p) :
    (∀ c ∈ L, c ≠ 0) → adjacentSignChanges (L ++ [p]) ≤ 1 →
      (L ++ [p]).Pairwise PositiveStaysNonnegative := by
  induction L with
  | nil => simp
  | cons a T ih =>
    intro hn hc
    have hnT (b : ℝ) (hb : b ∈ T) : b ≠ 0 := hn b (List.mem_cons_of_mem _ hb)
    have hT := ih hnT ((changes_le_prepend a (T ++ [p])).trans hc)
    apply List.pairwise_cons.mpr
    refine ⟨?_, hT⟩
    intro b hb ha
    cases T with
    | nil =>
      have hbp : b = p := by simpa using hb
      exact hp.le.trans_eq hbp.symm
    | cons c T =>
      have hcp : 0 < c := by
        by_contra h
        have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt h) (hnT c (by simp))
        have htail := changes_from_negative_to_positive T p hp c hcn
          (fun j hj => hnT j (List.mem_cons_of_mem _ hj))
        change (if a * c < 0 then 1 else 0) + adjacentSignChanges (c :: (T ++ [p])) ≤ 1 at hc
        rw [ite_eq_left (mul_neg_of_pos_of_neg ha hcn)] at hc
        omega
      rcases List.mem_cons.mp hb with heq | htail
      · exact hcp.le.trans_eq heq.symm
      · exact (List.pairwise_cons.mp hT).1 b htail hcp

private theorem insert_zero_coefficients (L : List ℝ) :
    (L.filter (fun a => decide (a ≠ 0))).Pairwise PositiveStaysNonnegative →
      L.Pairwise PositiveStaysNonnegative := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro hc
    by_cases ha : a = 0
    · subst a
      have hL : (L.filter (fun b => decide (b ≠ 0))).Pairwise PositiveStaysNonnegative := by
        simpa using hc
      exact List.pairwise_cons.mpr ⟨fun _ _ h => (lt_irrefl (0 : ℝ) h).elim, ih hL⟩
    · have hhead :
          (a :: L.filter (fun b => decide (b ≠ 0))).Pairwise PositiveStaysNonnegative := by
        simpa [ha] using hc
      obtain ⟨hrest, htail⟩ := List.pairwise_cons.mp hhead
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih htail⟩
      intro b hb hap
      by_cases hz : b = 0
      · exact le_of_eq hz.symm
      · exact hrest b (List.mem_filter.mpr ⟨hb, decide_eq_true hz⟩) hap

theorem coefficient_sign_threshold (f : Polynomial ℝ)
    (hlead : 0 < f.leadingCoeff) (hchanges : coefficientSignChanges f ≤ 1) :
    ∃ d : ℕ, (∀ i < d, f.coeff i ≤ 0) ∧
      ∀ i, d ≤ i → i ≤ f.natDegree → 0 ≤ f.coeff i := by
  classical
  let L := (List.range (f.natDegree + 1)).map f.coeff
  let T := ((List.range f.natDegree).map f.coeff).filter (fun b => decide (b ≠ 0))
  have hp : 0 < f.coeff f.natDegree := hlead
  have happ : L.filter (fun b => decide (b ≠ 0)) = T ++ [f.coeff f.natDegree] := by
    dsimp only [L, T]
    rw [List.range_succ, List.map_append, List.filter_append]
    simp
    rintro rfl
    simp at hlead
  have hNZ (b : ℝ) (hb : b ∈ T) : b ≠ 0 := by
    have hb' := (List.mem_filter.mp hb).2
    exact of_decide_eq_true hb'
  change adjacentSignChanges (L.filter (fun b => decide (b ≠ 0))) ≤ 1 at hchanges
  rw [happ] at hchanges
  have ho : L.Pairwise PositiveStaysNonnegative := by
    apply insert_zero_coefficients
    rw [happ]
    exact ordered_nonzero_list T (f.coeff f.natDegree) hp hNZ hchanges
  have hr (i j : ℕ) (hij : i < j) (hj : j ≤ f.natDegree) :
      0 < f.coeff i → 0 ≤ f.coeff j := by
    have hil : i < L.length := by simpa [L] using (show i < f.natDegree + 1 by omega)
    have hjl : j < L.length := by simpa [L] using (show j < f.natDegree + 1 by omega)
    have h := List.pairwise_iff_getElem.mp ho i j hil hjl hij
    simpa [L, PositiveStaysNonnegative] using h
  have hex : ∃ i : ℕ, 0 < f.coeff i := ⟨f.natDegree, hp⟩
  let d := Nat.find hex
  have hd : 0 < f.coeff d := Nat.find_spec hex
  refine ⟨d, ?_, ?_⟩
  · intro i hid
    exact le_of_not_gt (fun h => (not_le_of_gt hid) (Nat.find_min' hex h))
  · intro i hdi hin
    rcases eq_or_lt_of_le hdi with h | h
    · exact h ▸ hd.le
    · exact hr d i h hin hd

theorem descartes_ray : DescartesRayGoal := by
  classical
  intro f _ hlead hchanges X0 hx hval X hX
  obtain ⟨d, hbefore, hafter⟩ := coefficient_sign_threshold f hlead hchanges
  let q := X / X0
  have hq : 1 ≤ q := (le_div_iff₀ hx).mpr (by simpa only [one_mul] using hX)
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hXeq : X = X0 * q := calc
    X = X / X0 * X0 := (div_mul_cancel₀ X hx.ne').symm
    _ = X0 * q := mul_comm _ _
  have hterm (i : ℕ) (hi : i ∈ Finset.range (f.natDegree + 1)) :
      q ^ d * (f.coeff i * X0 ^ i) ≤ f.coeff i * X ^ i := by
    have hcomp : q ^ d * (f.coeff i * X0 ^ i) ≤ q ^ i * (f.coeff i * X0 ^ i) := by
      by_cases hid : i < d
      · exact mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hq hid.le)
          (mul_nonpos_of_nonpos_of_nonneg (hbefore i hid) (pow_nonneg hx.le i))
      · have hi' := Finset.mem_range.mp hi
        have hdi := le_of_not_gt hid
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hdi)
          (mul_nonneg (hafter i hdi (by omega)) (pow_nonneg hx.le i))
    calc
      _ ≤ q ^ i * (f.coeff i * X0 ^ i) := hcomp
      _ = f.coeff i * X ^ i := by rw [hXeq, mul_pow]; ring
  have hall : q ^ d * f.eval X0 ≤ f.eval X := by
    rw [Polynomial.eval_eq_sum_range X0, Polynomial.eval_eq_sum_range X, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  exact (mul_pos (pow_pos hqpos d) hval).trans_le hall

end KColorable
