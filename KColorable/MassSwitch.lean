module

public import KColorable.MassMonomial
public import KColorable.SwitchMassNorm

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem switch_polyform_comparison {n k r : ℕ} {t a b : ℝ}
    (hr : 0 < r) (ht : 1 ≤ t) (color : Fin n → Fin k) (i j : Fin k)
    (x : Fin n → ℝ) (hij : i ≠ j) (hM : 0 < classSize color j)
    (hMN : classSize color j < classSize color i) (hx : Nonnegative x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hxi : ∀ v, color v = i → x v = a)
    (hxj : ∀ v, color v = j → x v = b)
    (hUV : (classSize color i : ℝ) * a ^ t < (classSize color j : ℝ) * b ^ t) :
    polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (switchedVector color i j a b t x) ∧
    (3 ≤ r → r - 1 ≤ classSize color j → 0 < a →
      polyform r (completeColorable r color) x <
        polyform r (completeColorable r color) (switchedVector color i j a b t x)) := by
  classical
  let N := classSize color i
  let M := classSize color j
  let U := (N : ℝ) * a ^ t
  let V := (M : ℝ) * b ^ t
  let A := (V / (N : ℝ)) ^ (1 / t)
  let B := (U / (M : ℝ)) ^ (1 / t)
  let y := switchedVector color i j a b t x
  let W := switchOutside color i j
  let C := fun l m => outsideWeight r l m W x
  have hN : 0 < N := hM.trans hMN
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmR : 0 < (M : ℝ) := by exact_mod_cast hM
  have htR : 0 < t := zero_lt_one.trans_le ht
  have hU : 0 ≤ U := mul_nonneg hnR.le (Real.rpow_nonneg ha _)
  have hV : 0 ≤ V := mul_nonneg hmR.le (Real.rpow_nonneg hb _)
  have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg hV hnR.le) _
  have hB : 0 ≤ B := Real.rpow_nonneg (div_nonneg hU hmR.le) _
  have hAV : (N : ℝ) * A ^ t = V := block_root_mass hnR hV htR.ne'
  have hBU : (M : ℝ) * B ^ t = U := block_root_mass hmR hU htR.ne'
  have hyi (v : Fin n) (h : color v = i) : y v = A := by
    simp only [y, switchedVector, ite_eq_left h, A, V, N, M]
  have hyj (v : Fin n) (h : color v = j) : y v = B := by
    have hvi : color v ≠ i := fun e => hij (e.symm.trans h)
    simp only [y, switchedVector, ite_eq_right hvi, ite_eq_left h, B, U, N, M]
  have hout (v : Fin n) (hi : color v ≠ i) (hj : color v ≠ j) : y v = x v := by
    simp only [y, switchedVector, ite_eq_right hi, ite_eq_right hj]
  have hdiff : polyform r (completeColorable r color) y - polyform r (completeColorable r color) x =
      (r.factorial : ℝ) * ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
        C l m * (massTerm N M l m t V U - massTerm N M l m t U V) := by
    rw [switch_polyform_difference hr color i j hij x y a b A B hxi hxj hyi hyj hout]
    apply congrArg (fun s : ℝ => (r.factorial : ℝ) * s)
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    have hnew := blockMonomial_eq_massTerm l m hN hM htR hA hB hAV hBU
    have hold := blockMonomial_eq_massTerm (U := U) (V := V) l m hN hM htR ha hb rfl rfl
    change C l m * (blockMonomial N M l m A B - blockMonomial N M l m a b) = _
    rw [hnew, hold]
  have hsym (l m : ℕ) : C l m = C m l := by
    unfold C outsideWeight
    have hguard :
        (l + m ≤ r ∧ ¬(l + m = r ∧ (l = 0 ∨ m = 0))) ↔
          (m + l ≤ r ∧ ¬(m + l = r ∧ (m = 0 ∨ l = 0))) := by
      rw [Nat.add_comm l m, (or_comm : (l = 0 ∨ m = 0) ↔ (m = 0 ∨ l = 0))]
    by_cases h : l + m ≤ r ∧ ¬(l + m = r ∧ (l = 0 ∨ m = 0))
    · rw [ite_eq_left h, ite_eq_left (hguard.mp h)]
      exact congrArg (fun s : ℕ => orderedLayer (r - s) W x) (Nat.add_comm l m)
    · have hs : ¬(m + l ≤ r ∧ ¬(m + l = r ∧ (m = 0 ∨ l = 0))) :=
        fun hp => h (hguard.mpr hp)
      rw [ite_eq_right h, ite_eq_right hs]
  have hC (l m : ℕ) : 0 ≤ C l m := by
    unfold C outsideWeight
    split_ifs
    · exact Finset.sum_nonneg (fun e _ => Finset.prod_nonneg (fun v _ => hx v))
    · exact le_rfl
  have hfac : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  constructor
  · apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg hfac.le (switch_rect_sum_nonneg (r := r) C ht hM hMN.le hU hUV hsym hC)
  · intro hr3 hfit ha0
    have hCs : 0 < C (r - 1) 1 := by
      have hsum : r - 1 + 1 = r := by omega
      have hne : r - 1 ≠ 0 := by omega
      simp [C, outsideWeight, hsum, hne, orderedLayer]
    apply sub_pos.mp
    rw [hdiff]
    exact mul_pos hfac (switch_rect_sum_pos C hr3 ht hMN hfit
      (show 0 < U from mul_pos hnR (Real.rpow_pos_of_pos ha0 _)) hUV hsym hC hCs)

theorem mass_switch_nondec {n k r : ℕ} {t a b : ℝ}
    (ht : 1 ≤ t) (color : Fin n → Fin k) (i j : Fin k) (x : Fin n → ℝ)
    (hij : i ≠ j) (hM : 0 < classSize color j) (hMN : classSize color j < classSize color i)
    (hx : Nonnegative x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxi : ∀ v, color v = i → x v = a) (hxj : ∀ v, color v = j → x v = b)
    (hUV : (classSize color i : ℝ) * a ^ t < (classSize color j : ℝ) * b ^ t) :
    polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (switchedVector color i j a b t x) := by
  by_cases hr : 0 < r
  · exact (switch_polyform_comparison hr ht color i j x hij hM hMN hx ha hb hxi hxj hUV).1
  · have hr0 : r = 0 := by omega
    subst r
    have hE : completeColorable 0 color = ∅ := by
      ext e
      constructor
      · intro he
        obtain ⟨hc, hnot⟩ := (mem_completeColorable_iff color e).mp he
        have he0 := Finset.card_eq_zero.mp hc
        subst e
        exact (hnot ⟨i, by simp⟩).elim
      · simp
    simp [hE, polyform]

theorem strict_mass_switch : StrictMassSwitchGoal := by
  intro n k r t hr ht color i j x a b hij hMN hfit hx ha hb hxi hxj hUV
  have hM : 0 < classSize color j := by omega
  exact ⟨switchedVector_preserves_lpMass color i j a b t x hij (hM.trans hMN)
      hM ha.le hb.le ht hxi hxj,
    (switch_polyform_comparison (r := r) (by omega) ht color i j x hij hM hMN hx
      ha.le hb.le hxi hxj hUV).2 hr hfit ha⟩

end KColorable
