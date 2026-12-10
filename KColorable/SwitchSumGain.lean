module

public import KColorable.SwitchPairGain

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def massTerm (N M l m : ℕ) (t U V : ℝ) : ℝ :=
  switchCoeff N M l m t * U ^ ((l : ℝ) / t) * V ^ ((m : ℝ) / t)

private theorem massPairValue_nondecrease {N M l m : ℕ} {t U V : ℝ}
    (ht : 1 ≤ t) (hM : 0 < M) (hMN : M ≤ N) (hm : m < l)
    (hU : 0 ≤ U) (hUV : U < V) :
    massPairValue N M l m t U V ≤ massPairValue N M l m t V U := by
  rcases eq_or_lt_of_le hU with hzero | hpos
  · subst U
    have hl : (0 : ℕ) < l := (Nat.zero_le m).trans_lt hm
    have hα : 0 < (l : ℝ) / t := div_pos (by exact_mod_cast hl) (zero_lt_one.trans_le ht)
    apply sub_nonneg.mp
    unfold massPairValue
    rw [paired_switch_identity]
    apply mul_nonneg (sub_nonneg.mpr (switchCoeff_le ht hM hMN hm.le))
    rw [Real.zero_rpow hα.ne', mul_zero, sub_zero]
    exact mul_nonneg (Real.rpow_nonneg hUV.le _) (Real.rpow_nonneg (le_refl 0) _)
  · exact massPairValue_le_switch ht hM hMN hm hpos hUV

private def gainCell (N M : ℕ) (t U V : ℝ) (C : ℕ → ℕ → ℝ) (l m : ℕ) : ℝ :=
  C l m * (massTerm N M l m t V U - massTerm N M l m t U V)

private theorem gainCell_add_flip (N M : ℕ) (t U V : ℝ) (C : ℕ → ℕ → ℝ)
    (hsym : ∀ l m, C l m = C m l) (l m : ℕ) :
    gainCell N M t U V C l m + gainCell N M t U V C m l = C l m *
      (massPairValue N M l m t V U - massPairValue N M l m t U V) := by
  unfold gainCell massTerm massPairValue
  rw [← hsym l m]
  ring

private theorem gainCell_add_flip_nonneg {N M : ℕ} {t U V : ℝ} (C : ℕ → ℕ → ℝ)
    (ht : 1 ≤ t) (hM : 0 < M) (hMN : M ≤ N) (hU : 0 ≤ U) (hUV : U < V)
    (hsym : ∀ l m, C l m = C m l) (hC : ∀ l m, 0 ≤ C l m) (l m : ℕ) :
    0 ≤ gainCell N M t U V C l m + gainCell N M t U V C m l := by
  rcases lt_trichotomy m l with hml | heq | hlm
  · rw [gainCell_add_flip N M t U V C hsym l m]
    exact mul_nonneg (hC l m)
      (sub_nonneg.mpr (massPairValue_nondecrease ht hM hMN hml hU hUV))
  · subst m
    have hz : gainCell N M t U V C l l = 0 := by
      unfold gainCell massTerm
      ring
    simp only [hz, add_zero, le_refl]
  · rw [add_comm (gainCell N M t U V C l m) (gainCell N M t U V C m l),
      gainCell_add_flip N M t U V C hsym m l]
    exact mul_nonneg (hC m l)
      (sub_nonneg.mpr (massPairValue_nondecrease ht hM hMN hlm hU hUV))

private theorem sum_transposed_pairs (S : Finset ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ l ∈ S, ∑ m ∈ S, (G l m + G m l)) =
      (∑ l ∈ S, ∑ m ∈ S, G l m) + (∑ l ∈ S, ∑ m ∈ S, G l m) := by
  have htr : (∑ l ∈ S, ∑ m ∈ S, G m l) = ∑ l ∈ S, ∑ m ∈ S, G l m := Finset.sum_comm
  calc
    _ = (∑ l ∈ S, ∑ m ∈ S, G l m) + (∑ l ∈ S, ∑ m ∈ S, G m l) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := congrArg (fun v : ℝ => (∑ l ∈ S, ∑ m ∈ S, G l m) + v) htr

theorem switch_rect_sum_nonneg {N M r : ℕ} {t U V : ℝ}
    (C : ℕ → ℕ → ℝ) (ht : 1 ≤ t) (hM : 0 < M) (hMN : M ≤ N)
    (hU : 0 ≤ U) (hUV : U < V)
    (hsym : ∀ l m, C l m = C m l) (hC : ∀ l m, 0 ≤ C l m) :
    0 ≤ ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
      C l m * (massTerm N M l m t V U - massTerm N M l m t U V) := by
  let S := Finset.range (r + 1)
  let G := gainCell N M t U V C
  have htotal : 0 ≤ ∑ l ∈ S, ∑ m ∈ S, (G l m + G m l) := by
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg
      (fun m _ => gainCell_add_flip_nonneg C ht hM hMN hU hUV hsym hC l m))
  have hdouble := sum_transposed_pairs S G
  change 0 ≤ ∑ l ∈ S, ∑ m ∈ S, G l m
  linarith only [htotal, hdouble]

theorem switch_rect_sum_pos {N M r : ℕ} {t U V : ℝ}
    (C : ℕ → ℕ → ℝ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hMN : M < N)
    (hfit : r - 1 ≤ M) (hU : 0 < U) (hUV : U < V)
    (hsym : ∀ l m, C l m = C m l) (hC : ∀ l m, 0 ≤ C l m)
    (hCs : 0 < C (r - 1) 1) :
    0 < ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
      C l m * (massTerm N M l m t V U - massTerm N M l m t U V) := by
  let S := Finset.range (r + 1)
  let G := gainCell N M t U V C
  let P := fun l m => G l m + G m l
  have hM : 0 < M := by omega
  have hn (l m : ℕ) : 0 ≤ P l m :=
    gainCell_add_flip_nonneg C ht hM hMN.le hU.le hUV hsym hC l m
  have hcell : 0 < P (r - 1) 1 := by
    change 0 < gainCell N M t U V C (r - 1) 1 + gainCell N M t U V C 1 (r - 1)
    rw [gainCell_add_flip N M t U V C hsym]
    exact mul_pos hCs (sub_pos.mpr (massPairValue_rank_sub_one_strict hr ht hMN hfit hU hUV))
  have h1 : 1 ∈ S := Finset.mem_range.mpr (by omega)
  have hr1 : r - 1 ∈ S := Finset.mem_range.mpr (by omega)
  have hrow : 0 < ∑ m ∈ S, P (r - 1) m :=
    hcell.trans_le (Finset.single_le_sum (fun m _ => hn (r - 1) m) h1)
  have htotal : 0 < ∑ l ∈ S, ∑ m ∈ S, P l m :=
    hrow.trans_le (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun m _ => hn l m)) hr1)
  have hdouble := sum_transposed_pairs S G
  change 0 < ∑ l ∈ S, ∑ m ∈ S, G l m
  change 0 < ∑ l ∈ S, ∑ m ∈ S, (G l m + G m l) at htotal
  linarith only [htotal, hdouble]

end KColorable
