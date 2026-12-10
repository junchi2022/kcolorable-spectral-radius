module

public import KColorable.LayerSwap
public import KColorable.RecolorEdges

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem inserted_class_layer_change {n d : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) (u : Fin n) (a : ℝ) (hu : u ∉ S) (hx : ∀ w ∈ S, x w = a) :
    orderedLayer (d + 1) (insert u S) x - orderedLayer (d + 1) S x =
      x u * (S.card.choose d : ℝ) * a ^ d := by
  classical
  let y := fun w => if w = u then (0 : ℝ) else x w
  have hsub : S.powersetCard (d + 1) ⊆ (insert u S).powersetCard (d + 1) :=
    Finset.powersetCard_mono (Finset.subset_insert u S)
  have hsum : orderedLayer (d + 1) S y = orderedLayer (d + 1) (insert u S) y := by
    apply Finset.sum_subset hsub
    intro e he hnot
    have hue : u ∈ e := by
      by_contra hn
      apply hnot
      obtain ⟨hes, hcard⟩ := Finset.mem_powersetCard.mp he
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hcard⟩
      intro w hw
      rcases Finset.mem_insert.mp (hes hw) with h | h
      · exact (hn (h ▸ hw)).elim
      · exact h
    exact Finset.prod_eq_zero hue (show y u = 0 from ite_eq_left rfl)
  have hext : orderedLayer (d + 1) (insert u S) y = orderedLayer (d + 1) S x := by
    apply hsum.symm.trans
    apply orderedLayer_congr_on
    intro w hw
    exact ite_eq_right (show w ≠ u from fun h => hu (h ▸ hw))
  have hold (w : Fin n) (hw : w ∈ insert u S) (hne : w ≠ u) : x w = a :=
    hx w ((Finset.mem_insert.mp hw).resolve_left hne)
  have hy (w : Fin n) (hw : w ∈ insert u S) (hne : w ≠ u) : y w = a :=
    (show y w = x w from ite_eq_right hne).trans (hold w hw hne)
  have hgain := orderedLayer_sub_of_one_change (d := d) (insert u S) y x u a
    (Finset.mem_insert_self _ _) hy hold
  have hyu : y u = 0 := ite_eq_left rfl
  have hcard : (insert u S).card - 1 = S.card := by simp [hu]
  simpa only [hext, hyu, sub_zero, hcard] using hgain

theorem recolor_polyform_difference {n k : ℕ} (d : ℕ) (color : Fin n → Fin k)
    (x : Fin n → ℝ) (u : Fin n) {i j : Fin k} (hij : i ≠ j) (hu : color u = i)
    (a b : ℝ) (hi : ∀ v, color v = i → x v = a) (hj : ∀ v, color v = j → x v = b) :
    polyform (d + 1) (completeColorable (d + 1) (recolorVertex color u j)) x -
      polyform (d + 1) (completeColorable (d + 1) color) x =
        ((d + 1).factorial : ℝ) * a *
          ((((classSize color i - 1).choose d : ℕ) : ℝ) * a ^ d -
            ((classSize color j).choose d : ℝ) * b ^ d) := by
  classical
  let newColor := recolorVertex color u j
  have hui : u ∈ colorFiber color i := (mem_colorFiber color i u).mpr hu
  have huj : u ∉ colorFiber color j := fun h => hij (hu.symm.trans ((mem_colorFiber color j u).mp h))
  have hI : colorFiber newColor i = (colorFiber color i).erase u := by
    ext w
    by_cases h : w = u
    · subst w
      simp [newColor, recolorVertex, mem_colorFiber, Ne.symm hij]
    · simp [newColor, recolorVertex, mem_colorFiber, Finset.mem_erase, h]
  have hJ : colorFiber newColor j = insert u (colorFiber color j) := by
    ext w
    by_cases h : w = u
    · subst w
      simp [newColor, recolorVertex, mem_colorFiber]
    · simp [newColor, recolorVertex, mem_colorFiber, h]
  let D := fun c => orderedLayer (d + 1) (colorFiber color c) x -
    orderedLayer (d + 1) (colorFiber newColor c) x
  have hDi : D i = a * (((classSize color i - 1).choose d : ℕ) : ℝ) * a ^ d := by
    dsimp only [D]
    rw [hI]
    have hc := inserted_class_layer_change (d := d) ((colorFiber color i).erase u) x u a
      (fun h => (Finset.mem_erase.mp h).1 rfl)
      (fun w hw => hi w ((mem_colorFiber color i w).mp (Finset.mem_erase.mp hw).2))
    rw [Finset.insert_erase hui, Finset.card_erase_of_mem hui, hi u hu] at hc
    exact hc
  have hDj : D j = -(a * ((classSize color j).choose d : ℝ) * b ^ d) := by
    dsimp only [D]
    rw [hJ]
    have hc := inserted_class_layer_change (d := d) (colorFiber color j) x u b huj
      (fun w hw => hj w ((mem_colorFiber color j w).mp hw))
    rw [hi u hu] at hc
    change orderedLayer (d + 1) (colorFiber color j) x -
      orderedLayer (d + 1) (insert u (colorFiber color j)) x =
        -(a * ((colorFiber color j).card.choose d : ℝ) * b ^ d)
    linear_combination -hc
  have hrest (c : Fin k) (hci : c ≠ i) (hcj : c ≠ j) : D c = 0 := by
    have hf : colorFiber newColor c = colorFiber color c := by
      ext w
      by_cases h : w = u
      · subst w
        simp [newColor, recolorVertex, mem_colorFiber, hu, Ne.symm hci, Ne.symm hcj]
      · simp [newColor, recolorVertex, mem_colorFiber, h]
    simp only [D, hf, sub_self]
  have hsum : (∑ c, D c) = D i + D j := by
    calc
      _ = ∑ c : Fin k, ((if c = i then D i else 0) + (if c = j then D j else 0)) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hci : c = i
        · subst c
          simp [hij]
        · by_cases hcj : c = j
          · subst c
            simp [Ne.symm hij]
          · simp [hci, hcj, hrest c hci hcj]
      _ = _ := by simp [Finset.sum_add_distrib]
  change polyform (d + 1) (completeColorable (d + 1) newColor) x - _ = _
  rw [polyform_complete_layer_sub (Nat.succ_pos d) newColor x,
    polyform_complete_layer_sub (Nat.succ_pos d) color x]
  have hdiff : (∑ c, orderedLayer (d + 1) (colorFiber color c) x) -
        (∑ c, orderedLayer (d + 1) (colorFiber newColor c) x) =
        a * (((classSize color i - 1).choose d : ℕ) : ℝ) * a ^ d -
        a * ((classSize color j).choose d : ℝ) * b ^ d := by
    rw [← Finset.sum_sub_distrib]
    change (∑ c, D c) = _
    rw [hsum, hDi, hDj, sub_eq_add_neg]
  linear_combination ((d + 1).factorial : ℝ) * hdiff

end KColorable
