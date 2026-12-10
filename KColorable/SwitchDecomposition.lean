module

public import KColorable.TwoBlockExpansion
public import KColorable.LayerSwap

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def switchOutside {n k : ℕ} (color : Fin n → Fin k) (i j : Fin k) : Finset (Fin n) :=
  Finset.univ \ (colorFiber color i ∪ colorFiber color j)

def outsideWeight (r l m : ℕ) {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  if l + m ≤ r ∧ ¬(l + m = r ∧ (l = 0 ∨ m = 0)) then orderedLayer (r - (l + m)) W x else 0

def blockMonomial (N M l m : ℕ) (a b : ℝ) : ℝ :=
  (N.choose l : ℝ) * (M.choose m : ℝ) * a ^ l * b ^ m

private theorem switch_layer_zero {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) :
    orderedLayer 0 W x = 1 := by simp [orderedLayer]

private theorem switch_sum_grid_point {r i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (c : ℝ) :
    (∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
      if l = i ∧ m = j then c else 0) = c := by
  have hiR : i ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hjR : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ l ∈ Finset.range (r + 1), if l = i then c else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = i <;> simp [hl, hjR]
    _ = c := by simp [hiR]

private theorem switch_sum_remove_pure {n r : ℕ} (hr : 0 < r) (W : Finset (Fin n))
    (x : Fin n → ℝ) (D : ℕ → ℕ → ℝ) :
    (∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
      if l + m ≤ r then orderedLayer (r - (l + m)) W x * D l m else 0) =
    (∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1), outsideWeight r l m W x * D l m) +
      D r 0 + D 0 r := by
  have split (l m : ℕ) :
      (if l + m ≤ r then orderedLayer (r - (l + m)) W x * D l m else 0) =
        outsideWeight r l m W x * D l m + (if l = r ∧ m = 0 then D r 0 else 0) +
          (if l = 0 ∧ m = r then D 0 r else 0) := by
    by_cases h1 : l = r ∧ m = 0
    · obtain ⟨hl, hm⟩ := h1
      subst l
      subst m
      simp [outsideWeight, switch_layer_zero, hr.ne']
    · by_cases h2 : l = 0 ∧ m = r
      · obtain ⟨hl, hm⟩ := h2
        subst l
        subst m
        simp [outsideWeight, switch_layer_zero, hr.ne', Ne.symm hr.ne']
      · have hok : ¬(l + m = r ∧ (l = 0 ∨ m = 0)) := by
          rintro ⟨he, hl | hm⟩
          · exact h2 ⟨hl, by omega⟩
          · exact h1 ⟨by omega, hm⟩
        by_cases hle : l + m ≤ r <;> simp [outsideWeight, h1, h2, hok, hle]
  calc
    _ = ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
        (outsideWeight r l m W x * D l m + (if l = r ∧ m = 0 then D r 0 else 0) +
          (if l = 0 ∧ m = r then D 0 r else 0)) :=
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => split l m))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [switch_sum_grid_point (le_refl r) (Nat.zero_le r),
        switch_sum_grid_point (Nat.zero_le r) (le_refl r)]

theorem switch_polyform_difference {n k r : ℕ} (hr : 0 < r) (color : Fin n → Fin k)
    (i j : Fin k) (hij : i ≠ j) (x y : Fin n → ℝ) (a b A B : ℝ)
    (hxi : ∀ v, color v = i → x v = a) (hxj : ∀ v, color v = j → x v = b)
    (hyi : ∀ v, color v = i → y v = A) (hyj : ∀ v, color v = j → y v = B)
    (hout : ∀ v, color v ≠ i → color v ≠ j → y v = x v) :
    polyform r (completeColorable r color) y - polyform r (completeColorable r color) x =
      (r.factorial : ℝ) * ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
        outsideWeight r l m (switchOutside color i j) x *
          (blockMonomial (classSize color i) (classSize color j) l m A B -
           blockMonomial (classSize color i) (classSize color j) l m a b) := by
  classical
  let S := colorFiber color i
  let T := colorFiber color j
  let W := switchOutside color i j
  let D := fun l m => blockMonomial S.card T.card l m A B - blockMonomial S.card T.card l m a b
  let R := Finset.range (r + 1)
  have hW (v : Fin n) : v ∈ W ↔ color v ≠ i ∧ color v ≠ j := by
    simp [W, switchOutside, mem_colorFiber, not_or]
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    exact hij (((mem_colorFiber color i v).mp hvS).symm.trans ((mem_colorFiber color j v).mp hvT))
  have hSW : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvW
    exact ((hW v).mp hvW).1 ((mem_colorFiber color i v).mp hvS)
  have hTW : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro v hvT hvW
    exact ((hW v).mp hvW).2 ((mem_colorFiber color j v).mp hvT)
  have hcover : S ∪ T ∪ W = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi : color v = i
    · exact Or.inl (Or.inl ((mem_colorFiber color i v).mpr hi))
    · by_cases hj : color v = j
      · exact Or.inl (Or.inr ((mem_colorFiber color j v).mpr hj))
      · exact Or.inr ((hW v).mpr ⟨hi, hj⟩)
  have hWx (d : ℕ) : orderedLayer d W y = orderedLayer d W x :=
    orderedLayer_congr_on d W y x (fun v hv => hout v ((hW v).mp hv).1 ((hW v).mp hv).2)
  have hxS (v : Fin n) (hv : v ∈ S) : x v = a := hxi v ((mem_colorFiber color i v).mp hv)
  have hxT (v : Fin n) (hv : v ∈ T) : x v = b := hxj v ((mem_colorFiber color j v).mp hv)
  have hyS (v : Fin n) (hv : v ∈ S) : y v = A := hyi v ((mem_colorFiber color i v).mp hv)
  have hyT (v : Fin n) (hv : v ∈ T) : y v = B := hyj v ((mem_colorFiber color j v).mp hv)
  have hfull : orderedLayer r Finset.univ y - orderedLayer r Finset.univ x =
      (∑ l ∈ R, ∑ m ∈ R, outsideWeight r l m W x * D l m) + D r 0 + D 0 r := by
    have fy := twoBlock_layer_expansion r S T W y A B hST hSW hTW hyS hyT
    have fx := twoBlock_layer_expansion r S T W x a b hST hSW hTW hxS hxT
    rw [hcover] at fy fx
    calc
      _ = ∑ l ∈ R, ∑ m ∈ R,
          if l + m ≤ r then orderedLayer (r - (l + m)) W x * D l m else 0 := by
        rw [fy, fx, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : l + m ≤ r <;> simp only [h, ite_true, ite_false, sub_self, hWx, D,
          blockMonomial, mul_sub]
      _ = _ := switch_sum_remove_pure hr W x D
  let E := fun c => orderedLayer r (colorFiber color c) y - orderedLayer r (colorFiber color c) x
  have hi : E i = D r 0 := by
    change orderedLayer r S y - orderedLayer r S x = _
    rw [orderedLayer_of_constant r S y A hyS, orderedLayer_of_constant r S x a hxS]
    simp [D, blockMonomial]
  have hj : E j = D 0 r := by
    change orderedLayer r T y - orderedLayer r T x = _
    rw [orderedLayer_of_constant r T y B hyT, orderedLayer_of_constant r T x b hxT]
    simp [D, blockMonomial]
  have hrest (c : Fin k) (hci : c ≠ i) (hcj : c ≠ j) : E c = 0 := by
    apply sub_eq_zero.mpr
    apply orderedLayer_congr_on
    intro v hv
    have hc := (mem_colorFiber color c v).mp hv
    exact hout v (fun h => hci (hc.symm.trans h)) (fun h => hcj (hc.symm.trans h))
  have hmono : (∑ c : Fin k, orderedLayer r (colorFiber color c) y) -
      (∑ c : Fin k, orderedLayer r (colorFiber color c) x) = D r 0 + D 0 r := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ c, E c) = ∑ c : Fin k, ((if c = i then D r 0 else 0) + (if c = j then D 0 r else 0)) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hci : c = i
        · subst c
          simp [hij, hi]
        · by_cases hcj : c = j
          · subst c
            simp [Ne.symm hij, hj]
          · simp [hci, hcj, hrest c hci hcj]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [polyform_complete_layer_sub hr color y, polyform_complete_layer_sub hr color x]
  change (r.factorial : ℝ) * (orderedLayer r Finset.univ y - _) -
    (r.factorial : ℝ) * (orderedLayer r Finset.univ x - _) =
      (r.factorial : ℝ) * (∑ l ∈ R, ∑ m ∈ R, outsideWeight r l m W x * D l m)
  linear_combination (r.factorial : ℝ) * hfull - (r.factorial : ℝ) * hmono

end KColorable
