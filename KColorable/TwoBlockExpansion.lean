module

public import KColorable.ColorDecomposition

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private def layerPolynomial {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : Polynomial ℝ :=
  ∏ v ∈ S, (Polynomial.C (x v) * Polynomial.X + 1)

private theorem coeff_finite_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (r : ℕ) : (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]

private theorem layerPolynomial_coeff {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (r : ℕ) : (layerPolynomial S x).coeff r = orderedLayer r S x := by
  classical
  have hpoly : layerPolynomial S x =
      ∑ e ∈ S.powerset, ∏ v ∈ e, (Polynomial.C (x v) * Polynomial.X) := by
    unfold layerPolynomial
    rw [Finset.prod_add (fun v => Polynomial.C (x v) * Polynomial.X)
      (fun _ : Fin n => (1 : Polynomial ℝ)) S]
    simp only [Finset.prod_const_one, mul_one]
  have hedge (e : Finset (Fin n)) :
      (∏ v ∈ e, (Polynomial.C (x v) * Polynomial.X)) =
        Polynomial.C (∏ v ∈ e, x v) * Polynomial.X ^ e.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  have hsets : S.powersetCard r = S.powerset.filter (fun e => e.card = r) := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset]
  rw [hpoly, coeff_finite_sum]
  unfold orderedLayer
  rw [hsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.card = r
  · simp only [hedge, Polynomial.coeff_C_mul_X_pow, ite_eq_left he, ite_eq_left he.symm]
  · simp only [hedge, Polynomial.coeff_C_mul_X_pow, ite_eq_right he, ite_eq_right (Ne.symm he)]

theorem orderedLayer_union {n : ℕ} (r : ℕ) (S T : Finset (Fin n))
    (x : Fin n → ℝ) (h : Disjoint S T) :
    orderedLayer r (S ∪ T) x =
      ∑ l ∈ Finset.range (r + 1), orderedLayer l S x * orderedLayer (r - l) T x := by
  classical
  have hp : layerPolynomial (S ∪ T) x = layerPolynomial S x * layerPolynomial T x := by
    unfold layerPolynomial
    exact Finset.prod_union h
  rw [← layerPolynomial_coeff, hp, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg₂ (· * ·) (layerPolynomial_coeff S x l) (layerPolynomial_coeff T x (r - l))

theorem orderedLayer_of_constant {n : ℕ} (r : ℕ) (S : Finset (Fin n))
    (x : Fin n → ℝ) (a : ℝ) (hS : ∀ v ∈ S, x v = a) :
    orderedLayer r S x = (S.card.choose r : ℝ) * a ^ r := by
  classical
  calc
    orderedLayer r S x = ∑ _e ∈ S.powersetCard r, a ^ r := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨heS, hcard⟩ := Finset.mem_powersetCard.mp he
      calc
        (∏ v ∈ e, x v) = ∏ _v ∈ e, a := Finset.prod_congr rfl (fun v hv => hS v (heS hv))
        _ = a ^ r := by rw [Finset.prod_const, hcard]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

theorem twoBlock_layer_expansion {n : ℕ} (r : ℕ) (S T W : Finset (Fin n))
    (x : Fin n → ℝ) (a b : ℝ) (hST : Disjoint S T) (hSW : Disjoint S W)
    (hTW : Disjoint T W) (hS : ∀ v ∈ S, x v = a) (hT : ∀ v ∈ T, x v = b) :
    orderedLayer r (S ∪ T ∪ W) x =
      ∑ l ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
        if l + m ≤ r then orderedLayer (r - (l + m)) W x *
          ((S.card.choose l : ℝ) * (T.card.choose m : ℝ) * a ^ l * b ^ m) else 0 := by
  classical
  have hd : Disjoint S (T ∪ W) := by
    apply Finset.disjoint_left.mpr
    intro v hvs hv
    rcases Finset.mem_union.mp hv with hvt | hvw
    · exact Finset.disjoint_left.mp hST hvs hvt
    · exact Finset.disjoint_left.mp hSW hvs hvw
  rw [Finset.union_assoc, orderedLayer_union r S (T ∪ W) x hd]
  apply Finset.sum_congr rfl
  intro l hl
  have hlr : l ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  let f := fun m : ℕ => if l + m ≤ r then orderedLayer (r - (l + m)) W x *
    ((S.card.choose l : ℝ) * (T.card.choose m : ℝ) * a ^ l * b ^ m) else 0
  have hext : (∑ m ∈ Finset.range (r - l + 1), f m) = ∑ m ∈ Finset.range (r + 1), f m := by
    apply Finset.sum_subset
    · intro m hm
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega))
    · intro m _ hm
      have hout : ¬ m < r - l + 1 := fun h => hm (Finset.mem_range.mpr h)
      exact ite_eq_right (show ¬ l + m ≤ r by omega)
  change _ = ∑ m ∈ Finset.range (r + 1), f m
  rw [← hext, orderedLayer_of_constant l S x a hS, orderedLayer_union (r - l) T W x hTW,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmr := Finset.mem_range.mp hm
  dsimp only [f]
  rw [ite_eq_left (show l + m ≤ r by omega), orderedLayer_of_constant m T x b hT,
    show r - l - m = r - (l + m) by omega]
  ring

end KColorable
