module

public import KColorable.TwoBlockExpansion
public import KColorable.LayerSwap

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

structure SmoothingPartition {n k : ℕ} (color : Fin n → Fin k) (i j : Fin k)
    (R E C B : Finset (Fin n)) : Prop where
  cover : R ∪ (C ∪ B) = Finset.univ
  outside_disjoint : Disjoint R (C ∪ B)
  large_fiber : colorFiber color i = E ∪ C
  large_disjoint : Disjoint E C
  small_fiber : colorFiber color j = B
  leftover_subset : E ⊆ R

theorem smoothing_polyform_split {n k r : ℕ} (hr : 0 < r) (color : Fin n → Fin k)
    (i j : Fin k) (hij : i ≠ j) (R E C B : Finset (Fin n))
    (h : SmoothingPartition color i j R E C B) (x : Fin n → ℝ) :
    polyform r (completeColorable r color) x = (r.factorial : ℝ) *
      ((∑ f ∈ Finset.range (r + 1),
        (orderedLayer f R x * orderedLayer (r - f) (C ∪ B) x -
          orderedLayer f E x * orderedLayer (r - f) C x)) - orderedLayer r B x -
        ∑ c ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j, orderedLayer r (colorFiber color c) x) := by
  classical
  let t (c : Fin k) := orderedLayer r (colorFiber color c) x
  let U := (Finset.univ : Finset (Fin k))
  have hiU : i ∈ U := Finset.mem_univ i
  have hjU : j ∈ U.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hiSum := Finset.sum_erase_add U t hiU
  have hjSum := Finset.sum_erase_add (U.erase i) t hjU
  have hrest : (∑ c, orderedLayer r (colorFiber color c) x) =
      orderedLayer r (colorFiber color i) x + orderedLayer r (colorFiber color j) x +
        ∑ c ∈ (U.erase i).erase j, t c := by
    change (∑ c ∈ U, t c) = t i + t j + ∑ c ∈ (U.erase i).erase j, t c
    linarith only [hiSum, hjSum]
  have hf := orderedLayer_union r R (C ∪ B) x h.outside_disjoint
  rw [h.cover] at hf
  have he := orderedLayer_union r E C x h.large_disjoint
  rw [polyform_complete_layer_sub hr color x, hrest, h.large_fiber, h.small_fiber, hf, he,
    Finset.sum_sub_distrib]
  dsimp only [U, t]
  ring

theorem smoothing_weighted_gain {r : ℕ} (W Z F D : ℕ → ℝ) (b : ℝ)
    (hW0 : W 0 = 1) (hZ0 : Z 0 = 1)
    (hZ : ∀ f ≤ r, 0 ≤ Z f) (hW : ∀ f ≤ r, Z f ≤ W f)
    (hF : ∀ s ≤ r, 0 ≤ F s) (hD : ∀ s ≤ r, 0 ≤ F s - D s)
    (hstrict : 0 < F r - D r - b) :
    0 < (∑ f ∈ Finset.range (r + 1), (W f * F (r - f) - Z f * D (r - f))) - b := by
  let T (f : ℕ) := W f * F (r - f) - Z f * D (r - f)
  have hnonneg (f : ℕ) (hf : f ∈ Finset.range (r + 1)) : 0 ≤ T f := by
    have hfr : f ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hf)
    have hsr : r - f ≤ r := Nat.sub_le r f
    calc
      0 ≤ (W f - Z f) * F (r - f) + Z f * (F (r - f) - D (r - f)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr (hW f hfr)) (hF _ hsr)) (mul_nonneg (hZ f hfr) (hD _ hsr))
      _ = T f := by dsimp only [T]; ring
  have h0 : T 0 = F r - D r := by simp [T, hW0, hZ0]
  have hsum : T 0 ≤ ∑ f ∈ Finset.range (r + 1), T f :=
    Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.succ_pos r))
  change 0 < (∑ f ∈ Finset.range (r + 1), T f) - b
  exact sub_pos.mpr ((sub_pos.mp hstrict).trans_le (h0.symm.le.trans hsum))

theorem orderedLayer_mono_on_nonnegative {n : ℕ} (s : ℕ) {E R : Finset (Fin n)}
    (hER : E ⊆ R) (x : Fin n → ℝ) (hx : Nonnegative x) :
    orderedLayer s E x ≤ orderedLayer s R x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hER)
  exact fun _ _ _ => Finset.prod_nonneg (fun v _ => hx v)

theorem smoothing_polyform_strict_of_layers {n k r : ℕ} (hr : 0 < r)
    (old new : Fin n → Fin k) (i j : Fin k) (hij : i ≠ j)
    (R E C B C' B' : Finset (Fin n))
    (hold : SmoothingPartition old i j R E C B) (hnew : SmoothingPartition new i j R E C' B')
    (x y : Fin n → ℝ) (hx : Nonnegative x) (hout : ∀ v ∈ R, y v = x v)
    (hrest : ∀ c, c ≠ i → c ≠ j → orderedLayer r (colorFiber new c) y = orderedLayer r (colorFiber old c) x)
    (hfull : ∀ s ≤ r, orderedLayer s (C ∪ B) x ≤ orderedLayer s (C' ∪ B') y)
    (hone : ∀ s ≤ r, orderedLayer s (C ∪ B) x - orderedLayer s C x ≤
      orderedLayer s (C' ∪ B') y - orderedLayer s C' y)
    (hpure : orderedLayer r (C ∪ B) x - orderedLayer r C x - orderedLayer r B x <
      orderedLayer r (C' ∪ B') y - orderedLayer r C' y - orderedLayer r B' y) :
    polyform r (completeColorable r old) x < polyform r (completeColorable r new) y := by
  classical
  let F s := orderedLayer s (C' ∪ B') y - orderedLayer s (C ∪ B) x
  let D s := orderedLayer s C' y - orderedLayer s C x
  let b := orderedLayer r B' y - orderedLayer r B x
  have hF (s : ℕ) (hs : s ≤ r) : 0 ≤ F s := sub_nonneg.mpr (hfull s hs)
  have hD (s : ℕ) (hs : s ≤ r) : 0 ≤ F s - D s := by
    dsimp only [F, D]
    linarith only [hone s hs]
  have hb : 0 < F r - D r - b := by
    dsimp only [F, D, b]
    linarith only [hpure]
  have hg := smoothing_weighted_gain (r := r) (fun f => orderedLayer f R x) (fun f => orderedLayer f E x)
    F D b (by simp [orderedLayer]) (by simp [orderedLayer])
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun v _ => hx v)
    (fun f _ => orderedLayer_mono_on_nonnegative f hold.leftover_subset x hx) hF hD hb
  have hR (f : ℕ) : orderedLayer f R y = orderedLayer f R x := orderedLayer_congr_on f R y x hout
  have hE (f : ℕ) : orderedLayer f E y = orderedLayer f E x :=
    orderedLayer_congr_on f E y x (fun v hv => hout v (hold.leftover_subset hv))
  let Told f := orderedLayer f R x * orderedLayer (r - f) (C ∪ B) x -
    orderedLayer f E x * orderedLayer (r - f) C x
  let Tnew f := orderedLayer f R y * orderedLayer (r - f) (C' ∪ B') y -
    orderedLayer f E y * orderedLayer (r - f) C' y
  have hdiff : (∑ f ∈ Finset.range (r + 1), Tnew f) - (∑ f ∈ Finset.range (r + 1), Told f) =
      ∑ f ∈ Finset.range (r + 1), (orderedLayer f R x * F (r - f) - orderedLayer f E x * D (r - f)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    simp only [Tnew, Told, hR, hE, F, D]
    ring
  have hlocal : (∑ f ∈ Finset.range (r + 1), Told f) - orderedLayer r B x <
      (∑ f ∈ Finset.range (r + 1), Tnew f) - orderedLayer r B' y := by
    change 0 < _ - (orderedLayer r B' y - orderedLayer r B x) at hg
    linarith only [hg, hdiff]
  let U := ((Finset.univ : Finset (Fin k)).erase i).erase j
  have hover : (∑ c ∈ U, orderedLayer r (colorFiber new c) y) =
      ∑ c ∈ U, orderedLayer r (colorFiber old c) x := by
    apply Finset.sum_congr rfl
    intro c hc
    have hcj := Finset.mem_erase.mp hc
    exact hrest c (Finset.mem_erase.mp hcj.2).1 hcj.1
  rw [smoothing_polyform_split hr old i j hij R E C B hold x,
    smoothing_polyform_split hr new i j hij R E C' B' hnew y, hover]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlocal _) (by exact_mod_cast Nat.factorial_pos r)

end KColorable
