module

public import KColorable.ColorDecomposition

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem orderedLayer_congr_on {n : ℕ} (r : ℕ) (S : Finset (Fin n))
    (x z : Fin n → ℝ) (h : ∀ w ∈ S, x w = z w) :
    orderedLayer r S x = orderedLayer r S z := by
  unfold orderedLayer
  apply Finset.sum_congr rfl
  intro e he
  exact Finset.prod_congr rfl (fun w hw => h w ((Finset.mem_powersetCard.mp he).1 hw))

private theorem card_layers_through_vertex {n d : ℕ} (S : Finset (Fin n))
    (u : Fin n) (hu : u ∈ S) :
    ((S.powersetCard (d + 1)).filter (fun e => u ∈ e)).card = (S.card - 1).choose d := by
  classical
  have hcount :
      ((S.powersetCard (d + 1)).filter (fun e => u ∈ e)).card =
        ((S.erase u).powersetCard d).card := by
    apply Finset.card_bij (fun e _ => e.erase u)
    · intro e he
      obtain ⟨hE, hue⟩ := Finset.mem_filter.mp he
      obtain ⟨heS, hcard⟩ := Finset.mem_powersetCard.mp hE
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨hwu, hwe⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_erase.mpr ⟨hwu, heS hwe⟩
      · simp [Finset.card_erase_of_mem hue, hcard]
    · intro e he f hf hef
      have hue := (Finset.mem_filter.mp he).2
      have huf := (Finset.mem_filter.mp hf).2
      simpa only [Finset.insert_erase hue, Finset.insert_erase huf] using
        congrArg (fun t : Finset (Fin n) => insert u t) hef
    · intro f hf
      obtain ⟨hfS, hcard⟩ := Finset.mem_powersetCard.mp hf
      have huf : u ∉ f := fun h => (Finset.mem_erase.mp (hfS h)).1 rfl
      have hins : insert u f ⊆ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwf
        · exact hu
        · exact (Finset.mem_erase.mp (hfS hwf)).2
      refine ⟨insert u f, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self _ _⟩, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨hins, by simp [huf, hcard]⟩
      · exact Finset.erase_insert huf
  rw [hcount, Finset.card_powersetCard, Finset.card_erase_of_mem hu]

theorem orderedLayer_sub_of_one_change {n d : ℕ} (S : Finset (Fin n))
    (x z : Fin n → ℝ) (u : Fin n) (a : ℝ) (hu : u ∈ S)
    (hx : ∀ w ∈ S, w ≠ u → x w = a) (hz : ∀ w ∈ S, w ≠ u → z w = a) :
    orderedLayer (d + 1) S z - orderedLayer (d + 1) S x =
      (z u - x u) * (Nat.choose (S.card - 1) d : ℝ) * a ^ d := by
  classical
  let E := S.powersetCard (d + 1)
  let c := (z u - x u) * a ^ d
  have hterm (e : Finset (Fin n)) (he : e ∈ E) :
      (∏ w ∈ e, z w) - (∏ w ∈ e, x w) = if u ∈ e then c else 0 := by
    obtain ⟨heS, hcard⟩ := Finset.mem_powersetCard.mp he
    by_cases hue : u ∈ e
    · have herase : (e.erase u).card = d := by
        simp [Finset.card_erase_of_mem hue, hcard]
      have hprod (y : Fin n → ℝ) (hy : ∀ w ∈ S, w ≠ u → y w = a) :
          (∏ w ∈ e, y w) = y u * a ^ d := by
        have hrest : (∏ w ∈ e.erase u, y w) = ∏ _w ∈ e.erase u, a :=
          Finset.prod_congr rfl (fun w hw =>
            hy w (heS (Finset.mem_erase.mp hw).2) (Finset.mem_erase.mp hw).1)
        calc
          (∏ w ∈ e, y w) = y u * ∏ w ∈ e.erase u, y w := (Finset.mul_prod_erase e y hue).symm
          _ = _ := by rw [hrest, Finset.prod_const, herase]
      rw [ite_eq_left hue, hprod z hz, hprod x hx]
      dsimp only [c]
      ring
    · have hprod : (∏ w ∈ e, z w) = ∏ w ∈ e, x w := by
        apply Finset.prod_congr rfl
        intro w hw
        have hwu : w ≠ u := fun h => hue (h ▸ hw)
        exact (hz w (heS hw) hwu).trans (hx w (heS hw) hwu).symm
      rw [ite_eq_right hue, hprod, sub_self]
  calc
    orderedLayer (d + 1) S z - orderedLayer (d + 1) S x =
        ∑ e ∈ E, ((∏ w ∈ e, z w) - (∏ w ∈ e, x w)) :=
      by simp only [Finset.sum_sub_distrib, orderedLayer, E]
    _ = ∑ e ∈ E, if u ∈ e then c else 0 := Finset.sum_congr rfl hterm
    _ = ∑ _e ∈ E.filter (fun e => u ∈ e), c := by rw [Finset.sum_filter]
    _ = ((E.filter (fun e => u ∈ e)).card : ℝ) * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      dsimp only [E, c]
      rw [card_layers_through_vertex S u hu]
      ring

end KColorable
