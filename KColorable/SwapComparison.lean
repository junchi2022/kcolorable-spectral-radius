module

public import KColorable.PositiveSupport

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem polyform_as_masked_sum {n : ℕ} (r : ℕ) (G : Hypergraph n) (x : Fin n → ℝ) :
    polyform r G x = (r.factorial : ℝ) *
      ∑ e : Finset (Fin n), if e ∈ G then ∏ i ∈ e, x i else 0 := by
  classical
  unfold polyform
  apply congrArg (fun z : ℝ => (r.factorial : ℝ) * z)
  calc
    (∑ e ∈ G, ∏ i ∈ e, x i) = ∑ e ∈ G, if e ∈ G then ∏ i ∈ e, x i else 0 :=
      Finset.sum_congr rfl (fun _ he => (ite_eq_left he).symm)
    _ = _ := Finset.sum_subset (Finset.subset_univ G) (fun _ _ he => ite_eq_right he)

private theorem polyform_swap_as_masked_sum {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) (u v : Fin n) :
    polyform r G (fun i => x (Equiv.swap u v i)) = (r.factorial : ℝ) *
      ∑ e : Finset (Fin n), if e.map (Equiv.swap u v).toEmbedding ∈ G then ∏ i ∈ e, x i else 0 := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap u v
  let term := fun e : Finset (Fin n) => if e ∈ G then ∏ i ∈ e, x (σ i) else 0
  have hprod (e : Finset (Fin n)) : (∏ i ∈ e.map σ.toEmbedding, x (σ i)) = ∏ i ∈ e, x i := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl (fun i _ => congrArg x (Equiv.swap_apply_self u v i))
  rw [polyform_as_masked_sum]
  apply congrArg (fun z : ℝ => (r.factorial : ℝ) * z)
  calc
    (∑ e, term e) = ∑ e, term (σ.finsetCongr e) := (Equiv.sum_comp σ.finsetCongr term).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      change (if e.map σ.toEmbedding ∈ G then ∏ i ∈ e.map σ.toEmbedding, x (σ i) else 0) =
        (if e.map σ.toEmbedding ∈ G then ∏ i ∈ e, x i else 0)
      rw [hprod e]

private theorem same_color_swap_mem_iff {n k : ℕ} (r : ℕ) (color : Fin n → Fin k)
    {u v : Fin n} (hc : color u = color v) (e : Finset (Fin n)) :
    e.map (Equiv.swap u v).toEmbedding ∈ completeColorable r color ↔ e ∈ completeColorable r color := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap u v
  have hcσ (i : Fin n) : color (σ i) = color i := by
    by_cases hiu : i = u
    · subst i
      simpa only [σ, Equiv.swap_apply_left] using hc.symm
    · by_cases hiv : i = v
      · subst i
        simpa only [σ, Equiv.swap_apply_right] using hc
      · exact congrArg color (Equiv.swap_apply_of_ne_of_ne hiu hiv)
  have hm : Monochromatic color (e.map σ.toEmbedding) ↔ Monochromatic color e := by
    constructor
    · rintro ⟨c, h⟩
      refine ⟨c, ?_⟩
      intro i hi
      have him : σ i ∈ e.map σ.toEmbedding := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      exact (hcσ i).symm.trans (h _ him)
    · rintro ⟨c, h⟩
      refine ⟨c, ?_⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hcσ i).trans (h i hi)
  change e.map σ.toEmbedding ∈ completeColorable r color ↔ e ∈ completeColorable r color
  simp only [mem_completeColorable_iff, Finset.card_map, hm]

theorem complete_polyform_eq_swap_of_color_eq {n k : ℕ} (r : ℕ) (color : Fin n → Fin k)
    (x : Fin n → ℝ) {u v : Fin n} (hc : color u = color v) :
    polyform r (completeColorable r color) x =
      polyform r (completeColorable r color) (fun i => x (Equiv.swap u v i)) := by
  classical
  rw [polyform_swap_as_masked_sum r (completeColorable r color) x u v,
    polyform_as_masked_sum r (completeColorable r color) x]
  apply congrArg (fun z : ℝ => (r.factorial : ℝ) * z)
  apply Finset.sum_congr rfl
  intro e _
  simp only [same_color_swap_mem_iff r color hc e]

theorem complete_polyform_le_swap_of_color_eq {n k : ℕ} (r : ℕ) (color : Fin n → Fin k)
    (x : Fin n → ℝ) {u v : Fin n} (hc : color u = color v) :
    polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (fun i => x (Equiv.swap u v i)) :=
  (complete_polyform_eq_swap_of_color_eq r color x hc).le

private theorem swap_edge_mem_of_avoids_color {n k : ℕ} (r : ℕ) (color : Fin n → Fin k)
    {u v : Fin n} {e : Finset (Fin n)} (he : e ∈ completeColorable r color)
    (havoid : ∀ i ∈ e, color i ≠ color v) :
    e.map (Equiv.swap u v).toEmbedding ∈ completeColorable r color := by
  classical
  obtain ⟨hcard, hnonmono⟩ := (mem_completeColorable_iff color e).mp he
  apply (mem_completeColorable_iff color _).mpr
  refine ⟨by simpa only [Finset.card_map] using hcard, ?_⟩
  rintro ⟨c, hmono⟩
  have hcolor (i : Fin n) (hi : i ∈ e) : color (Equiv.swap u v i) = c :=
    hmono _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  have hiv (i : Fin n) (hi : i ∈ e) : i ≠ v := fun h => havoid i hi (congrArg color h)
  by_cases hu : u ∈ e
  · have hvc : color v = c := by simpa only [Equiv.swap_apply_left] using hcolor u hu
    apply hnonmono
    refine ⟨color u, ?_⟩
    intro i hi
    by_cases hiu : i = u
    · exact congrArg color hiu
    · have hci : color i = c := by
        simpa only [Equiv.swap_apply_of_ne_of_ne hiu (hiv i hi)] using hcolor i hi
      exact (havoid i hi (hci.trans hvc.symm)).elim
  · apply hnonmono
    refine ⟨c, ?_⟩
    intro i hi
    have hiu : i ≠ u := fun h => hu (h ▸ hi)
    simpa only [Equiv.swap_apply_of_ne_of_ne hiu (hiv i hi)] using hcolor i hi

theorem complete_polyform_le_swap_of_zero_class {n k : ℕ} (r : ℕ) (color : Fin n → Fin k)
    (x : Fin n → ℝ) {u v : Fin n} (hx : Nonnegative x)
    (hz : ∀ i, color i = color v → x i = 0) :
    polyform r (completeColorable r color) x ≤
      polyform r (completeColorable r color) (fun i => x (Equiv.swap u v i)) := by
  classical
  let G := completeColorable r color
  change polyform r G x ≤ polyform r G (fun i => x (Equiv.swap u v i))
  rw [polyform_swap_as_masked_sum r G x u v, polyform_as_masked_sum r G x]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ G
  · by_cases hem : e.map (Equiv.swap u v).toEmbedding ∈ G
    · simp only [ite_eq_left he, ite_eq_left hem, le_refl]
    · have hwitness : ∃ i ∈ e, color i = color v := by
        by_contra hn
        apply hem
        exact swap_edge_mem_of_avoids_color r color he (fun i hi hc => hn ⟨i, hi, hc⟩)
      obtain ⟨i, hi, hc⟩ := hwitness
      have hzero : (∏ j ∈ e, x j) = 0 := Finset.prod_eq_zero hi (hz i hc)
      simp only [ite_eq_left he, ite_eq_right hem, hzero, le_refl]
  · by_cases hem : e.map (Equiv.swap u v).toEmbedding ∈ G
    · have hnonneg : 0 ≤ ∏ j ∈ e, x j := Finset.prod_nonneg (fun j _ => hx j)
      simpa only [ite_eq_right he, ite_eq_left hem] using hnonneg
    · simp only [ite_eq_right he, ite_eq_right hem, le_refl]

end KColorable
