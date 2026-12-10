module

public import KColorable.Variational

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem lpMass_scale_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lpMass p (fun i => t * x i) = t ^ p * lpMass p x := by
  unfold lpMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg (x i))]

theorem polyform_scale {n : ℕ} (r : ℕ) (G : Hypergraph n) (hG : IsUniform r G)
    (t : ℝ) (x : Fin n → ℝ) :
    polyform r G (fun i => t * x i) = t ^ r * polyform r G x := by
  unfold polyform
  have hsum : (∑ e ∈ G, ∏ i ∈ e, t * x i) = ∑ e ∈ G, t ^ r * ∏ i ∈ e, x i := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.prod_mul_distrib, Finset.prod_const, hG e he]
  rw [hsum, ← Finset.mul_sum]
  ring

theorem polyform_le_spectralRadius_mul_norm_pow {n r : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : 1 ≤ p) (G : Hypergraph n) (hG : IsUniform r G)
    (x : Fin n → ℝ) :
    polyform r G x ≤ spectralRadius r p G * ((lpMass p x) ^ (1 / p)) ^ r := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let m := lpMass p x
  let t := m ^ (1 / p)
  have hm : 0 ≤ m := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) p)
  have ht : 0 ≤ t := Real.rpow_nonneg hm _
  have htp : t ^ p = m := by
    change (m ^ (1 / p)) ^ p = m
    have hcancel : (1 / p) * p = 1 := by field_simp [hp0.ne']
    rw [← Real.rpow_mul hm, hcancel, Real.rpow_one]
  have hsplit : ∃ y : Fin n → ℝ, Feasible p y ∧ x = fun i => t * y i := by
    by_cases hm0 : m = 0
    · have hzero (i : Fin n) : x i = 0 := by
        by_contra hi
        have hterm : |x i| ^ p ≤ m :=
          Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) p)
            (Finset.mem_univ i)
        exact (not_lt_of_ge (hterm.trans_eq hm0)) (Real.rpow_pos_of_pos (abs_pos.mpr hi) p)
      have ht0 : t = 0 := by
        change m ^ (1 / p) = 0
        rw [hm0, Real.zero_rpow (one_div_pos.mpr hp0).ne']
      obtain ⟨y, hy⟩ := feasible_set_nonempty hn hp0
      exact ⟨y, hy, funext (fun i => by simp [hzero i, ht0])⟩
    · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have htpos : 0 < t := Real.rpow_pos_of_pos hmpos _
      let y : Fin n → ℝ := fun i => x i / t
      have hrep : x = fun i => t * y i :=
        funext (fun i => (mul_div_cancel₀ (x i) htpos.ne').symm)
      refine ⟨y, ?_, hrep⟩
      have heq : m * lpMass p y = m := calc
        m * lpMass p y = t ^ p * lpMass p y := by rw [htp]
        _ = lpMass p (fun i => t * y i) := (lpMass_scale_nonneg p y ht).symm
        _ = m := congrArg (lpMass p) hrep.symm
      change lpMass p y = 1
      apply mul_left_cancel₀ hm0
      simpa only [mul_one] using heq
  obtain ⟨y, hy, hrep⟩ := hsplit
  obtain ⟨_, _, _, _, hupper⟩ := variational_specification n r p hn hp G hG
  calc
    polyform r G x = polyform r G (fun i => t * y i) := congrArg (polyform r G) hrep
    _ = t ^ r * polyform r G y := polyform_scale r G hG t y
    _ ≤ t ^ r * spectralRadius r p G := mul_le_mul_of_nonneg_left (hupper y hy) (pow_nonneg ht r)
    _ = spectralRadius r p G * t ^ r := mul_comm _ _

theorem spectralRadius_mono_of_subset {n r : ℕ} {p : ℝ} {H G : Hypergraph n}
    (hn : 0 < n) (hp : 1 ≤ p) (hG : IsUniform r G) (hHG : H ⊆ G) :
    spectralRadius r p H ≤ spectralRadius r p G := by
  have hH : IsUniform r H := fun e he => hG e (hHG he)
  obtain ⟨x, hx, hfeas, hvalue, _⟩ := variational_specification n r p hn hp H hH
  obtain ⟨_, _, _, _, hupper⟩ := variational_specification n r p hn hp G hG
  calc
    spectralRadius r p H = polyform r H x := hvalue.symm
    _ ≤ polyform r G x := polyform_mono_on_nonnegative r hHG x hx
    _ ≤ spectralRadius r p G := hupper x hfeas

theorem spectralRadius_le_completeColorable {n k r : ℕ} {p : ℝ} {G : Hypergraph n}
    (hn : 0 < n) (hp : 1 ≤ p) (color : Fin n → Fin k)
    (hG : IsUniform r G) (hc : ProperColoring G color) :
    spectralRadius r p G ≤ spectralRadius r p (completeColorable r color) :=
  spectralRadius_mono_of_subset hn hp (completeColorable_uniform color)
    (subgraph_of_coloring color hG hc)

theorem polyform_lt_of_ssubset_on_positive {n : ℕ} (r : ℕ) {H G : Hypergraph n}
    (hHG : H ⊂ G) (x : Fin n → ℝ) (hx : Positive x) :
    polyform r H x < polyform r G x := by
  classical
  obtain ⟨e, heG, heH⟩ := Finset.exists_of_ssubset hHG
  have hepos : 0 < ∏ v ∈ e, x v := Finset.prod_pos (fun v _ => hx v)
  have hsub : insert e H ⊆ G := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfH
    · exact heG
    · exact hHG.1 hfH
  have hfactor : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc
    polyform r H x < polyform r (insert e H) x := by
      unfold polyform
      rw [Finset.sum_insert heH]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hepos) hfactor
    _ ≤ polyform r G x :=
      polyform_mono_on_nonnegative r hsub x (fun v => (hx v).le)

theorem spectralRadius_lt_of_positive_maximizers {n r : ℕ} {p : ℝ} {H G : Hypergraph n}
    (hn : 0 < n) (hp : 1 ≤ p) (hG : IsUniform r G) (hHG : H ⊂ G)
    (hpos : ∀ x : Fin n → ℝ, Nonnegative x → IsMaximizer r p G x → Positive x) :
    spectralRadius r p H < spectralRadius r p G := by
  have hH : IsUniform r H := fun e he => hG e (hHG.1 he)
  obtain ⟨x, hx, hfeas, hvalue, _⟩ := variational_specification n r p hn hp H hH
  obtain ⟨_, _, _, _, hupper⟩ := variational_specification n r p hn hp G hG
  apply lt_of_not_ge
  intro hrev
  have hcap : spectralRadius r p G ≤ polyform r H x := hrev.trans_eq hvalue.symm
  have hmono := polyform_mono_on_nonnegative r hHG.1 x hx
  have hmax : IsMaximizer r p G x :=
    ⟨hfeas, fun y hy => (hupper y hy).trans (hcap.trans hmono)⟩
  have hstrict := polyform_lt_of_ssubset_on_positive r hHG x (hpos x hx hmax)
  exact (not_lt_of_ge ((hupper x hfeas).trans hcap)) hstrict

theorem strict_subgraph_of_complete_positivity
    (hpos : CompletePositivityGoal) : StrictSubgraphGoal := by
  intro n k r p hr hk hp color hnonempty H hHG
  have hG : IsUniform r (completeColorable r color) := completeColorable_uniform color
  have hn : 0 < n := by
    obtain ⟨e, he⟩ := hnonempty
    have hcard : e.card = r := hG e he
    have hepos : 0 < e.card := by omega
    obtain ⟨v, _⟩ := Finset.card_pos.mp hepos
    exact lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  apply spectralRadius_lt_of_positive_maximizers hn hp hG hHG
  intro x hx hmax
  exact (hpos n k r p hr hk hp color hnonempty x hx hmax).1

end KColorable
