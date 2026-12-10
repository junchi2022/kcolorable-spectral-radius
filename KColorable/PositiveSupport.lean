module

public import KColorable.SpectralComparison

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem spectralRadius_pos_of_nonempty {n r : ℕ} {p : ℝ} {G : Hypergraph n}
    (hn : 0 < n) (hp : 1 ≤ p) (hG : IsUniform r G) (hne : G.Nonempty) :
    0 < spectralRadius r p G := by
  let ones : Fin n → ℝ := fun _ => 1
  have hone : 0 < polyform r G ones := by
    unfold polyform
    have hfac : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    apply mul_pos hfac
    have hedge (e : Finset (Fin n)) : 0 < ∏ i ∈ e, ones i :=
      Finset.prod_pos (fun i _ => (show 0 < ones i from zero_lt_one))
    exact Finset.sum_pos (fun e _ => hedge e) hne
  have hm : 0 ≤ lpMass p ones :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (ones i)) p)
  have hbound := polyform_le_spectralRadius_mul_norm_pow hn hp G hG ones
  apply lt_of_not_ge
  intro hnonpos
  exact (not_lt_of_ge (hbound.trans (mul_nonpos_of_nonpos_of_nonneg hnonpos
    (pow_nonneg (Real.rpow_nonneg hm (1 / p)) r)))) hone

theorem exists_positive_edge_of_maximizer {n r : ℕ} {p : ℝ} {G : Hypergraph n}
    (hn : 0 < n) (hp : 1 ≤ p) (hG : IsUniform r G) (hne : G.Nonempty)
    (x : Fin n → ℝ) (hx : Nonnegative x) (hmax : IsMaximizer r p G x) :
    ∃ e ∈ G, ∀ i ∈ e, 0 < x i := by
  classical
  have hpos : 0 < polyform r G x := by
    obtain ⟨y, _, hy, hval, _⟩ := variational_specification n r p hn hp G hG
    calc
      0 < spectralRadius r p G := spectralRadius_pos_of_nonempty hn hp hG hne
      _ = polyform r G y := hval.symm
      _ ≤ polyform r G x := hmax.2 y hy
  by_contra h
  push Not at h
  have hz : ∀ e ∈ G, (∏ i ∈ e, x i) = 0 := by
    intro e he
    obtain ⟨i, hi, hle⟩ := h e he
    exact Finset.prod_eq_zero hi (le_antisymm hle (hx i))
  have hzero : polyform r G x = 0 := by
    unfold polyform
    rw [Finset.sum_eq_zero hz, mul_zero]
  exact (ne_of_gt hpos) hzero

theorem complete_edge_through_pair_of_positive_edge {n k r : ℕ}
    (hr : 3 ≤ r) (color : Fin n → Fin k) (x : Fin n → ℝ)
    {e : Finset (Fin n)} (he : e ∈ completeColorable r color)
    (hpos : ∀ i ∈ e, 0 < x i) (u v : Fin n) :
    ∃ f ∈ completeColorable r color, u ∈ f ∧ v ∈ f ∧
      ∀ i ∈ f, i ≠ u → i ≠ v → 0 < x i := by
  classical
  obtain ⟨hcard, hnonmono⟩ := (mem_completeColorable_iff color e).mp he
  have hout : ∃ w ∈ e, color w ≠ color u := by
    by_contra h
    push Not at h
    exact hnonmono ⟨color u, h⟩
  obtain ⟨w, hw, hwu⟩ := hout
  let small : Finset (Fin n) := insert u (insert v {w})
  let large : Finset (Fin n) := insert u (insert v e)
  have hsub : small ⊆ large := by
    intro i hi
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [large]
    · simp [large]
    · simp [large, hw]
  have hsmall : small.card ≤ r := by
    have h1 := Finset.card_insert_le u (insert v ({w} : Finset (Fin n)))
    have h2 := Finset.card_insert_le v ({w} : Finset (Fin n))
    have h3 : ({w} : Finset (Fin n)).card = 1 := Finset.card_singleton w
    change (insert u (insert v ({w} : Finset (Fin n)))).card ≤ r
    omega
  have hlarge : r ≤ large.card := by
    rw [← hcard]
    apply Finset.card_le_card
    intro i hi
    simp [large, hi]
  obtain ⟨f, hsf, hfl, hfc⟩ := Finset.exists_subsuperset_card_eq hsub hsmall hlarge
  have hu : u ∈ f := hsf (by simp [small])
  have hv : v ∈ f := hsf (by simp [small])
  have hwf : w ∈ f := hsf (by simp [small])
  have hedge : f ∈ completeColorable r color := by
    apply (mem_completeColorable_iff color f).mpr
    refine ⟨hfc, ?_⟩
    rintro ⟨j, hj⟩
    exact hwu ((hj w hwf).trans (hj u hu).symm)
  refine ⟨f, hedge, hu, hv, ?_⟩
  intro i hi hiu hiv
  apply hpos i
  simpa only [large, Finset.mem_insert, hiu, hiv, false_or] using hfl hi

def pairCoefficient {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) (u v : Fin n) : ℝ :=
  (r.factorial : ℝ) * ∑ e ∈ G.filter (fun e => u ∈ e ∧ v ∈ e),
    ∏ i ∈ (e.erase u).erase v, x i

theorem pair_edge_contribution {n : ℕ} (r : ℕ) (G : Hypergraph n)
    (x : Fin n → ℝ) {u v : Fin n} (huv : u ≠ v) :
    (r.factorial : ℝ) * (∑ e ∈ G.filter (fun e => u ∈ e ∧ v ∈ e), ∏ i ∈ e, x i) =
      (x u * x v) * pairCoefficient r G x u v := by
  classical
  let edges := G.filter (fun e => u ∈ e ∧ v ∈ e)
  let rest := fun e : Finset (Fin n) => ∏ i ∈ (e.erase u).erase v, x i
  have hsum : (∑ e ∈ edges, ∏ i ∈ e, x i) = ∑ e ∈ edges, (x u * x v) * rest e := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨_, hu, hv⟩ := Finset.mem_filter.mp he
    have hv' : v ∈ e.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
    calc
      (∏ i ∈ e, x i) = x u * ∏ i ∈ e.erase u, x i := (Finset.mul_prod_erase e x hu).symm
      _ = x u * (x v * rest e) :=
        congrArg (fun t : ℝ => x u * t) (Finset.mul_prod_erase (e.erase u) x hv').symm
      _ = (x u * x v) * rest e := (mul_assoc _ _ _).symm
  change (r.factorial : ℝ) * (∑ e ∈ edges, ∏ i ∈ e, x i) =
    (x u * x v) * ((r.factorial : ℝ) * ∑ e ∈ edges, rest e)
  rw [hsum, ← Finset.mul_sum]
  ring

theorem complete_pairCoefficient_pos {n k r : ℕ} {p : ℝ} (hr : 3 ≤ r) (hp : 1 ≤ p)
    (color : Fin n → Fin k) (hne : (completeColorable r color).Nonempty)
    (x : Fin n → ℝ) (hx : Nonnegative x) (hmax : IsMaximizer r p (completeColorable r color) x)
    (u v : Fin n) : 0 < pairCoefficient r (completeColorable r color) x u v := by
  classical
  have hG : IsUniform r (completeColorable r color) := completeColorable_uniform color
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  obtain ⟨e, he, hpos⟩ := exists_positive_edge_of_maximizer hn hp hG hne x hx hmax
  obtain ⟨f, hf, hu, hv, hrest⟩ :=
    complete_edge_through_pair_of_positive_edge hr color x he hpos u v
  let edges := (completeColorable r color).filter (fun s => u ∈ s ∧ v ∈ s)
  let weight := fun s : Finset (Fin n) => ∏ i ∈ (s.erase u).erase v, x i
  have hmem : f ∈ edges := Finset.mem_filter.mpr ⟨hf, hu, hv⟩
  have hweight : 0 < weight f := by
    apply Finset.prod_pos
    intro i hi
    obtain ⟨hiv, hi'⟩ := Finset.mem_erase.mp hi
    obtain ⟨hiu, hif⟩ := Finset.mem_erase.mp hi'
    exact hrest i hif hiu hiv
  have hnonneg (s : Finset (Fin n)) : 0 ≤ weight s :=
    Finset.prod_nonneg (fun i _ => hx i)
  have hle : weight f ≤ ∑ s ∈ edges, weight s :=
    Finset.single_le_sum (fun s _ => hnonneg s) hmem
  have hfac : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  exact mul_pos hfac (hweight.trans_le hle)

end KColorable
