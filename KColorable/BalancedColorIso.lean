module

public import KColorable.ResidueBalance
public import KColorable.ClassCounting

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem match_equal_fibers {s : ℕ} {γ : Type*} [DecidableEq γ]
    (f g : Fin s → γ)
    (h : ∀ i : γ, Fintype.card {v : Fin s // f v = i} = Fintype.card {v : Fin s // g v = i}) :
    ∃ σ : Equiv.Perm (Fin s), ∀ v, g (σ v) = f v := by
  classical
  let E (c : γ) : {v : Fin s // f v = c} ≃ {v : Fin s // g v = c} := Fintype.equivOfCardEq (h c)
  let σ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨σ, fun v => (E (f v) ⟨v, rfl⟩).property⟩

theorem balanced_classSize_bounds {n k : ℕ} (hk : 0 < k) (color : Fin n → Fin k)
    (hb : BalancedColoring color) (i : Fin k) :
    n / k ≤ classSize color i ∧ classSize color i ≤ n / k + 1 := by
  let q := n / k
  have hfloor : k * q ≤ n := Nat.mul_div_le n k
  have hceil : n < k * (q + 1) := by
    have hd := Nat.mod_add_div n k
    change n % k + k * q = n at hd
    have hs := Nat.mod_lt n hk
    rw [Nat.mul_add, Nat.mul_one]
    omega
  change q ≤ classSize color i ∧ classSize color i ≤ q + 1
  constructor
  · apply le_of_not_gt
    intro hbad
    have hle (j : Fin k) : classSize color j ≤ q :=
      (hb j i).trans (Nat.succ_le_of_lt hbad)
    have hsum : (∑ j : Fin k, classSize color j) < ∑ _j : Fin k, q :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hbad⟩
    have hlt : n < k * q := by
      simpa only [sum_classSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id] using hsum
    exact (not_lt_of_ge hfloor) hlt
  · apply le_of_not_gt
    intro hbad
    have hle (j : Fin k) : q + 1 ≤ classSize color j := by
      have hji := hb i j
      omega
    have hsum : (∑ _j : Fin k, (q + 1)) ≤ ∑ j : Fin k, classSize color j :=
      Finset.sum_le_sum (fun j _ => hle j)
    have hlow : k * (q + 1) ≤ n := by
      simpa only [sum_classSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id] using hsum
    exact (not_lt_of_ge hlow) hceil

private theorem level_count_as_sum {k : ℕ} (f : Fin k → ℕ) (c : ℕ) :
    Fintype.card {i : Fin k // f i = c} = ∑ i : Fin k, if f i = c then 1 else 0 := by
  classical
  rw [Fintype.card_subtype (fun i : Fin k => f i = c)]
  calc
    _ = ∑ _i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => f i = c), (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

private theorem sizes_profile {k q : ℕ} (f : Fin k → ℕ)
    (h : ∀ i, q ≤ f i ∧ f i ≤ q + 1) :
    k * q + Fintype.card {i : Fin k // f i = q + 1} = (∑ i, f i) ∧
      Fintype.card {i : Fin k // f i = q} + Fintype.card {i : Fin k // f i = q + 1} = k := by
  have hsum (a : ℕ) : (∑ _i : Fin k, a) = k * a := by
    simp
  constructor
  · rw [← hsum q, level_count_as_sum f (q + 1), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := h i
    by_cases heq : f i = q + 1
    · rw [ite_eq_left heq, heq]
    · rw [ite_eq_right heq]
      omega
  · rw [level_count_as_sum f q, level_count_as_sum f (q + 1), ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin k, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hl : f i = q
        · have hh : f i ≠ q + 1 := by omega
          rw [ite_eq_left hl, ite_eq_right hh]
        · have hboth := h i
          have hh : f i = q + 1 := by omega
          rw [ite_eq_right hl, ite_eq_left hh]
      _ = k := (hsum 1).trans (Nat.mul_one k)

private theorem balanced_level_counts {n k : ℕ} (hk : 0 < k) (color other : Fin n → Fin k)
    (hcolor : BalancedColoring color) (hother : BalancedColoring other) (d : ℕ) :
    Fintype.card {i : Fin k // classSize color i = d} =
      Fintype.card {i : Fin k // classSize other i = d} := by
  let q := n / k
  have hf (i : Fin k) : q ≤ classSize color i ∧ classSize color i ≤ q + 1 :=
    balanced_classSize_bounds hk color hcolor i
  have hg (i : Fin k) : q ≤ classSize other i ∧ classSize other i ≤ q + 1 :=
    balanced_classSize_bounds hk other hother i
  obtain ⟨hfs, hfc⟩ := sizes_profile (classSize color) hf
  obtain ⟨hgs, hgc⟩ := sizes_profile (classSize other) hg
  rw [sum_classSize] at hfs hgs
  have hplus : Fintype.card {i : Fin k // classSize color i = q + 1} =
      Fintype.card {i : Fin k // classSize other i = q + 1} :=
    Nat.add_left_cancel (hfs.trans hgs.symm)
  by_cases hd : d = q + 1
  · subst d
    exact hplus
  · by_cases hzero : d = q
    · subst d
      rw [hplus] at hfc
      exact Nat.add_right_cancel (hfc.trans hgc.symm)
    · have hempty (f : Fin k → ℕ) (hb : ∀ i, q ≤ f i ∧ f i ≤ q + 1) :
          Fintype.card {i : Fin k // f i = d} = 0 := by
        rw [level_count_as_sum]
        apply Finset.sum_eq_zero
        intro i _
        have hi := hb i
        exact ite_eq_right (show f i ≠ d by omega)
      exact (hempty (classSize color) hf).trans (hempty (classSize other) hg).symm

theorem isomorphic_complete_of_balanced {n k : ℕ} (r : ℕ) (hk : 0 < k)
    (color other : Fin n → Fin k) (hcolor : BalancedColoring color) (hother : BalancedColoring other) :
    Isomorphic (completeColorable r color) (completeColorable r other) := by
  classical
  obtain ⟨τ, hτ⟩ := match_equal_fibers (classSize color) (classSize other)
    (balanced_level_counts hk color other hcolor hother)
  have hvcounts (c : Fin k) :
      Fintype.card {v : Fin n // τ (color v) = c} = Fintype.card {v : Fin n // other v = c} := by
    obtain ⟨j, rfl⟩ := τ.surjective c
    rw [Fintype.card_subtype (fun v : Fin n => τ (color v) = τ j),
      Fintype.card_subtype (fun v : Fin n => other v = τ j)]
    have hs : (Finset.univ : Finset (Fin n)).filter (fun v => τ (color v) = τ j) =
        (Finset.univ : Finset (Fin n)).filter (fun v => color v = j) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun he => τ.injective he, fun he => congrArg τ he⟩
    rw [hs]
    exact (hτ j).symm
  obtain ⟨σ, hσ⟩ := match_equal_fibers (fun v => τ (color v)) other hvcounts
  refine ⟨σ, ?_⟩
  intro e
  have hm : Monochromatic color e ↔ Monochromatic other (e.map σ.toEmbedding) := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨τ c, ?_⟩
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact (hσ w).trans (congrArg τ (hc w hw))
    · rintro ⟨j, hj⟩
      obtain ⟨c, rfl⟩ := τ.surjective j
      refine ⟨c, ?_⟩
      intro w hw
      apply τ.injective
      have hmapped : σ w ∈ e.map σ.toEmbedding := Finset.mem_map.mpr ⟨w, hw, rfl⟩
      exact (hσ w).symm.trans (hj _ hmapped)
  simp only [mem_completeColorable_iff, Finset.card_map, hm]

theorem balanced_isomorphism : BalancedIsomorphismGoal := by
  intro n k r color hk hcolor
  have hbal := residue_color_balanced n k hk
  have hiso := isomorphic_complete_of_balanced r hk color (residueColor n k hk) hcolor hbal
  simpa only [balancedComplete, dite_eq_left hk] using hiso

end KColorable
