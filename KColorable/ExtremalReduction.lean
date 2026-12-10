module

public import KColorable.CompletePositivity
public import KColorable.MainStatement
public import KColorable.SpectralIsomorphism

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

theorem exists_extremalColoring {n k : ℕ} (r : ℕ) (p : ℝ) (hk : 0 < k) :
    ∃ color : Fin n → Fin k, ExtremalColoring r p color := by
  classical
  let colors : Finset (Fin n → Fin k) := Finset.univ
  have hcolors : colors.Nonempty := ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨best, _, hbest⟩ := Finset.exists_max_image colors
    (fun c => spectralRadius r p (completeColorable r c)) hcolors
  exact ⟨best, fun c => hbest c (Finset.mem_univ c)⟩

theorem spectral_bound_and_equality_of_balance {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hsize : (r - 1) * k < n)
    (hbalance : ∀ c : Fin n → Fin k, ExtremalColoring r p c → BalancedColoring c)
    (hiso : BalancedIsomorphismGoal) (G : Hypergraph n) (hG : IsUniform r G)
    (hchrom : Colorable k G) :
    spectralRadius r p G ≤ spectralRadius r p (balancedComplete n k r) ∧
      (spectralRadius r p G = spectralRadius r p (balancedComplete n k r) ↔
        Isomorphic G (balancedComplete n k r)) := by
  classical
  have hkpos : 0 < k := by omega
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hsize
  obtain ⟨best, hbest⟩ := exists_extremalColoring (n := n) (k := k) r p hkpos
  have iso_of_best (c : Fin n → Fin k) (hc : ExtremalColoring r p c) :
      Isomorphic (completeColorable r c) (balancedComplete n k r) :=
    hiso n k r c hkpos (hbalance c hc)
  have hbest_eq := isomorphic_spectralRadius_eq r p (iso_of_best best hbest)
  obtain ⟨c, hc⟩ := hchrom
  have hGC := spectralRadius_le_completeColorable hnpos hp c hG hc
  have hCB := (hbest c).trans_eq hbest_eq
  refine ⟨hGC.trans hCB, ?_, fun h => isomorphic_spectralRadius_eq r p h⟩
  intro hEq
  have hCG := hCB.trans_eq hEq.symm
  have hext : ExtremalColoring r p c := by
    intro other
    calc
      spectralRadius r p (completeColorable r other) ≤
          spectralRadius r p (completeColorable r best) := hbest other
      _ = spectralRadius r p (balancedComplete n k r) := hbest_eq
      _ = spectralRadius r p G := hEq.symm
      _ ≤ spectralRadius r p (completeColorable r c) := hGC
  have heq_graph : G = completeColorable r c := by
    by_contra hne
    have hsub := subgraph_of_coloring c hG hc
    have hstrict : G ⊂ completeColorable r c :=
      ⟨hsub, fun hback => hne (le_antisymm hsub hback)⟩
    obtain ⟨e, he, _⟩ := Finset.exists_of_ssubset hstrict
    exact (not_lt_of_ge hCG) (strict_subgraph n k r p hr hk hp c ⟨e, he⟩ G hstrict)
  rw [heq_graph]
  exact iso_of_best c hext

theorem main_of_extremal_balanced (hbalance : ExtremalBalancedGoal)
    (hiso : BalancedIsomorphismGoal) : MainStatement := by
  intro n k r p hr hk hp hn
  exact spectral_bound_and_equality_of_balance hr hk hp hn
    (hbalance n k r p hr hk hp hn) hiso

end KColorable
