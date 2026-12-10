module

public import KColorable.ExtremalSmoothingRoots
public import KColorable.RecolorEdges

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem lpMass_local_root_sum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (p A : ℝ) (hp : p ≠ 0) (hS : 0 < S.card) (hA : 0 ≤ A)
    (h : ∀ v ∈ S, x v = (A / (S.card : ℝ)) ^ (1 / p)) :
    (∑ v ∈ S, |x v| ^ p) = A := by
  have hR : 0 < (S.card : ℝ) := by exact_mod_cast hS
  have hroot : 0 ≤ (A / (S.card : ℝ)) ^ (1 / p) := Real.rpow_nonneg (div_nonneg hA hR.le) _
  calc
    _ = ∑ _v ∈ S, ((A / (S.card : ℝ)) ^ (1 / p)) ^ p := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [h v hv, abs_of_nonneg hroot]
    _ = (S.card : ℝ) * ((A / (S.card : ℝ)) ^ (1 / p)) ^ p := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = A := block_root_mass hR hA hp

theorem lpMass_split_two_roots {n k : ℕ} {color : Fin n → Fin k} {i j : Fin k}
    {R E C B : Finset (Fin n)} (h : SmoothingPartition color i j R E C B) (hd : Disjoint C B)
    (hc : 0 < C.card) (hb : 0 < B.card) (p A V : ℝ) (hp : p ≠ 0) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (x : Fin n → ℝ) (hxc : ∀ v ∈ C, x v = (A / (C.card : ℝ)) ^ (1 / p))
    (hxb : ∀ v ∈ B, x v = (V / (B.card : ℝ)) ^ (1 / p)) :
    lpMass p x = (∑ v ∈ R, |x v| ^ p) + (A + V) := by
  unfold lpMass
  rw [← h.cover, Finset.sum_union h.outside_disjoint, Finset.sum_union hd,
    lpMass_local_root_sum C x p A hp hc hA hxc, lpMass_local_root_sum B x p V hp hb hV hxb]

theorem smoothing_root_of_constant_mass {D a p : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hp : p ≠ 0) :
    ((D * a ^ p) / D) ^ (1 / p) = a := by
  have hid : D * a ^ p / D = a ^ p := (div_eq_iff hD.ne').mpr (mul_comm _ _)
  have he : p * (1 / p) = 1 := by field_simp [hp]
  rw [hid, ← Real.rpow_mul ha, he, Real.rpow_one]

theorem recolor_smoothing_data {n k : ℕ} (color : Fin n → Fin k) (i j : Fin k) (hij : i ≠ j)
    (C : Finset (Fin n)) (u : Fin n) (hC : C ⊆ colorFiber color i) (hu : u ∈ C) :
    let B := colorFiber color j
    let E := colorFiber color i \ C
    let R := Finset.univ \ (C ∪ B)
    let C' := C.erase u
    let B' := insert u B
    SmoothingPartition color i j R E C B ∧
    SmoothingPartition (recolorVertex color u j) i j R E C' B' ∧
    Disjoint C B ∧ Disjoint C' B' ∧ C'.card = C.card - 1 ∧ B'.card = B.card + 1 ∧
    ∀ c : Fin k, c ≠ i → c ≠ j → colorFiber (recolorVertex color u j) c = colorFiber color c ∧
      colorFiber color c ⊆ R := by
  classical
  let B := colorFiber color j
  let E := colorFiber color i \ C
  let R := Finset.univ \ (C ∪ B)
  let C' := C.erase u
  let B' := insert u B
  let new := recolorVertex color u j
  have hcol : color u = i := (mem_colorFiber color i u).mp (hC hu)
  have hd0 (v : Fin n) (hv : v ∈ colorFiber color i) (hv' : v ∈ B) : False :=
    hij (((mem_colorFiber color i v).mp hv).symm.trans ((mem_colorFiber color j v).mp hv'))
  have huB : u ∉ B := hd0 u (hC hu)
  have hCB : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hd0 v (hC hv) hv'
  have hCB' : Disjoint C' B' := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
    rcases Finset.mem_insert.mp hv' with heq | hB
    · exact hne heq
    · exact Finset.disjoint_left.mp hCB hmem hB
  have hun : C' ∪ B' = C ∪ B := by
    ext v
    by_cases h : v = u
    · subst v
      simp [C', B', hu]
    · simp [C', B', h]
  have hcover : R ∪ (C ∪ B) = Finset.univ := by
    ext v
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      by_cases hv : v ∈ C ∪ B
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
  have hdis : Disjoint R (C ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    exact (Finset.mem_sdiff.mp hv).2 h
  have hE : E ⊆ R := by
    intro v hv
    obtain ⟨hi, hnC⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_union.mp h).elim hnC (hd0 v hi)⟩
  have hEC : colorFiber color i = E ∪ C := by
    ext v
    by_cases h : v ∈ C
    · simp [h, hC h]
    · simp [E, h]
  have hED : Disjoint E C := by
    apply Finset.disjoint_left.mpr
    intro v he hc
    exact (Finset.mem_sdiff.mp he).2 hc
  have hI : colorFiber new i = E ∪ C' := by
    ext v
    by_cases hv : v = u
    · subst v
      simp [new, recolorVertex, mem_colorFiber, E, C', hu, Ne.symm hij]
    · have hvc : v ∈ colorFiber color i ↔ v ∈ E ∪ C := by rw [hEC]
      simpa [mem_colorFiber, new, recolorVertex, C', hv] using hvc
  have hJ : colorFiber new j = B' := by
    ext v
    by_cases hv : v = u
    · subst v
      simp [new, recolorVertex, mem_colorFiber, B']
    · simp [new, recolorVertex, mem_colorFiber, B', B, hv]
  have hBc : B'.card = B.card + 1 := by simp [B', huB]
  refine ⟨⟨hcover, hdis, hEC, hED, rfl, hE⟩, ⟨?_, ?_, hI, ?_, hJ, hE⟩,
    hCB, hCB', Finset.card_erase_of_mem hu, hBc, ?_⟩
  · rw [hun]
    exact hcover
  · rw [hun]
    exact hdis
  · apply Finset.disjoint_left.mpr
    intro v he hc
    exact Finset.disjoint_left.mp hED he (Finset.mem_erase.mp hc).2
  · intro c hci hcj
    constructor
    · ext v
      by_cases hv : v = u
      · subst v
        simp [recolorVertex, mem_colorFiber, hcol, Ne.symm hci, Ne.symm hcj]
      · simp [recolorVertex, mem_colorFiber, hv]
    · intro v hv
      have hvc := (mem_colorFiber color c v).mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hCv | hBv
      · exact hci (hvc.symm.trans ((mem_colorFiber color i v).mp (hC hCv)))
      · exact hcj (hvc.symm.trans ((mem_colorFiber color j v).mp hBv))

end KColorable
