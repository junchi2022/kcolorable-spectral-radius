module

public import KColorable.Definitions

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem lpMass_permute {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lpMass p (fun i => x (σ i)) = lpMass p x :=
  Equiv.sum_comp σ (fun i => |x i| ^ p)

theorem polyform_permute {n : ℕ} (r : ℕ) {G H : Hypergraph n} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ e : Finset (Fin n), e ∈ G ↔ e.map σ.toEmbedding ∈ H) (x : Fin n → ℝ) :
    polyform r G (fun i => x (σ i)) = polyform r H x := by
  classical
  have himage : G.map σ.finsetCongr.toEmbedding = H := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      exact (hσ f).mp hf
    · intro he
      let f := σ.finsetCongr.symm e
      have hf : σ.finsetCongr f = e := σ.finsetCongr.apply_symm_apply e
      have hmap : f.map σ.toEmbedding = e := hf
      exact Finset.mem_map.mpr ⟨f, (hσ f).mpr (hmap.symm ▸ he), hf⟩
  unfold polyform
  rw [← himage, Finset.sum_map]
  apply congrArg (fun z : ℝ => (r.factorial : ℝ) * z)
  apply Finset.sum_congr rfl
  intro e _
  change (∏ i ∈ e, x (σ i)) = ∏ i ∈ e.map σ.toEmbedding, x i
  have happ (i : Fin n) : σ.toEmbedding i = σ i := rfl
  simp only [Finset.prod_map, happ]

theorem isomorphic_spectralValues_eq {n : ℕ} (r : ℕ) (p : ℝ) {G H : Hypergraph n}
    (hGH : Isomorphic G H) : spectralValues r p G = spectralValues r p H := by
  obtain ⟨σ, hσ⟩ := hGH
  ext z
  constructor
  · rintro ⟨x, hx, hz⟩
    let y := fun v => x (σ.symm v)
    have hpull : (fun v => y (σ v)) = x :=
      funext (fun v => congrArg x (σ.symm_apply_apply v))
    have hval := polyform_permute r σ hσ y
    rw [hpull] at hval
    exact ⟨y, (lpMass_permute p x σ.symm).trans hx, hz.trans hval⟩
  · rintro ⟨y, hy, hz⟩
    exact ⟨fun v => y (σ v), (lpMass_permute p y σ).trans hy,
      hz.trans (polyform_permute r σ hσ y).symm⟩

theorem isomorphic_spectralRadius_eq {n : ℕ} (r : ℕ) (p : ℝ) {G H : Hypergraph n}
    (hGH : Isomorphic G H) : spectralRadius r p G = spectralRadius r p H :=
  congrArg sSup (isomorphic_spectralValues_eq r p hGH)

end KColorable
