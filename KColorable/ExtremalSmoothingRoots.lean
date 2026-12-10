module

public import KColorable.ExtremalSmoothingDecomposition
public import KColorable.LocalDefinitions
public import KColorable.RealPowers
public import KColorable.PureCrossDecomposition

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

private theorem root_nat_power {t : ℝ} (ht : 0 ≤ t) (p : ℝ) (s : ℕ) :
    (t ^ (1 / p)) ^ s = t ^ ((s : ℝ) / p) := calc
  (t ^ (1 / p)) ^ s = (t ^ (1 / p)) ^ ((s : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  _ = t ^ ((1 / p) * (s : ℝ)) := (Real.rpow_mul ht _ _).symm
  _ = t ^ ((s : ℝ) / p) := congrArg (fun z : ℝ => t ^ z) (by ring)

theorem orderedLayer_mass_root {n : ℕ} (s : ℕ) (S : Finset (Fin n)) (p A : ℝ)
    (hA : 0 ≤ A) (x : Fin n → ℝ) (h : ∀ v ∈ S, x v = (A / (S.card : ℝ)) ^ (1 / p)) :
    orderedLayer s S x = monoLayer S.card s p A := by
  calc
    _ = (S.card.choose s : ℝ) * ((A / (S.card : ℝ)) ^ (1 / p)) ^ s :=
      orderedLayer_of_constant s S x _ h
    _ = _ := congrArg (fun z : ℝ => (S.card.choose s : ℝ) * z)
      (root_nat_power (div_nonneg hA (Nat.cast_nonneg S.card)) p s)

theorem orderedLayer_two_mass_roots {n : ℕ} (s : ℕ) (C B : Finset (Fin n)) (hd : Disjoint C B)
    (p A V : ℝ) (hA : 0 ≤ A) (hV : 0 ≤ V) (x : Fin n → ℝ)
    (hxC : ∀ v ∈ C, x v = (A / (C.card : ℝ)) ^ (1 / p))
    (hxB : ∀ v ∈ B, x v = (V / (B.card : ℝ)) ^ (1 / p)) :
    orderedLayer s (C ∪ B) x = fullLayer C.card B.card s p A V := by
  rw [orderedLayer_union s C B x hd]
  unfold fullLayer
  apply Finset.sum_congr rfl
  intro j _
  rw [orderedLayer_mass_root j C p A hA x hxC, orderedLayer_mass_root (s - j) B p V hV x hxB]
  unfold monoLayer
  ring

theorem smoothing_strict_with_root_weights {n k r m : ℕ} (hr : 3 ≤ r) (hmr : r - 1 ≤ m)
    (p A V : ℝ) (hlocal : LocalHypothesis m p A V)
    (hfull : FullLayerGoal) (hone : OneSidedLayerGoal) (hpure : PureCrossLayerGoal)
    (old new : Fin n → Fin k) (i j : Fin k) (hij : i ≠ j)
    (R E C B C' B' : Finset (Fin n))
    (hold : SmoothingPartition old i j R E C B) (hnew : SmoothingPartition new i j R E C' B')
    (hdis : Disjoint C B) (hdis' : Disjoint C' B')
    (hc : C.card = m + 2) (hb : B.card = m) (hc' : C'.card = m + 1) (hb' : B'.card = m + 1)
    (x y : Fin n → ℝ) (hx : Nonnegative x) (hout : ∀ v ∈ R, y v = x v)
    (hrest : ∀ c, c ≠ i → c ≠ j → orderedLayer r (colorFiber new c) y = orderedLayer r (colorFiber old c) x)
    (hxc : ∀ v ∈ C, x v = (A / (C.card : ℝ)) ^ (1 / p))
    (hxb : ∀ v ∈ B, x v = (V / (B.card : ℝ)) ^ (1 / p))
    (hyc : ∀ v ∈ C', y v = (A / (C'.card : ℝ)) ^ (1 / p))
    (hyb : ∀ v ∈ B', y v = (V / (B'.card : ℝ)) ^ (1 / p)) :
    polyform r (completeColorable r old) x < polyform r (completeColorable r new) y := by
  have hA := hlocal.2.2.1.le
  have hV := hlocal.2.2.2.1.le
  have ho (s : ℕ) := orderedLayer_two_mass_roots s C B hdis p A V hA hV x hxc hxb
  have hn (s : ℕ) := orderedLayer_two_mass_roots s C' B' hdis' p A V hA hV y hyc hyb
  have hco (s : ℕ) := orderedLayer_mass_root s C p A hA x hxc
  have hcn (s : ℕ) := orderedLayer_mass_root s C' p A hA y hyc
  have hbo (s : ℕ) := orderedLayer_mass_root s B p V hV x hxb
  have hbn (s : ℕ) := orderedLayer_mass_root s B' p V hV y hyb
  apply smoothing_polyform_strict_of_layers (r := r) (by omega) old new i j hij R E C B C' B'
    hold hnew x y hx hout hrest
  · intro s _
    rw [ho s, hn s, hc, hb, hc', hb']
    exact hfull m s p A V hlocal
  · intro s _
    rw [ho s, hn s, hco s, hcn s, hc, hb, hc', hb']
    exact hone m s p A V hlocal
  · rw [ho r, hn r, hco r, hcn r, hbo r, hbn r, hc, hb, hc', hb']
    have hg := (hpure m r p A V (by omega) hlocal).2 hmr (by rintro ⟨h, _⟩; omega)
    have ho' := fullLayer_eq_pureCross_add_mono (s := r) (by omega) (m + 2) m p A V
    have hn' := fullLayer_eq_pureCross_add_mono (s := r) (by omega) (m + 1) (m + 1) p A V
    linarith only [hg, ho', hn']

end KColorable
