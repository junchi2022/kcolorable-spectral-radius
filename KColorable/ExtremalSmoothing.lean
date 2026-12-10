module

public import KColorable.ExtremalSmoothingMove
public import KColorable.GapTwoMassRatio

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

theorem no_extremal_gap_of_layers (hfull : FullLayerGoal) (hone : OneSidedLayerGoal)
    (hpure : PureCrossLayerGoal) {n k r : ℕ} {p : ℝ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : (r - 1) * k < n)
    (color : Fin n → Fin k) (hext : ExtremalColoring r p color)
    (x : Fin n → ℝ) (a : Fin k → ℝ) (hx : Positive x)
    (hmax : IsMaximizer r p (completeColorable r color) x)
    (hval : polyform r (completeColorable r color) x = spectralRadius r p (completeColorable r color))
    (hclass : ∀ v, x v = a (color v)) (i j : Fin k)
    (hbig : ∀ c, classSize color c ≤ classSize color i) (hgap : classSize color j + 2 ≤ classSize color i) :
    False := by
  classical
  let m := classSize color j
  have hmr : r - 1 ≤ m := min_class n k r p hr hk hp hn color hext j
  have hm : 0 < m := by omega
  have hij : i ≠ j := by
    intro h
    subst j
    omega
  obtain ⟨C, hC, hcard, _⟩ := exists_smoothing_block_of_class_gap color i j hgap
  have hcardC : C.card = m + 2 := hcard
  have hcpos : 0 < C.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcpos
  let B := colorFiber color j
  let R := Finset.univ \ (C ∪ B)
  let E := colorFiber color i \ C
  let C' := C.erase u
  let B' := insert u B
  let new := recolorVertex color u j
  obtain ⟨hold, hnew, hd, hd', hcardCp, hcardBp, hrest⟩ :=
    recolor_smoothing_data color i j hij C u hC hu
  have hcardB : B.card = m := rfl
  have hc' : C'.card = m + 1 := calc
    C'.card = C.card - 1 := hcardCp
    _ = m + 1 := by omega
  have hb' : B'.card = m + 1 := hcardBp.trans (congrArg (fun z : ℕ => z + 1) hcardB)
  have hbpos : 0 < B.card := hm
  have hcpos' : 0 < C'.card := (Nat.succ_pos m).trans_eq hc'.symm
  have hbpos' : 0 < B'.card := (Nat.succ_pos m).trans_eq hb'.symm
  let A := ((m : ℝ) + 2) * (a i) ^ p
  let V := (m : ℝ) * (a j) ^ p
  have localHyp : LocalHypothesis m p A V :=
    extremal_local_hypothesis_of_gap hr hk hp hn color hext x a hx hmax hclass i j hbig hgap
  have hA := localHyp.2.2.1.le
  have hV := localHyp.2.2.2.1.le
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hciR : 0 < (C.card : ℝ) := by exact_mod_cast hcpos
  have hbR : 0 < (B.card : ℝ) := by exact_mod_cast hbpos
  have ai (v : Fin n) (hv : v ∈ C) : x v = a i :=
    (hclass v).trans (congrArg a ((mem_colorFiber color i v).mp (hC hv)))
  have aj (v : Fin n) (hv : v ∈ B) : x v = a j :=
    (hclass v).trans (congrArg a ((mem_colorFiber color j v).mp hv))
  have aiPos : 0 < a i := (hx u).trans_eq (ai u hu)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hbpos
  have ajPos : 0 < a j := (hx v).trans_eq (aj v hv)
  have hAeq : A = (C.card : ℝ) * (a i) ^ p := by simp [A, hcardC]
  have hVeq : V = (B.card : ℝ) * (a j) ^ p := rfl
  have hxc (w : Fin n) (hw : w ∈ C) : x w = (A / (C.card : ℝ)) ^ (1 / p) := by
    rw [hAeq, smoothing_root_of_constant_mass hciR aiPos.le hp0]
    exact ai w hw
  have hxb (w : Fin n) (hw : w ∈ B) : x w = (V / (B.card : ℝ)) ^ (1 / p) := by
    rw [hVeq, smoothing_root_of_constant_mass hbR ajPos.le hp0]
    exact aj w hw
  let y (w : Fin n) := if w ∈ C' then (A / (C'.card : ℝ)) ^ (1 / p)
    else if w ∈ B' then (V / (B'.card : ℝ)) ^ (1 / p) else x w
  have hyc (w : Fin n) (hw : w ∈ C') : y w = (A / (C'.card : ℝ)) ^ (1 / p) := ite_eq_left hw
  have hyb (w : Fin n) (hw : w ∈ B') : y w = (V / (B'.card : ℝ)) ^ (1 / p) := by
    have hnc : w ∉ C' := fun h => Finset.disjoint_left.mp hd' h hw
    simp [y, hnc, hw]
  have hout (w : Fin n) (hw : w ∈ R) : y w = x w := by
    have hnC : w ∉ C' := fun h => Finset.disjoint_left.mp hnew.outside_disjoint hw (Finset.mem_union_left _ h)
    have hnB : w ∉ B' := fun h => Finset.disjoint_left.mp hnew.outside_disjoint hw (Finset.mem_union_right _ h)
    simp [y, hnC, hnB]
  have houtLayer (c : Fin k) (hci : c ≠ i) (hcj : c ≠ j) :
      orderedLayer r (colorFiber new c) y = orderedLayer r (colorFiber color c) x := by
    rw [(hrest c hci hcj).1]
    exact orderedLayer_congr_on r _ y x (fun w hw => hout w ((hrest c hci hcj).2 hw))
  have hstrict := smoothing_strict_with_root_weights hr hmr p A V localHyp hfull hone hpure
    color new i j hij R E C B C' B' hold hnew hd hd' hcardC hcardB hc' hb'
    x y (fun w => (hx w).le) hout houtLayer hxc hxb hyc hyb
  have holdMass := lpMass_split_two_roots hold hd hcpos hbpos p A V hp0 hA hV x hxc hxb
  have hnewMass := lpMass_split_two_roots hnew hd' hcpos' hbpos' p A V hp0 hA hV y hyc hyb
  have hOutSum : (∑ w ∈ R, |y w| ^ p) = ∑ w ∈ R, |x w| ^ p :=
    Finset.sum_congr rfl (fun w hw => congrArg (fun z : ℝ => |z| ^ p) (hout w hw))
  have hyfeas : Feasible p y := by
    change lpMass p y = 1
    calc
      lpMass p y = (∑ w ∈ R, |y w| ^ p) + (A + V) := hnewMass
      _ = (∑ w ∈ R, |x w| ^ p) + (A + V) := congrArg (fun z : ℝ => z + (A + V)) hOutSum
      _ = lpMass p x := holdMass.symm
      _ = 1 := hmax.1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  obtain ⟨_, _, _, _, hupper⟩ := variational_specification n r p hn0 hp
    (completeColorable r new) (completeColorable_uniform new)
  exact (not_lt_of_ge (((hupper y hyfeas).trans (hext new)).trans_eq hval.symm)) hstrict

theorem extremal_balanced_of_layer_goals (hfull : FullLayerGoal) (hone : OneSidedLayerGoal)
    (hpure : PureCrossLayerGoal) : ExtremalBalancedGoal := by
  classical
  intro n k r p hr hk hp hn color hext i j
  by_contra hbad
  obtain ⟨big, _, hbig⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) (classSize color)
    ⟨i, Finset.mem_univ i⟩
  have hmaxSize (c : Fin k) : classSize color c ≤ classSize color big := hbig c (Finset.mem_univ c)
  have hgap : classSize color j + 2 ≤ classSize color big := by
    have hi := hmaxSize i
    omega
  have hd : big ≠ j := by
    intro heq
    subst big
    omega
  have vertex (c : Fin k) : ∃ w : Fin n, color w = c := by
    have hmin := min_class n k r p hr hk hp hn color hext c
    have hcard : 0 < classSize color c := by omega
    change 0 < (colorFiber color c).card at hcard
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    exact ⟨w, (mem_colorFiber color c w).mp hw⟩
  let rep : Fin k → Fin n := fun c => Classical.choose (vertex c)
  have hrep (c : Fin k) : color (rep c) = c := Classical.choose_spec (vertex c)
  have hprod : r - 1 ≤ (r - 1) * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r - 1) (show 1 ≤ k by omega)
  have hcd : color (rep big) ≠ color (rep j) := fun h => hd ((hrep big).symm.trans (h.trans (hrep j)))
  have hne := completeColorable_nonempty_of_two_colors (r := r) color (by omega) (by omega) (rep big) (rep j) hcd
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  obtain ⟨x, hx, hf, hval, hub⟩ := variational_specification n r p hn0 hp
    (completeColorable r color) (completeColorable_uniform color)
  have hmax : IsMaximizer r p (completeColorable r color) x := ⟨hf, fun y hy => (hub y hy).trans_eq hval.symm⟩
  obtain ⟨hpos, hconstant⟩ := complete_positivity n k r p hr hk hp color hne x hx hmax
  let a : Fin k → ℝ := fun c => x (rep c)
  have hclass (v : Fin n) : x v = a (color v) := hconstant _ _ (hrep (color v)).symm
  exact no_extremal_gap_of_layers hfull hone hpure hr hk hp hn color hext x a hpos hmax hval
    hclass big j hmaxSize hgap

end KColorable
