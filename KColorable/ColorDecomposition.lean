module

public import KColorable.Basic

@[expose] public section


set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace KColorable

def colorFiber {n k : ℕ} (color : Fin n → Fin k) (c : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => color v = c)

def orderedLayer {n : ℕ} (r : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ e ∈ S.powersetCard r, ∏ v ∈ e, x v

theorem mem_colorFiber {n k : ℕ} (color : Fin n → Fin k) (c : Fin k) (v : Fin n) :
    v ∈ colorFiber color c ↔ color v = c := by
  classical
  simp [colorFiber]

theorem polyform_complete_layer_sub {n k r : ℕ} (hr : 0 < r) (color : Fin n → Fin k)
    (x : Fin n → ℝ) :
    polyform r (completeColorable r color) x = (r.factorial : ℝ) *
      (orderedLayer r Finset.univ x - ∑ c : Fin k, orderedLayer r (colorFiber color c) x) := by
  classical
  let R := (Finset.univ : Finset (Fin n)).powersetCard r
  let F := fun e : Finset (Fin n) => ∏ v ∈ e, x v
  have hfiber (c : Fin k) : orderedLayer r (colorFiber color c) x =
      ∑ e ∈ R, if e ⊆ colorFiber color c then F e else 0 := by
    have hsets : (colorFiber color c).powersetCard r =
        R.filter (fun e => e ⊆ colorFiber color c) := by
      ext e
      simp [R, Finset.mem_powersetCard, and_comm]
    change (∑ e ∈ (colorFiber color c).powersetCard r, F e) = _
    rw [hsets, Finset.sum_filter]
  have hsingle (e : Finset (Fin n)) (he : e ∈ R) :
      (∑ c : Fin k, if e ⊆ colorFiber color c then F e else 0) =
        if Monochromatic color e then F e else 0 := by
    have hecard : e.card = r := (Finset.mem_powersetCard.mp he).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    by_cases hm : Monochromatic color e
    · rw [ite_eq_left hm]
      obtain ⟨c, hc⟩ := hm
      have hiff (j : Fin k) : e ⊆ colorFiber color j ↔ c = j := by
        constructor
        · intro hj
          exact (hc w hw).symm.trans ((mem_colorFiber color j w).mp (hj hw))
        · intro hcj t ht
          exact (mem_colorFiber color j t).mpr ((hc t ht).trans hcj)
      simp [hiff]
    · have hn (c : Fin k) : ¬ e ⊆ colorFiber color c :=
        fun hs => hm ⟨c, fun t ht => (mem_colorFiber color c t).mp (hs ht)⟩
      simp [hm, hn]
  have hmono : (∑ c : Fin k, orderedLayer r (colorFiber color c) x) =
      ∑ e ∈ R, if Monochromatic color e then F e else 0 := calc
    _ = ∑ c : Fin k, ∑ e ∈ R, if e ⊆ colorFiber color c then F e else 0 :=
      Finset.sum_congr rfl (fun c _ => hfiber c)
    _ = ∑ e ∈ R, ∑ c : Fin k, if e ⊆ colorFiber color c then F e else 0 :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl hsingle
  change (r.factorial : ℝ) * (∑ e ∈ R.filter (fun e => ¬ Monochromatic color e), F e) =
    (r.factorial : ℝ) * ((∑ e ∈ R, F e) - ∑ c : Fin k, orderedLayer r (colorFiber color c) x)
  rw [hmono, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply congrArg (fun y : ℝ => (r.factorial : ℝ) * y)
  apply Finset.sum_congr rfl
  intro e _
  by_cases hm : Monochromatic color e <;> simp [hm]

end KColorable
