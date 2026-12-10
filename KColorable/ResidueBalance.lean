module

public import KColorable.ColorDecomposition
public import KColorable.Targets

@[expose] public section


set_option autoImplicit false

namespace KColorable

theorem residue_classSize_bounds (n k : ℕ) (hk : 0 < k) (i : Fin k) :
    n / k ≤ classSize (residueColor n k hk) i ∧
      classSize (residueColor n k hk) i ≤ n / k + 1 := by
  classical
  let S := colorFiber (residueColor n k hk) i
  let Q := S.image (fun v : Fin n => v.val / k)
  have hrem (v : Fin n) (hv : v ∈ S) : v.val % k = i.val :=
    congrArg Fin.val ((mem_colorFiber (residueColor n k hk) i v).mp hv)
  have hcard : Q.card = classSize (residueColor n k hk) i := by
    change (S.image (fun v : Fin n => v.val / k)).card = S.card
    apply Finset.card_image_of_injOn
    intro v hv w hw heq
    change v.val / k = w.val / k at heq
    apply Fin.ext
    calc
      v.val = v.val % k + k * (v.val / k) := (Nat.mod_add_div v.val k).symm
      _ = w.val % k + k * (w.val / k) := by rw [hrem v hv, hrem w hw, heq]
      _ = w.val := Nat.mod_add_div w.val k
  have hlow : Finset.range (n / k) ⊆ Q := by
    intro q hq
    have hq' : q + 1 ≤ n / k := Finset.mem_range.mp hq
    have hlt : i.val + k * q < k * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hi := i.isLt
      omega
    let v : Fin n := ⟨i.val + k * q,
      hlt.trans_le ((Nat.mul_le_mul_left k hq').trans (Nat.mul_div_le n k))⟩
    have hv : v ∈ S := by
      apply (mem_colorFiber (residueColor n k hk) i v).mpr
      apply Fin.ext
      change (i.val + k * q) % k = i.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    change (i.val + k * q) / k = q
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hupp : Q ⊆ Finset.range (n / k + 1) := by
    intro q hq
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt v.isLt)))
  constructor
  · simpa only [Finset.card_range, hcard] using Finset.card_le_card hlow
  · simpa only [Finset.card_range, hcard] using Finset.card_le_card hupp

theorem residue_color_balanced : ResidueColorBalancedGoal := by
  intro n k hk i j
  exact (residue_classSize_bounds n k hk i).2.trans
    (Nat.succ_le_succ (residue_classSize_bounds n k hk j).1)

end KColorable
