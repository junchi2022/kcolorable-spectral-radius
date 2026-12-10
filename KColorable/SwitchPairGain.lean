module

public import KColorable.SwitchCoefficient
public import KColorable.RealPowers

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

def massPairValue (N M ell m : ℕ) (t U V : ℝ) : ℝ :=
  switchCoeff N M ell m t * U ^ ((ell : ℝ) / t) * V ^ ((m : ℝ) / t) +
    switchCoeff N M m ell t * U ^ ((m : ℝ) / t) * V ^ ((ell : ℝ) / t)

theorem massPairValue_le_switch {N M ell m : ℕ} {t U V : ℝ}
    (ht : 1 ≤ t) (hM : 0 < M) (hMN : M ≤ N) (hm : m < ell)
    (hU : 0 < U) (hUV : U < V) :
    massPairValue N M ell m t U V ≤ massPairValue N M ell m t V U := by
  have hab : (m : ℝ) / t < (ell : ℝ) / t :=
    div_lt_div_of_pos_right (by exact_mod_cast hm) (zero_lt_one.trans_le ht)
  apply sub_nonneg.mp
  unfold massPairValue
  rw [paired_switch_identity]
  exact mul_nonneg (sub_nonneg.mpr (switchCoeff_le ht hM hMN hm.le))
    (rpow_skew_pos hU hUV hab).le

theorem massPairValue_rank_sub_one_strict {N M r : ℕ} {t U V : ℝ}
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hMN : M < N) (hfit : r - 1 ≤ M)
    (hU : 0 < U) (hUV : U < V) :
    massPairValue N M (r - 1) 1 t U V < massPairValue N M (r - 1) 1 t V U := by
  have hm : 1 < r - 1 := by omega
  have hM : 0 < M := by omega
  have hex : ¬ (r - 1 = 1 ∧ (1 : ℕ) = 0 ∧ t = 1) := fun h => (ne_of_gt hm) h.1
  have hcoeff := switchCoeff_lt ht hM hMN hm hfit hex
  have hab : ((1 : ℕ) : ℝ) / t < ((r - 1 : ℕ) : ℝ) / t :=
    div_lt_div_of_pos_right (by exact_mod_cast hm) (zero_lt_one.trans_le ht)
  exact strict_paired_mass_gain hcoeff hU hUV hab

end KColorable
