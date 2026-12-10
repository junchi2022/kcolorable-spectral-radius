module

public import KColorable.SwitchDecomposition
public import KColorable.SwitchSumGain

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace KColorable

private theorem scaledChoose_mass_power {N : ℕ} (l : ℕ) {t a U : ℝ}
    (hN : 0 < N) (ht : 0 < t) (ha : 0 ≤ a) (hU : (N : ℝ) * a ^ t = U) :
    scaledChoose N l t * U ^ ((l : ℝ) / t) = (N.choose l : ℝ) * a ^ l := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hexp : t * ((l : ℝ) / t) = (l : ℝ) := by field_simp [ht.ne']
  have hp : (a ^ t) ^ ((l : ℝ) / t) = a ^ l := by
    rw [← Real.rpow_mul ha, hexp, Real.rpow_natCast]
  have hc : (N : ℝ) ^ (-((l : ℝ) / t)) * (N : ℝ) ^ ((l : ℝ) / t) = 1 := by
    rw [← Real.rpow_add hNR, neg_add_cancel, Real.rpow_zero]
  rw [← hU, Real.mul_rpow hNR.le (Real.rpow_nonneg ha t), hp]
  unfold scaledChoose
  calc
    _ = (N.choose l : ℝ) * ((N : ℝ) ^ (-((l : ℝ) / t)) * (N : ℝ) ^ ((l : ℝ) / t)) *
          a ^ l := by ring
    _ = _ := by rw [hc, mul_one]

theorem blockMonomial_eq_massTerm {N M : ℕ} (l m : ℕ) {a b t U V : ℝ}
    (hN : 0 < N) (hM : 0 < M) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : (N : ℝ) * a ^ t = U) (hV : (M : ℝ) * b ^ t = V) :
    blockMonomial N M l m a b = massTerm N M l m t U V := by
  symm
  calc
    massTerm N M l m t U V =
        (scaledChoose N l t * U ^ ((l : ℝ) / t)) *
          (scaledChoose M m t * V ^ ((m : ℝ) / t)) := by
      unfold massTerm switchCoeff
      ring
    _ = _ := by
      rw [scaledChoose_mass_power l hN ht ha hU, scaledChoose_mass_power m hM ht hb hV]
      unfold blockMonomial
      ring

end KColorable
