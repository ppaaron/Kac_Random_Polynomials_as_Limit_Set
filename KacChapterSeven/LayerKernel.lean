import KacChapterSeven.RowSuppression
import KacFiniteMomentLimitSet.FilteredRootAlternative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

structure LayerKernel (E F : Finset ℕ) (t : ℝ) (h q : ℕ) : Prop where
  pos : 0 < t
  small : t ≤ 1/8
  card : E.card ≤ h
  order : 0 < q
  room : 2*q ≤ h
  scale : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q
  budget : ∃ R ℓ : ℝ, 0 < R ∧ 0 < ℓ ∧ 1/2 ≤ t*ℓ ∧ (E.card:ℝ)/R ≤ t/8 ∧
    √ℓ * filterAmplitudeScale E R * kacLogDerivativePeak q ≤
      t^q * filteredLogDerivativeScale (finiteExponentFilter E) F t q * Real.exp ((h:ℝ)/8)

def highPolynomial (E F : Finset ℕ) (t : ℝ) (h q : ℕ) :=
  filteredPower E h (shortLogDerivativeFactor t h q
    (filteredLogDerivativeScale (finiteExponentFilter E) F t q))

def lowPolynomial (E F : Finset ℕ) (t : ℝ) (q : ℕ) :=
  filteredPower E q (filteredLogDerivativeScale (finiteExponentFilter E) F t q)⁻¹

theorem highPolynomial_eval (E F : Finset ℕ) (t x : ℝ) (h q i : ℕ) :
    filteredHighDerivativeKernel E F t h q i (x:ℂ) =
      (dampedPolynomial (highPolynomial E F t h q) x i : ℂ) := by
  rw [highPolynomial,filteredPower_eval,filteredHighDerivativeKernel,kacLogDerivativeWeight]
  push_cast
  rw [show -(i:ℂ)*x = -(x:ℂ)*i by ring]
  ring

theorem lowPolynomial_eval (E F : Finset ℕ) (t : ℝ) (q i : ℕ) :
    filteredNormalizedDerivativeWeight E F t q i =
      dampedPolynomial (lowPolynomial E F t q) t i := by
  rw [lowPolynomial,filteredPower_eval,filteredNormalizedDerivativeWeight,div_eq_mul_inv]

variable {E F : Finset ℕ} {t : ℝ} {h q : ℕ}

theorem LayerKernel.high_decay (hk : LayerKernel E F t h q) {x : ℝ} (hx : t ≤ x) (i : ℕ) :
    √((i:ℝ)+1) * |dampedPolynomial (highPolynomial E F t h q) x i| ≤
      4*Real.exp (-(h:ℝ)/2-t*i/16) := by
  obtain ⟨R,ℓ,hR,hℓ,hs,hd,hsc⟩ := hk.budget
  rw [div_eq_mul_one_div (h:ℝ) 8,mul_comm (h:ℝ)] at hsc
  have hc : 7*t/8 ≤ (x:ℂ).re := by rw [Complex.ofReal_re]; linarith [hk.pos]
  have hv := filtered_high_kernel_radius_decay E F hk.pos hk.small hR hℓ hs hk.order hk.room
    hk.scale hd hsc i (x:ℂ) hc
  rw [highPolynomial_eval,Complex.norm_real,Real.norm_eq_abs] at hv
  apply hv.trans
  have h' : 1/4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    linarith [Real.exp_one_lt_d9]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h' h)
      (by positivity : (0:ℝ) ≤ 2*Real.exp (1/8*↑h))) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg hk.pos.le (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) h]))
    (Real.exp_pos _).le (by norm_num)

theorem LayerKernel.low_decay (hk : LayerKernel E F t h q) {i : ℕ} (hi : 8*(h:ℝ) ≤ t*i) :
    √((i:ℝ)+1) * |dampedPolynomial (lowPolynomial E F t q) t i| ≤
      4*Real.exp (-(h:ℝ)/2-t*i/16) := by
  obtain ⟨R,ℓ,hR,hℓ,hs,hd,hsc⟩ := hk.budget
  rw [← lowPolynomial_eval]
  apply (filtered_low_weight_radius_large_index E F hk.pos (by linarith [hk.small])
    hR hℓ hs (by positivity) (by exact_mod_cast hk.room) hk.scale hd hsc i hi).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hi])) (by norm_num)

end KacChapterSeven
