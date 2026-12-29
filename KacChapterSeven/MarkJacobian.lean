import KacChapterSeven.ModelTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def clockCut (w x : ℝ) := w*(1+x)^(-alpha)

theorem clockCut_bounds {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    0 < clockCut w x ∧ clockCut w x ≤ w := by
  unfold clockCut
  exact ⟨by positivity,mul_le_of_le_one_right hw.le (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (neg_nonpos.mpr alpha_pos.le))⟩

theorem mark_inverse {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    markAmplitude w (clockCut w x) - 1 = x := by
  have hp : 0 < 1+x := by positivity
  have he : w/clockCut w x = (1+x)^alpha := by
    rw [clockCut,Real.rpow_neg hp.le]
    field_simp
  rw [markAmplitude,he,show alpha = (↑(3999+1:ℕ):ℝ)⁻¹ by norm_num [alpha],
    Real.rpow_inv_natCast_pow hp.le (by decide)]
  ring

theorem mark_jacobian {w a : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ z in Icc (clockCut w a) w, f (markAmplitude w z - 1)) =
    w*alpha * ∫ x in Icc (0:ℝ) a, (1+|x|)^(-(1+alpha))*f x := by
  let D (x : ℝ) := w*(-alpha*(1+x)^(-alpha-1))
  have hd : ∀ x ∈ Icc (0:ℝ) a, HasDerivAt (clockCut w) (D x) x := by
    intro x hx
    have hp : 0 < 1+x := by linarith only [hx.1]
    have h := (((hasDerivAt_id' x).const_add 1).rpow_const (p:=-alpha)
      (Or.inl hp.ne')).const_mul w
    simpa only [one_mul,clockCut,D] using h
  have hs : StrictAntiOn (clockCut w) (Icc (0:ℝ) a) := by
    intro x hx y _ h
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
      (by linarith only [hx.1]) (by linarith only [h]) (neg_neg_of_pos alpha_pos)) hw
  have hc : ContinuousOn (clockCut w) (Icc (0:ℝ) a) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have he := hc.image_Icc_of_antitoneOn ha hs.antitoneOn
  rw [show clockCut w 0 = w by simp [clockCut]] at he
  rw [←he,integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x hx => (hd x hx).hasDerivWithinAt) hs.injOn,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [smul_eq_mul,mark_inverse hw hx.1,abs_of_nonneg hx.1]
  have hp : 0 < 1+x := by linarith only [hx.1]
  unfold D
  rw [abs_mul,abs_of_pos hw,abs_mul,abs_neg,abs_of_pos alpha_pos,
    abs_of_pos (Real.rpow_pos_of_pos hp _),show -alpha-1=-(1+alpha) by ring]
  ring

end KacChapterSeven
