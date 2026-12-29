import KacChapterSeven.StripDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Metric

theorem strip_envelope {ξ : Path} {n : ℕ} {A s : ℝ} (ha : 3 ≤ A)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ A * Real.sqrt n)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : s*n ≤ A) {z : ℂ} (hz : ‖z‖ ≤ s/2) :
    ‖kacComplexEval ξ n ((↑(1-s):ℂ)+z)‖ ≤ Real.sqrt n * A^4 := by
  let q : ℂ := (↑(1-s):ℂ)+z
  have hp : 0 ≤ A := by linarith
  have hq : ‖q‖ ≤ 1 := by
    have h := norm_add_le (↑(1-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs₁)] at h
    linarith only [h,hz,hs]
  have hw : ‖q-1‖ ≤ 2*s := by
    have he : q-1=(↑(-s):ℂ)+z := by simp only [q,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]; ring
    rw [he]
    have h := norm_add_le (↑(-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hs] at h
    linarith only [h,hz,hs]
  have hsum : (∑ j ∈ Finset.range n, ‖q‖^j) ≤ (n:ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      (fun j _ => pow_le_one₀ (norm_nonneg q) hq (n := j)))
  have hterm := mul_le_mul hw hsum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  apply (complex_abel_envelope hpartial q).trans
  rw [show Real.sqrt n*A^4=A*Real.sqrt n*A^3 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : 1+2*A ≤ A^3 := by
    exact le_trans (by nlinarith : 1+2*A ≤ A^2) (pow_le_pow_right₀ (by linarith) (by decide))
  linarith only [hh,hterm,hs₂,pow_le_one₀ (norm_nonneg q) hq (n := n)]

theorem strip_end_envelope {ξ : Path} {n : ℕ} {A s : ℝ} (ha : 3 ≤ A) (he : Real.exp 4 ≤ A)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ A * Real.sqrt n)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hs₂ : s*n ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2*s) :
    ‖kacComplexEval ξ n ((↑(1-s):ℂ)+z)‖ ≤ Real.sqrt n * A^4 := by
  have hp : 0 ≤ A := by linarith
  apply (endpoint_growing_disk (by positivity) hpartial hs hs₁ hz).trans
  rw [show Real.sqrt n*A^4=A*Real.sqrt n*A^3 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.exp_le_exp_of_le (by linarith only [hs₂] : 4*n*s ≤ 4)).trans
  exact he.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 1 ≤ 3))

end KacChapterSeven
