import KacChapterSeven.TranslatedKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

variable {m b a c : Path} {L A B σ : ℝ} {w : MarkTable} {n h q : ℕ}
  {t x : ℝ} {E F : Finset ℕ}

theorem translate_sum (g : Path) (n : ℕ) (E F : Finset ℕ) (t x : ℝ) (h q : ℕ) :
    ‖∑ i ∈ Finset.range (n+1), (translateRow t g i:ℂ) *
      filteredHighDerivativeKernel E F t h q i (x:ℂ)‖ =
      |∑ i ∈ Finset.range (n+1), dampedPolynomial (highPolynomial E F t h q) (x-t) i * g i| := by
  simp_rw [highPolynomial_eval,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [translated_damping,translateRow]
  ring

theorem LayerRow.translated_high (hr : LayerRow m b L A σ w n h)
    (hk : LayerKernel E F t h q) (hx : t ≤ x) (ht : t*n ≤ h/4) :
    ‖∑ i ∈ Finset.range (n+1), (translateRow t (rowTerm m b σ w) i:ℂ) *
      filteredHighDerivativeKernel E F t h q i (x:ℂ)‖ ≤
      Real.exp (-(h:ℝ)/8)*scaleSD m b t⁻¹ := by
  have hd : (highPolynomial E F t h q).natDegree ≤ 2*h := by
    apply (filteredPower_degree _ _ _).trans
    have := hk.card
    omega
  rw [translate_sum,←Nat.Ico_zero_eq_range]
  exact uniform_damped_row hr.params hr.large hr.exponent hr.degree hk.pos
    (by linarith [hk.small]) hr.good hr.sign le_rfl hr.size (by exact_mod_cast hd)
    hr.depth hr.price (fun i hi => hk.translated_decay hx i
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2))
        hk.pos.le).trans ht))

theorem endpoint_growth (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hh : 2048*(L+1)^2 ≤ (h:ℝ)) (ht : 0 < t) {i : ℕ} (hi : t*((i:ℝ)+1) ≤ h) :
    scaleSD m b ((i:ℝ)+1) ≤ scaleSD m b t⁻¹ * Real.exp ((h:ℝ)/32) := by
  have hs := scaleSD_pos (all_scales hp (by linarith)) b t⁻¹
  rcases le_total ((i:ℝ)+1) t⁻¹ with hj | hj
  · exact (scaleSD_mono hp hL hj).trans (le_mul_of_one_le_right hs.le
      (Real.one_le_exp (by positivity)))
  apply (scaleSD_growth hp hL (inv_pos.mpr ht) hj).trans
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [Real.exp_le_exp,Real.log_inv]
  have he := Real.log_le_log (by positivity) hi
  rw [Real.log_mul ht.ne' (by positivity)] at he
  linarith only [(slow_log hL hh).1,mul_le_mul_of_nonneg_right he
    (show 0 ≤ L+1 by linarith)]

end KacChapterSeven
