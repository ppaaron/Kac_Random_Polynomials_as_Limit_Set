import KacChapterSeven.TranslatedRow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem translated_offset {m b : Path} {L σ c a t x : ℝ} {h q j : ℕ} {E F : Finset ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 2048*(L+1)^2 ≤ h) (hσ : |σ| = 1)
    (ha : |a| ≤ 2*scaleHeight m b j*Real.exp c*c) (hc : 0 ≤ c)
    (hd : c ≤ (h:ℝ)/8) (hj : t*j ≤ h/4) (hk : LayerKernel E F t h q) (hx : t ≤ x) :
    |dampedPolynomial (highPolynomial E F t h q) (x-t) j * (σ^j*a)| ≤
      4*((h:ℝ)+1)*Real.exp (-3*h/32)*scaleSD m b t⁻¹*c := by
  let K := |dampedPolynomial (highPolynomial E F t h q) (x-t) j|
  let S := scaleSD m b ((j:ℝ)+1)
  have hm := all_scales hp (by linarith)
  have h₀ := scaleSD_pos hm b t⁻¹
  have hs : 0 < S := scaleSD_pos hm _ _
  have hv : 0 ≤ K := abs_nonneg _
  have h₁ : √((j:ℝ)+1)*K ≤ 4*Real.exp (-(h:ℝ)/2) :=
    (hk.translated_decay hx j hj).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_self _ (by have := hk.pos; positivity))) (by norm_num))
  have h₂ : S ≤ scaleSD m b t⁻¹ * Real.exp ((h:ℝ)/32) :=
    endpoint_growth hp hL hh hk.pos (by nlinarith [hk.small,sq_nonneg L])
  have h₃ : Real.exp (-(h:ℝ)/2)*Real.exp ((h:ℝ)/32)*Real.exp c ≤
      Real.exp (-3*h/32) := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [hd,Nat.cast_nonneg (α:=ℝ) h]
  rw [mul_comm, abs_mul,abs_mul,abs_pow,hσ,one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_right ha hv).trans
  rw [show 2*scaleHeight m b j*Real.exp c*c*K = (√((j:ℝ)+1)*K)*S*(2*Real.exp c*c)
    by unfold scaleHeight S; ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ hs.le (by positivity))
    (show 0 ≤ 2*Real.exp c*c by positivity)).trans
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ 8*scaleSD m b t⁻¹*c by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ 4*((h:ℝ)+1) by nlinarith [sq_nonneg L])
    (show 0 ≤ Real.exp (-3*h/32)*scaleSD m b t⁻¹*c by positivity)
  linarith only [h₄,h₅]

end KacChapterSeven
