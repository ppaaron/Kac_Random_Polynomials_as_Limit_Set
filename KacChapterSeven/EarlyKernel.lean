import KacChapterSeven.SlowScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem LayerKernel.log_decay {E F : Finset ℕ} {t x : ℝ} {h q : ℕ}
    (hk : LayerKernel E F t h q) (hx : t ≤ x) (j : ℕ) :
    √((j:ℝ)+1)*‖filteredHighDerivativeKernel E F t h q j (x:ℂ)‖ ≤
      2*((h:ℝ)+1)*Real.exp (-((h:ℝ)/4)*(1+logShift t h j)) := by
  obtain ⟨R,ℓ,hR,hℓ,hs,hd,hsc⟩ := hk.budget
  rw [div_eq_mul_one_div (h:ℝ) 8,mul_comm (h:ℝ)] at hsc
  have hc : 7*t/8 ≤ (x:ℂ).re := by rw [Complex.ofReal_re]; linarith [hk.pos]
  exact filtered_high_kernel_log_localization E F hk.pos hk.small hR hℓ hs hk.order hk.room
    hk.scale hd (le_refl (1/8:ℝ)) hsc j _ hc

theorem early_kernel_single {m b : Path} {L σ c a t x : ℝ} {h q j : ℕ} {E F : Finset ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 2048*(L+1)^2 ≤ h) (hσ : |σ| = 1)
    (ha : |a| ≤ 2*scaleHeight m b j*Real.exp c*c) (hc : 0 ≤ c)
    (hd : c ≤ (h:ℝ)/8*(1+logShift t h j)) (hk : LayerKernel E F t h q) (hx : t ≤ x) :
    ‖((σ^j*a:ℝ):ℂ)*filteredHighDerivativeKernel E F t h q j (x:ℂ)‖ ≤
      4*((h:ℝ)+1)*Real.exp (-3*h/32)*scaleSD m b t⁻¹*c := by
  let K := ‖filteredHighDerivativeKernel E F t h q j (x:ℂ)‖
  let S := scaleSD m b ((j:ℝ)+1)
  let D := 1+logShift t h j
  have hm := all_scales hp (by linarith)
  have h₀ := scaleSD_pos hm b t⁻¹
  have hs : 0 < S := scaleSD_pos hm _ _
  have hv : 0 ≤ K := norm_nonneg _
  have hl : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  have h₁ : √((j:ℝ)+1)*K ≤ 2*((h:ℝ)+1)*Real.exp (-((h:ℝ)/4)*D) := hk.log_decay hx _
  have h₂ : S ≤ scaleSD m b t⁻¹ * Real.exp ((h:ℝ)/32*D) := shifted_scale hp hL hh hk.pos _
  have h₃ : Real.exp (-((h:ℝ)/4)*D)*Real.exp ((h:ℝ)/32*D)*Real.exp c ≤
      Real.exp (-3*h/32) := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    change c ≤ (h:ℝ)/8*D at hd
    linarith only [hd,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h)]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,hσ,one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_right ha hv).trans
  rw [show 2*scaleHeight m b j*Real.exp c*c*K = (√((j:ℝ)+1)*K)*S*(2*Real.exp c*c)
    by unfold scaleHeight S; ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ hs.le (by positivity))
    (show 0 ≤ 2*Real.exp c*c by positivity)).trans
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ 4*((h:ℝ)+1)*scaleSD m b t⁻¹*c by positivity)
  linarith only [h₄]

end KacChapterSeven
