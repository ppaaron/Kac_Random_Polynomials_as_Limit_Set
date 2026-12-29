import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Hadamard's theorem applied to ellipses with a real focal interval.
An analytic function bounded on a portion of a half plane cannot be
arbitrarily small on the focal interval while it stays fixed at zero. -/
open Set Complex Complex.HadamardThreeLines

namespace KacLimitSet2611

private theorem norm_cosh_le_cosh_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, norm_div, Real.cosh_eq]
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  simp only [Complex.norm_exp, Complex.neg_re] at h
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [htwo]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem exists_analytic_interval_bound {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (f : ℂ → ℂ) (A B : ℝ),
      DifferentiableOn ℂ f {z | -c < z.re ∧ ‖z‖ ≤ a+b+c/2} →
      (∀ z : ℂ, -c < z.re → ‖z‖ ≤ a+b+c/2 → ‖f z‖ ≤ B) →
      (∀ x ∈ Icc a b, ‖f (x:ℂ)‖ ≤ A) → ‖f 0‖ ≤ A^η*B^(1-η) := by
  let u := (a+b)/2
  let d := (b-a)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hdu : d < u := by dsimp [d,u]; linarith
  have hd1 : 1 < u/d := (lt_div_iff₀ hd).mpr (by linarith)
  have hd2 : 1 < (u+c/2)/d := (lt_div_iff₀ hd).mpr (by linarith)
  let r := Real.arcosh (u/d)
  let R := Real.arcosh ((u+c/2)/d)
  have hr : 0 < r := Real.arcosh_pos hd1
  have hrR : r < R := Real.strictMonoOn_arcosh (zero_lt_one.trans hd1)
    (zero_lt_one.trans hd2) (div_lt_div_of_pos_right (by linarith) hd)
  have hR := hr.trans hrR
  have hcr : d*Real.cosh r = u := by
    rw [Real.cosh_arcosh hd1.le, mul_div_cancel₀ _ hd.ne']
  have hcR : d*Real.cosh R = u+c/2 := by
    rw [Real.cosh_arcosh hd2.le, mul_div_cancel₀ _ hd.ne']
  have hre : r/R < 1 := (div_lt_iff₀ hR).mpr (by simpa using hrR)
  refine ⟨1-r/R,sub_pos.mpr hre,by linarith [div_pos hr hR],?_⟩
  intro f A B hf hb hA
  let E (w : ℂ) := (u:ℂ) - (d:ℂ)*Complex.cosh w
  let D := {z : ℂ | -c < z.re ∧ ‖z‖ ≤ a+b+c/2}
  have hE : MapsTo E (verticalClosedStrip 0 R) D := by
    intro w hw
    change w.re ∈ Icc 0 R at hw
    have hcc : ‖Complex.cosh w‖ ≤ Real.cosh R :=
      (norm_cosh_le_cosh_re w).trans (Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg hw.1, abs_of_nonneg hR.le]
        exact hw.2))
    have hcre := (Complex.re_le_norm (Complex.cosh w)).trans hcc
    refine ⟨?_,?_⟩
    · change -c < (E w).re
      simp only [E, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hcre hd.le]
    · change ‖E w‖ ≤ _
      calc
        _ ≤ ‖(u:ℂ)‖+‖(d:ℂ)*Complex.cosh w‖ := norm_sub_le _ _
        _ ≤ u+d*Real.cosh R := by
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, norm_mul, abs_of_pos hd]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcc hd.le)
        _ = _ := by rw [hcR]; dsimp only [u]; ring
  have hdE : Differentiable ℂ E := by
    have h₁ : Differentiable ℂ (fun _ : ℂ => (u:ℂ)) := differentiable_const _
    have h₂ : Differentiable ℂ (fun _ : ℂ => (d:ℂ)) := differentiable_const _
    exact h₁.sub (h₂.mul Complex.differentiable_cosh)
  let F := f ∘ E
  have hF : DifferentiableOn ℂ F (verticalClosedStrip 0 R) := hf.comp hdE.differentiableOn hE
  have hclose : IsClosed (verticalClosedStrip 0 R) := isClosed_Icc.preimage Complex.continuous_re
  have hsub : verticalStrip 0 R ⊆ verticalClosedStrip 0 R := preimage_mono Ioo_subset_Icc_self
  have hDF := (hF.mono (closure_minimal hsub hclose)).diffContOnCl
  have hFbound (w : ℂ) (hw : w ∈ verticalClosedStrip 0 R) : ‖F w‖ ≤ B :=
    hb (E w) (hE hw).1 (hE hw).2
  have hBdd : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 R) := by
    use B
    rintro _ ⟨w,hw,rfl⟩
    exact hFbound w hw
  have hLeft (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {0}) : ‖F w‖ ≤ A := by
    have hwr : w.re = 0 := hw
    have he : w = (w.im:ℂ)*I := by
      simpa only [hwr, Complex.ofReal_zero, zero_add] using (Complex.re_add_im w).symm
    have hcos : Complex.cosh w = (Real.cos w.im : ℂ) := by
      conv => lhs; rw [he]
      rw [Complex.cosh_mul_I, Complex.ofReal_cos]
    have hEq : E w = ((u-d*Real.cos w.im : ℝ) : ℂ) := by simp [E, hcos]
    rw [show F w = f (E w) from rfl, hEq]
    apply hA
    have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos w.im) hd.le
    have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one w.im) hd.le
    constructor <;> dsimp only [u,d] at * <;> linarith
  have hRight (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {R}) : ‖F w‖ ≤ B :=
    hFbound w (show w.re ∈ Icc 0 R from by
      rw [show w.re = R from hw]; exact ⟨hR.le,le_rfl⟩)
  have hzr : (r:ℂ) ∈ verticalClosedStrip 0 R := by
    change ((r:ℂ).re) ∈ Icc 0 R
    rw [Complex.ofReal_re]
    exact ⟨hr.le,hrR.le⟩
  have he0 : E (r:ℂ) = 0 := by
    change (u:ℂ) - (d:ℂ)*Complex.cosh (r:ℂ) = 0
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_mul, hcr, sub_self]
  have h :=
    norm_le_interp_of_mem_verticalClosedStrip' hR hzr hDF hBdd hLeft hRight
  simpa only [F, Function.comp_apply, he0, Complex.ofReal_re, sub_zero,
    sub_sub_cancel] using h

end KacLimitSet2611
