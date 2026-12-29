import KacChapterSeven.GapRemainder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem band_accuracy {m : Path} {L γ a : ℝ} (hm : ∀ i, 2 ≤ m i) (b : Path)
    (hL : 30 ≤ L) (hγ : 0 < γ) (ha : 0 < a) :
    ∀ᶠ k in atTop, ∀ u : ℝ, lowerSite L γ k ≤ |u| →
      1 + barrier L γ m b k ≤ a * (Real.cosh u * sd m b (k+1)) := by
  have ht : Tendsto (fun k => γ/2 * width k) atTop atTop :=
    width_growth.const_mul_atTop (by positivity)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually
    (eventually_ge_atTop (4/a))] with k hk
  intro u hu
  let A := (gapStart L k + γ*width k)/2
  have hb : 1 ≤ barrier L γ m b k :=
    one_le_mul_of_one_le_of_one_le (sd_large hm _ _)
      (Real.one_le_exp (by have := gapStart_pos hL k; have := width_pos k; positivity))
  have hc : Real.exp A * Real.exp (γ/2*width k) ≤ 2*Real.cosh u := by
    rw [← Real.exp_add,← Real.cosh_abs,Real.cosh_eq]
    have he : A + γ/2*width k ≤ |u| := by unfold A; unfold lowerSite at hu; linarith
    linarith only [Real.exp_le_exp.mpr he,Real.exp_pos (-|u|)]
  have hd : 2 * Real.exp A ≤ a * Real.cosh u := by
    have he : 4 ≤ Real.exp (γ/2*width k) * a := (div_le_iff₀ ha).mp hk
    linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos A).le,
      mul_le_mul_of_nonneg_right hc ha.le]
  change 1 ≤ sd m b (k+1) * Real.exp A at hb
  change 1 + sd m b (k+1) * Real.exp A ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_right hd (sd_nn m b (k+1))]

def BandSigns (P : Polynomial ℝ) (S : Finset ℕ) (w : Path) (a p q : ℝ) :=
  ∀ u : ℝ, |u| ∈ Icc p q → a < |sampled S w u| →
    0 < sampled S w u * P.eval (Real.tanh u)

theorem band_signs {m b : Path} {L γ a : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) (ha : 0 < a) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ n : ℕ, m (firstLayer (k+1)) ≤ n →
      BandSigns (kacPolynomial (byDegree b w) n) (band L γ k) (gapPath m b k w) a
        (lowerSite L γ k) (upperSite L γ k) := by
  have hm := all_scales hp (by linarith)
  filter_upwards [band_remainder hp hL hγ hg] with w hw
  filter_upwards [hw,band_accuracy hm b hL hγ ha] with k hk hv
  intro n hn u hu ht
  have hd : 0 < sd m b (k+1) := zero_lt_one.trans_le (sd_large hm b _)
  have hc := Real.cosh_pos u
  rw [kacPolynomial_eval]
  apply sign_preserved (c := Real.cosh u * sd m b (k+1))
  have he : sampled (band L γ k) (gapPath m b k w) u * (Real.cosh u * sd m b (k+1)) =
      bandValue b L γ k w (Real.tanh u) := by
    rw [sampled_eq_bandValue]
    field_simp
  rw [he]
  exact ((hk n hn u hu.2).trans (hv u hu.1)).trans_lt
    (mul_lt_mul_of_pos_right ht (mul_pos hc hd))

theorem margin_flip {x y X Y a : ℝ} (h : margin a x y)
    (h₁ : 0 < x*X) (h₂ : 0 < y*Y) : X*Y < 0 := by
  have he : 0 < (x*y)*(X*Y) := by
    rw [mul_mul_mul_comm]
    exact mul_pos h₁ h₂
  by_contra! hy
  exact he.not_ge (mul_nonpos_of_nonpos_of_nonneg h.1.le hy)

end KacChapterSeven
