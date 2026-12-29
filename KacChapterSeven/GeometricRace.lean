import KacChapterSeven.Dominance
import KacChapterSeven.OutwardEstimates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gridStretch : ℝ := 1.002002
def switchSlack : ℝ := 0.00200199
def geoRate (p : ℝ) (i : ℕ) := (1-p)^i
def rateSum (p : ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, geoRate p i

theorem stretch_gt : 1 < gridStretch := by norm_num [gridStretch]

theorem stretch_log : Real.log gridStretch ≤ 0.002 := by
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans stretch_gt)).mpr
  exact le_trans (by norm_num [gridStretch]) (exp_ge_quadratic (by norm_num))

theorem geo_pos {p : ℝ} (hp : p < 1) (i : ℕ) : 0 < geoRate p i :=
  pow_pos (sub_pos.mpr hp) _

theorem rate_identity (p : ℝ) (N : ℕ) : p * rateSum p N = 1-(1-p)^N := by
  simpa only [sub_sub_cancel,rateSum,geoRate] using mul_neg_geom_sum (1-p) N

theorem rate_upper {p : ℝ} (hp : p < 1) (N : ℕ) : p * rateSum p N ≤ 1 := by
  rw [rate_identity]
  exact sub_le_self _ (pow_nonneg (sub_pos.mpr hp).le _)

theorem geometric_small {p : ℝ} (hp : 0 < p) (hp' : p < 1) {N : ℕ}
    (hn : 10^10 ≤ (N:ℝ)*p) : (1-p)^N ≤ (10:ℝ)⁻¹ ^ (10:ℕ) := by
  have hh := one_add_mul_le_pow (show -2 ≤ p by linarith) N
  have ht : (1-p)^N*(1+p)^N ≤ 1 := by
    rw [←mul_pow]
    apply pow_le_one₀ (by have := sub_pos.mpr hp'; positivity)
    nlinarith only [sq_nonneg p]
  have hu : (10:ℝ)^10 ≤ (1+p)^N := by linarith only [hh,hn]
  have hv := (mul_le_mul_of_nonneg_left hu (pow_nonneg (sub_pos.mpr hp').le N)).trans ht
  rw [inv_pow,←one_div,le_div_iff₀ (by positivity)]
  exact hv

theorem gap_rate {p : ℝ} (hp : 0 < p) (hp' : p < 1) {M : ℕ}
    (hm : 10^11 ≤ (M:ℝ)*p) :
    switchSlack ≤ p*(rateSum (p/gridStretch) M - rateSum p M) := by
  have hd := zero_lt_one.trans stretch_gt
  have hq := div_pos hp hd
  have hq' := (div_lt_one hd).mpr (hp'.trans stretch_gt)
  have hM : 10^10 ≤ (M:ℝ)*(p/gridStretch) := by
    rw [←mul_div_assoc,le_div_iff₀ hd]
    unfold gridStretch
    linarith only [hm]
  have h₁ := geometric_small hq hq' hM
  have h₂ : p*rateSum (p/gridStretch) M =
      gridStretch*(1-(1-p/gridStretch)^M) := by
    rw [← rate_identity (p/gridStretch),←mul_assoc,mul_div_cancel₀ _ hd.ne']
  rw [mul_sub,h₂]
  have h₃ := rate_upper hp' M
  unfold switchSlack gridStretch at *
  linarith only [h₁,h₃]

end KacChapterSeven
