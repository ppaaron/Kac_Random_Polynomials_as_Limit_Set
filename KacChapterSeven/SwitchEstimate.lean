import KacChapterSeven.ChangeWinner

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem rate_power_identity (p : ℝ) (M k : ℕ) :
    (1-(1-p)^k)*(∑ i ∈ Finset.range M, geoRate p i^k) = 1-((1-p)^M)^k := by
  simp_rw [geoRate,show ∀ i : ℕ, ((1-p)^i)^k=((1-p)^k)^i from
    fun i => by rw [←pow_mul,←pow_mul,Nat.mul_comm]]
  rw [mul_neg_geom_sum]

theorem rate_square_lower {p : ℝ} (hp : 0 < p) (hp' : p < 1) {M : ℕ}
    (hm : 10^11 ≤ (M:ℝ)*p) :
    0.49999999 ≤ p*(∑ i ∈ Finset.range M, geoRate p i^2) := by
  have hs := rate_power_identity p M 2
  have hv := geometric_small hp hp' (show 10^10 ≤ (M:ℝ)*p by linarith only [hm])
  have h₁ := pow_le_pow_left₀ (pow_nonneg (sub_pos.mpr hp').le M) hv 2
  have h₂ : 0 ≤ p^2*(∑ i ∈ Finset.range M, geoRate p i^2) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [h₁,h₂,hs]

theorem rate_cube_upper {p : ℝ} (hp : 0 < p) (hp' : p ≤ 0.0001) (M : ℕ) :
    p*(∑ i ∈ Finset.range M, geoRate p i^3) ≤ 0.334 := by
  have hu : 2.999*p ≤ 1-(1-p)^3 := by
    linarith only [show 0 < p^3 by positivity,hp,mul_le_mul_of_nonneg_left hp' hp.le]
  have hv := geo_pos (by linarith : p < 1)
  have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ ∑ i ∈ Finset.range M, geoRate p i^3
    from Finset.sum_nonneg (fun i _ => pow_nonneg (hv i).le _))
  rw [rate_power_identity] at h
  have hh : 0 ≤ ((1-p)^M)^3 := pow_nonneg (hv M).le _
  linarith only [h,hh]

theorem switch_estimate {p : ℝ} (hp : 0 < p) (hp' : p ≤ 0.0001) {N M : ℕ}
    (hMN : M+M ≤ N) (hm : 10^11 ≤ (M:ℝ)*p) :
    0.00099964 ≤ clocks.real (winnerChange N M p) := by
  have hu : p < 1 := by linarith
  apply le_trans _ (winner_change_sum hp hu hMN hm)
  unfold switchSlack
  linarith only [rate_square_lower hp hu hm,rate_cube_upper hp hp' M]

end KacChapterSeven
