import KacChapterSeven.CrossCluster
import KacChapterSeven.OutwardDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem deep_coefficient_envelope {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ i ∈ deep k, ∀ N, moderate (10*m i) (byDegree b w) N := by
  letI := (inward_heavy hp hL).1
  have he := ae_coefficient_envelope (inward_heavy hp hL).2.2.1
  filter_upwards [(byDegree_preserving hp hL).quasiMeasurePreserving.ae he] with w hw
  obtain ⟨B,hB⟩ := eventually_atTop.mp hw
  have ht := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((B:ℝ)+1)^3))
  filter_upwards [ht] with k hk
  intro i hi N p _
  have hm := sixty_mono hp hL ((first_strict.id_le k).trans
    (Finset.mem_Ico.mp (deep_ordinary hi)).1)
  have h : (k:ℝ) ≤ m i := by
    apply le_trans _ hm
    apply le_trans _ (show m 0 * 60^k ≤ m k by simpa only [zero_add] using mark_scale_later hp hL 0 k)
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 59) k
    norm_num at hh
    linarith only [hh,show 0 ≤ (k:ℝ) by positivity,
      mul_le_mul_of_nonneg_right (mark_minimum hp hL 0) (show (0:ℝ) ≤ 60^k by positivity)]
  have ha : 1 ≤ 10*m i := by linarith [all_scales hp (by linarith) i]
  rcases le_total p B with h'|h'
  · apply (hB B le_rfl p (by omega)).trans
    exact le_trans (by linarith only [hk,h,ha] : ((B:ℝ)+1)^3 ≤ 10*m i)
      (le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_pow₀ (by simp)))
  · exact (hB p h' p (by omega)).trans (le_mul_of_one_le_left (by positivity) ha)

theorem deep_radius {m : Path} {L : ℝ} (hL : 10^12 ≤ L) {w : MarkColumns}
    {i : ℕ} (hm : 2 ≤ m i) (hg : w ∈ ordinaryGood L m i) :
    let r := Real.exp (-(1/m i))
    markSample L w i ≤ r^2 ∧ r ∈ Icc 0 (slowRadius (10*m i)) := by
  have ha : 0 < m i := by linarith
  have hpos := (position_info hg.1).2.2
  constructor
  · simp only [markSample,radMark,sq,← Real.exp_add,Real.exp_le_exp]
    rw [← neg_add,neg_le_neg_iff,← add_div,div_le_div_iff₀ ha (by positivity)]
    linarith only [hpos,hm,mul_le_mul_of_nonneg_right hL ha.le]
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [slowRadius,Real.exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (by positivity : 0 < 1/m i+1)
    (Real.add_one_le_exp _)).trans
  field_simp
  linarith only [hm]

theorem horizon_power {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    ∀ᶠ k in atTop, ∀ i ∈ deep k,
      Real.exp (-(1/m i)) ^ (horizon m k i) * (10*m i)^6 ≤ 1/10 := by
  filter_upwards [width_growth.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually
    (eventually_ge_atTop (200*L)))] with k hk
  intro i hi
  have hw := width_ge k
  have hw' := width_pos k
  change 200*L ≤ Real.exp (width k)/width k^2 at hk
  have ha : 0 < m i := by linarith [all_scales hp (by linarith) i]
  have h₁ : m i ≤ Real.exp (20*L*width k^2) := by
    have hl : i ≤ firstLayer (k+2) :=
      (Finset.mem_Ico.mp (deep_in_block k hi)).2.le.trans
        (first_strict.monotone (by omega))
    apply (sixty_mono hp hL hl).trans
    rw [cluster_time_eq hp,Real.exp_le_exp]
    linarith only [(cluster_time_bounds hL k).2]
  have h₂ : (horizon m k i:ℝ)* (1/m i) ≥ Real.exp (width k) := by
    rw [mul_one_div,ge_iff_le,le_div_iff₀ ha,mul_comm]
    exact Nat.le_ceil _
  have h₃ : 10*m i ≤ Real.exp (10+20*L*width k^2) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp 10]) h₁ ha.le (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 6) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  apply le_trans _ (show Real.exp (-10) ≤ 1/10 by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 10]))
  rw [Real.exp_le_exp]
  push_cast
  linarith only [h₂,(le_div_iff₀ (by positivity : 0 < width k^2)).mp hk,hL,
    mul_le_mul_of_nonneg_left (one_le_pow₀ hw (n := 2)) (show 0 ≤ L by linarith)]

end KacChapterSeven
