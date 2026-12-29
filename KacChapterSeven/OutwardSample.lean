import KacChapterSeven.OutwardCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sampleScale (k : ℕ) := scale k ^ 12
def sampleDegree (k : ℕ) := ⌈sampleScale k ^ 8⌉₊

def sampleFailure (k : ℕ) : Set Path := ⋃ i ∈ Finset.range (sampleCount (sampleScale k)),
  {u | |kacEval u (sampleDegree k) (samplePoint i)| ≤ 2/sampleScale k}

theorem sample_count_bound (k : ℕ) :
    (sampleCount (sampleScale k) : ℝ) ≤ 384*Real.log (scale k) + 1 := by
  have h := scale_one_le k
  unfold sampleCount sampleScale
  apply (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ h)))).le.trans
  rw [Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem sample_success : ∀ᵐ u ∂outP, ∀ᶠ k in atTop, u ∉ sampleFailure k := by
  letI := outward_heavy.1
  letI := outP_probability
  apply ae_eventually_notMem_of_summable_measureReal
  have hsum := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left 1540
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => ?_) hsum
  have ha := scale_one_le k
  have ha' := zero_lt_one.trans_le ha
  have hp : 0 < sampleScale k := by unfold sampleScale; positivity
  let E := fun i => {u : Path | |kacEval u (sampleDegree k) (samplePoint i)| ≤ 2/sampleScale k}
  have hh (i : ℕ) : outP.real (E i) ≤ 2*(2/sampleScale k) :=
    evaluation_small outward_density _ _ (by positivity)
  apply (measureReal_biUnion_finset_le _ E).trans
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_pow,one_pow]
  have h : (sampleCount (sampleScale k) : ℝ) ≤ 385*scale k := by
    linarith only [sample_count_bound k,Real.log_le_sub_one_of_pos ha',ha]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  unfold sampleScale
  field_simp
  have hv : scale k ≤ scale k^11 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 11)
  linarith only [scale_geometric k,hv]

theorem sample_degree_lt : ∀ᶠ k in atTop, (sampleDegree k : ℝ) ≤ height k := by
  filter_upwards [scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 96).eventually
    (eventually_ge_atTop 2))] with k hk
  have ha := scale_one_le k
  have hp := zero_lt_one.trans_le ha
  change 2 ≤ height k / scale k^96 at hk
  unfold sampleDegree sampleScale
  rw [← pow_mul]
  change (⌈scale k^96⌉₊:ℝ) ≤ _
  linarith only [(le_div_iff₀ (by positivity : 0 < scale k^96)).mp hk,
    Nat.ceil_lt_add_one (by positivity : 0 ≤ scale k^96),one_le_pow₀ ha (n := 96)]

theorem sample_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (sampleCount (sampleScale k) : ℝ)^2 + 1 ≤ ε * scale k := by
  have ht := Real.tendsto_log_atTop.comp scale_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually
      (eventually_ge_atTop (150000/ε)))] with k hk hv
  change 1 ≤ Real.log (scale k) at hk
  change 150000/ε ≤ Real.exp (Real.log (scale k)) / Real.log (scale k)^2 at hv
  rw [Real.exp_log (zero_lt_one.trans_le (scale_one_le k)),div_le_div_iff₀ hε
    (by positivity)] at hv
  have hh : (sampleCount (sampleScale k) : ℝ) ≤ 385*Real.log (scale k) := by
    linarith only [sample_count_bound k,hk]
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2,hv,one_le_pow₀ hk (n := 2)]

end KacChapterSeven
