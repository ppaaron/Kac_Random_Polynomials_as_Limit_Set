import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.KacOriginDeterministicBound
import KacLimitSet2611.KacExpectedRootCount

/-! Quantitative bounds for the high coefficient envelope and the
number of initial coefficients below a fixed threshold. -/
open Finset Filter MeasureTheory Set
open scoped Topology ENNReal

namespace KacLimitSet2611

def kacSmallPrefix (b : ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  (↑(range k):Set ℕ).pi (fun _ => {x | |x|<b})

theorem measurableSet_kacSmallPrefix (b : ℝ) (k : ℕ) :
    MeasurableSet (kacSmallPrefix b k) :=
  MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ =>
    measurableSet_lt measurable_id.abs measurable_const)

theorem iidCoefficientMeasure_real_kacSmallPrefix {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (b : ℝ) (k : ℕ) :
    (iidCoefficientMeasure ν).real (kacSmallPrefix b k)=(ν.real {x | |x|<b})^k := by
  unfold iidCoefficientMeasure kacSmallPrefix
  simp only [measureReal_def]
  rw [Measure.infinitePi_pi]
  · simp only [prod_const,card_range,ENNReal.toReal_pow]
  · intro _ _
    exact measurableSet_lt measurable_id.abs measurable_const

noncomputable def kacSmallPrefixDepth (b : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (kacSmallPrefix b k).indicator (fun _ => (1:ℝ)) ξ

theorem integrable_kacSmallPrefixDepth {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (b : ℝ) (n : ℕ) :
    Integrable (kacSmallPrefixDepth b n) (iidCoefficientMeasure ν) :=
  integrable_finset_sum _ (fun k _ => (integrable_const _).indicator (measurableSet_kacSmallPrefix b k))

theorem integral_kacSmallPrefixDepth_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b : ℝ} (hb : ν.real {x | |x|<b}<1) (n : ℕ) :
    (∫ ξ, kacSmallPrefixDepth b n ξ ∂iidCoefficientMeasure ν)≤
      1/(1-ν.real {x | |x|<b}) := by
  let p := ν.real {x | |x|<b}
  have hp : 0≤p := measureReal_nonneg
  unfold kacSmallPrefixDepth
  rw [integral_finset_sum _ (fun k _ =>
    (integrable_const _).indicator (measurableSet_kacSmallPrefix b k))]
  simp only [integral_indicator_const _ (measurableSet_kacSmallPrefix _ _),
    smul_eq_mul,mul_one, iidCoefficientMeasure_real_kacSmallPrefix]
  exact ((summable_geometric_of_lt_one hp hb).sum_le_tsum _
    (fun _ _ => pow_nonneg hp _)).trans_eq (tsum_geometric_of_lt_one hp hb |>.trans (one_div _).symm)

theorem kacSmallPrefixDepth_ge_of_all_small {b : ℝ} {n k : ℕ}
    (hk : k≤n+1) {ξ : ℕ → ℝ} (hξ : ∀ j<k,|ξ j|<b) :
    (k:ℝ)≤kacSmallPrefixDepth b n ξ := by
  unfold kacSmallPrefixDepth
  calc
    _ = ∑ j ∈ range k, (kacSmallPrefix b j).indicator (fun _ => (1:ℝ)) ξ := by
      rw [show (∑ j∈range k, (kacSmallPrefix b j).indicator (fun _ => (1:ℝ)) ξ)=
        ∑ _j∈range k, (1:ℝ) from sum_congr rfl (fun j hj =>
          indicator_of_mem (show ξ∈kacSmallPrefix b j from fun i hi =>
            hξ _ ((mem_range.mp hi).trans (mem_range.mp hj))) _)]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) (fun j _ _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)

theorem exists_coefficient_envelope_tail_of_exponential_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) :
    ∃ A>0, ∃ C≥0, ∀ n : ℕ,
      (iidCoefficientMeasure ν).real {ξ : ℕ → ℝ | ∃ j≤n, A*Real.log ((n:ℝ)+1) < |ξ j|}≤
        C*(((n:ℝ)+1)^3)⁻¹ := by
  obtain ⟨α,hα,h⟩ := hExp
  let A := 4/α
  let C := ∫ x, Real.exp (α*|x|) ∂ν
  have hC : 0≤C := integral_nonneg (fun x => (Real.exp_pos _).le)
  refine ⟨A,by unfold A; positivity,C,hC,fun n => ?_⟩
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have he : Real.exp (-α*(A*Real.log N))=(N^4)⁻¹ := by
    rw [show -α*(A*Real.log N)= -(((4:ℕ):ℝ)*Real.log N) by unfold A; field_simp; ring,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hN]
  have hp (j : Fin (n+1)) :
      (iidCoefficientMeasure ν).real {ξ | A*Real.log N < |ξ j|}≤C*(N^4)⁻¹ := by
    have hM : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j.val) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply j.val,(iidCoefficient_hasLaw ν j.val).map_eq⟩
    have hSet : MeasurableSet {x : ℝ | A*Real.log N < |x|} :=
      measurableSet_lt measurable_const measurable_id.abs
    change (iidCoefficientMeasure ν).real ((fun ξ : ℕ → ℝ => ξ j.val) ⁻¹'
      {x | A*Real.log N < |x|})≤_
    rw [hM.measureReal_preimage hSet.nullMeasurableSet]
    exact (measureReal_abs_gt_le_of_abs_exp hα h _).trans_eq (by rw [he])
  have hE : {ξ : ℕ → ℝ | ∃ j≤n, A*Real.log N < |ξ j|} =
      ⋃ j : Fin (n+1), {ξ : ℕ → ℝ | A*Real.log N < |ξ j|} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨fun ⟨j,hj,hv⟩ => ⟨⟨j,Nat.lt_succ_of_le hj⟩,hv⟩,
      fun ⟨j,hj⟩ => ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩⟩
  rw [hE]
  calc
    _ ≤ ∑ _j : Fin (n+1), C*(N^4)⁻¹ :=
      (measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun j _ => hp j))
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      change N*(C*(N^4)⁻¹)=C*(N^3)⁻¹
      field_simp [hN.ne']

end KacLimitSet2611
