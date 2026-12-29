import KacFiniteMomentLimitSet.FrozenShallowData
import KacFiniteMomentLimitSet.BernoulliExponential
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def finiteOutlierMomentConstant (ν : Measure ℝ) (p : ℝ) : ℝ :=
  (∫ x : ℝ, |x| ^ p ∂ν) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-p / 2)

theorem finiteOutlierMomentConstant_nonnegative (ν : Measure ℝ) (p : ℝ) :
    0 ≤ finiteOutlierMomentConstant ν p :=
  mul_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) p))
    (tsum_nonneg (fun i => Real.rpow_nonneg (by positivity) _))

theorem outlier_coordinate_probability_sum_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p : ℝ} (hL : 0 < L) (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (N : ℕ) :
    (∑ i ∈ Finset.range N, (iidCoefficientMeasure ν).real {ξ | outlierThreshold L i < |ξ i|}) ≤
      finiteOutlierMomentConstant ν p / L ^ p := by
  have hSeries : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-p / 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith only [hp] : -p / 2 < -1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hMoment : 0 ≤ ∫ x : ℝ, |x| ^ p ∂ν := integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) p)
  have hOne (i : ℕ) : (iidCoefficientMeasure ν).real {ξ | outlierThreshold L i < |ξ i|} ≤
      ((∫ x : ℝ, |x| ^ p ∂ν) / L ^ p) * ((i : ℝ) + 1) ^ (-p / 2) := by
    have hMeas : MeasurableSet {x : ℝ | outlierThreshold L i < |x|} := measurableSet_lt measurable_const measurable_id.abs
    have hLaw := iidCoefficient_hasLaw ν i
    have hEq : (iidCoefficientMeasure ν).real {ξ | outlierThreshold L i < |ξ i|} =
        ν.real {x : ℝ | outlierThreshold L i < |x|} := by
      calc
        _ = ((iidCoefficientMeasure ν).map (fun ξ : ℕ → ℝ => ξ i)).real
            {x : ℝ | outlierThreshold L i < |x|} :=
          (map_measureReal_apply (measurable_pi_apply i : Measurable (fun ξ : ℕ → ℝ => ξ i)) hMeas).symm
        _ = _ := by rw [hLaw.map_eq]
    rw [hEq]
    refine (measure_abs_gt_le_power_moment (by linarith only [hp]) (outlierThreshold_pos hL i) hM).trans_eq ?_
    have hPower := outlier_budget_coefficient (p := p) (θ := 0) hL i
    simp only [zero_mul, Real.exp_zero, zero_sub] at hPower
    calc
      _ = (∫ x : ℝ, |x| ^ p ∂ν) * (1 / (outlierThreshold L i) ^ p) := by ring
      _ = _ := by rw [hPower]; ring
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((∫ x : ℝ, |x| ^ p ∂ν) / L ^ p) * ((i : ℝ) + 1) ^ (-p / 2) :=
      Finset.sum_le_sum (fun i _ => hOne i)
    _ = ((∫ x : ℝ, |x| ^ p ∂ν) / L ^ p) * ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-p / 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((∫ x : ℝ, |x| ^ p ∂ν) / L ^ p) * ∑' i : ℕ, ((i : ℝ) + 1) ^ (-p / 2) :=
      mul_le_mul_of_nonneg_left (hSeries.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by dsimp only [finiteOutlierMomentConstant]; ring

theorem finite_outlier_count_exponential_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p θ : ℝ} (hL : 0 < L) (hp : 2 < p) (hθ : 0 ≤ θ)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    Integrable (fun ξ => Real.exp (θ * ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ)))
      (iidCoefficientMeasure ν) ∧
    mgf (fun ξ => ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ)) (iidCoefficientMeasure ν) θ ≤
      Real.exp ((Real.exp θ - 1) * finiteOutlierMomentConstant ν p / L ^ p) := by
  classical
  let P := iidCoefficientMeasure ν
  let E (i : ℕ) := {ξ : ℕ → ℝ | outlierThreshold L i < |ξ i|}
  let e (i : ℕ) := {x : ℝ | outlierThreshold L i < |x|}
  have he (i : ℕ) : MeasurableSet (e i) := measurableSet_lt measurable_const measurable_id.abs
  have hE (i : ℕ) : MeasurableSet (E i) := measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hInd : iIndepFun (fun i => (E i).indicator (fun _ => (1 : ℝ))) P := by
    have h := (iidCoefficient_independent ν).comp (fun i => (e i).indicator (fun _ => (1 : ℝ)))
      (fun i => measurable_const.indicator (he i))
    convert h using 1
  have hCount (ξ : ℕ → ℝ) : ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (E i).indicator (fun _ => (1 : ℝ)) ξ := by
    simp only [finiteOutlierIndices, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
      Set.indicator_apply, Set.mem_setOf_eq, E] <;> push_cast <;> rfl
  have hBound := independent_event_count_exponential_bound E hE hInd (Finset.range (n + 1)) θ
  simp_rw [← hCount] at hBound
  refine ⟨hBound.1, hBound.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hPos : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  have h := mul_le_mul_of_nonneg_left (outlier_coordinate_probability_sum_le hL hp hM (n + 1)) hPos
  simpa only [mul_div_assoc, E, P] using h

theorem finite_outlier_count_logarithmic_chernoff
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p : ℝ} (hL : 1 ≤ L) (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) (v : ℝ) :
    (iidCoefficientMeasure ν).real {ξ | v ≤ ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ)} ≤
      Real.exp (finiteOutlierMomentConstant ν p - (p / 2) * v * Real.log L) := by
  let θ := (p / 2) * Real.log L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hθ : 0 ≤ θ := mul_nonneg (by linarith only [hp]) (Real.log_nonneg hL)
  have hMoment := finite_outlier_count_exponential_bound hLpos hp hθ hM n
  have hTail := measure_ge_le_exp_mul_mgf
    (X := fun ξ => ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ)) v hθ hMoment.1
  have hPower : Real.exp θ = L ^ (p / 2) := by rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  have hExp : Real.exp θ / L ^ p ≤ 1 := by
    rw [hPower]
    apply (div_le_one (Real.rpow_pos_of_pos hLpos p)).mpr
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hp])
  have hC := finiteOutlierMomentConstant_nonnegative ν p
  have hExponent : (Real.exp θ - 1) * finiteOutlierMomentConstant ν p / L ^ p ≤ finiteOutlierMomentConstant ν p := by
    have h := mul_le_mul_of_nonneg_right hExp hC
    have hNonneg : 0 ≤ finiteOutlierMomentConstant ν p / L ^ p := by positivity
    calc
      _ = (Real.exp θ / L ^ p) * finiteOutlierMomentConstant ν p - finiteOutlierMomentConstant ν p / L ^ p := by ring
      _ ≤ _ := by linarith only [h, hNonneg]
  calc
    _ ≤ Real.exp (-θ * v) * mgf (fun ξ => ((finiteOutlierIndices (outlierThreshold L) n ξ).card : ℝ))
        (iidCoefficientMeasure ν) θ := hTail
    _ ≤ Real.exp (-θ * v) * Real.exp ((Real.exp θ - 1) * finiteOutlierMomentConstant ν p / L ^ p) :=
      mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_pos _).le
    _ ≤ Real.exp (-θ * v) * Real.exp (finiteOutlierMomentConstant ν p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; dsimp only [θ]; congr 1; ring

end KacFiniteMomentLimitSet
