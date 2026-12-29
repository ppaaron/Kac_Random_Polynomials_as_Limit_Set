import KacLimitSet2611.GaussianCenteredPartition
import KacLimitSet2611.GaussianBlockPressure
import KacLimitSet2611.GaussianPositivePressure

/-! A tilt on the whole interval can be increased or decreased on a
rational centered subinterval while both segment weights are nonnegative. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianCenteredTiltedCount (L u s t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  s*gaussianCenteredZeroCount L ω+t*gaussianCenteredZeroCount (u*L) ω

theorem gaussianCenteredTiltedCount_mgf_eq_partition {L : ℝ} (hL : 0 < L)
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) (s t : ℝ) :
    let θ (b : Fin (2*m)) := if centeredPartitionCore m j b then s+t else s
    mgf (gaussianCenteredTiltedCount L ((j:ℝ)/m) s t) gaussianCoefficientMeasure 1 =
      mgf (gaussianBlockWeightedCount L (2*m) θ) gaussianCoefficientMeasure 1 := by
  dsimp only
  let θ (b : Fin (2*m)) := if centeredPartitionCore m j b then s+t else s
  let p := centeredPartitionPoint L (2*m)
  let a (b : Fin (2*m)) := blockGridStart L (2*m) b
  let z (b : Fin (2*m)) := a b+L/(2*m:ℕ)
  let y (ω : ℕ → ℝ) (b : Fin (2*m)) : ℝ :=
    gaussianIntervalZeroCount (p b.val) (p (b.val+1)) ω
  have hlt (b : Fin (2*m)) : a b < z b :=
    lt_add_of_pos_right _ (div_pos hL (Nat.cast_pos.mpr (by omega : 0 < 2*m)))
  have hI := integral_exp_gaussianWeightedCount_translate a z θ hlt (-(L/2))
  have hy₁ (b : Fin (2*m)) : a b+ -(L/2)=p b.val := (centeredPartitionPoint_shift _ _ _).symm
  have hy₂ (b : Fin (2*m)) : z b+ -(L/2)=p (b.val+1) :=
    (centeredPartitionPoint_succ_shift _ _ _).symm
  simp only [hy₁,hy₂] at hI
  simp only [mgf,one_mul]
  change _ = ∫ ω, Real.exp (∑ b, θ b*(gaussianIntervalZeroCount (a b) (z b) ω:ℝ))
    ∂gaussianCoefficientMeasure
  rw [←hI]
  apply integral_congr_ae
  filter_upwards [gaussian_centered_core_ae hL hm hj,gaussian_centered_whole_ae hL hm] with ω hu hω
  change Real.exp (s*gaussianCenteredZeroCount L ω+t*gaussianCenteredZeroCount ((j:ℝ)/m*L) ω) =
    Real.exp (∑ b, θ b*y ω b)
  change (∑ b, if centeredPartitionCore m j b then y ω b else 0) = _ at hu
  change (∑ b, y ω b) = _ at hω
  rw [←hu,←hω,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : centeredPartitionCore m j b <;> simp [θ,hb,add_mul]

theorem centeredPartition_pressure_average {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) (s t : ℝ) :
    let θ (b : Fin (2*m)) := if centeredPartitionCore m j b then s+t else s
    (∑ b, kacPressure (θ b))/(2*m:ℕ) =
      kacPressure s+((j:ℝ)/m)*(kacPressure (s+t)-kacPressure s) := by
  dsimp only
  let D := kacPressure (s+t)-kacPressure s
  have he (b : Fin (2*m)) :
      kacPressure (if centeredPartitionCore m j b then s+t else s) =
        kacPressure s+(if centeredPartitionCore m j b then D else 0) := by
    by_cases hb : centeredPartitionCore m j b <;> simp [hb,D]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hj' : m-j+2*j=m+j := by omega
  simp only [centeredPartitionCore,←hj']
  rw [sum_fin_ite_between_eq_sum_range (show m-j+2*j≤2*m by omega) (fun _ => D)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hm₀ : (m:ℝ)≠0 := (Nat.cast_pos.mpr hm).ne'
  change (2*(m:ℝ)*kacPressure s+2*(j:ℝ)*D)/(2*(m:ℝ)) =
    kacPressure s+((j:ℝ)/m)*D
  field_simp [hm₀]

theorem eventually_gaussianCenteredTiltedCount_cgf_div_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    {s t : ℝ} (hs : 0 ≤ s) (hst : 0 ≤ s+t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      cgf (gaussianCenteredTiltedCount L ((j:ℝ)/m) s t) gaussianCoefficientMeasure 1/L ≤
        kacPressure s+((j:ℝ)/m)*(kacPressure (s+t)-kacPressure s)+ε := by
  let θ (b : Fin (2*m)) := if centeredPartitionCore m j b then s+t else s
  have hθ (b : Fin (2*m)) : 0 ≤ θ b := by unfold θ; split <;> assumption
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gaussianBlockWeightedCount_cgf_div_le (by omega : 0 < 2*m) θ hθ hε] with L hL h
  unfold cgf at h ⊢
  rw [gaussianCenteredTiltedCount_mgf_eq_partition hL hm hj,←centeredPartition_pressure_average hm hj s t]
  exact h

theorem tendsto_gaussianCenteredZeroCount_cgf_positive (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun L : ℝ => cgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s/L)
      atTop (𝓝 (kacPressure s)) := by
  apply (tendsto_gaussianZeroCount_cgf_positive s hs).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [cgf,cgf,gaussianCenteredZeroCount_mgf_eq hL]

end KacLimitSet2611
