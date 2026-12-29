import KacChapterSeven.GaussianPair

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem margin_zero (x y : ℝ) : margin 0 x y ↔ x*y < 0 := by
  refine ⟨And.left,fun h => ⟨h, abs_pos.mpr ?_,abs_pos.mpr ?_⟩⟩
  · exact fun he => by simp [he] at h
  · exact fun he => by simp [he] at h

theorem grid_mean (m : ℕ) :
    (∫ w, (gaussianGridSignCount 0 1 m w:ℝ) ∂gaussianCoefficientMeasure) =
      ((m:ℝ)+1) * (pairLaw (gaussianGridStep 0 1 m)).real (pairOpen 0) := by
  classical
  let h := gaussianGridStep 0 1 m
  let u := gaussianGridPoint 0 1 m
  let A (j : ℕ) := gaussianPair (u j) h ⁻¹' pairOpen 0
  have hm (j : ℕ) : MeasurableSet (A j) :=
    (isOpen_pairOpen _).measurableSet.preimage (gaussianPair_meas _ _)
  have he (w : ℕ → ℝ) : (gaussianGridSignCount 0 1 m w:ℝ) =
      ∑ j ∈ Finset.range (m+1), (A j).indicator (fun _ => (1:ℝ)) w := by
    rw [gaussianGridSignCount,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : w ∈ A j ↔ gaussianRegularProcess (u j) w * gaussianRegularProcess (u (j+1)) w < 0 := by
      change margin 0 (gaussianRegularProcess (u j) w) (gaussianRegularProcess (u j+h) w) ↔ _
      rw [margin_zero,show u j+h = u (j+1) by
        have := gaussianGridPoint_succ_sub 0 1 m j
        unfold u h; linarith]
    unfold u at hj
    simp [Set.indicator,hj]
  have hi (j : ℕ) := (integrable_const (μ := gaussianCoefficientMeasure) (1:ℝ)).indicator (hm j)
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => hi j)]
  have hval (j : ℕ) : (∫ w, (A j).indicator (fun _ => (1:ℝ)) w ∂gaussianCoefficientMeasure) =
      (pairLaw h).real (pairOpen 0) := by
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul,mul_one,
      ← pair_translate (u j),Measure.real,Measure.real,Measure.map_apply (gaussianPair_meas _ _)
        (isOpen_pairOpen _).measurableSet]
  simp_rw [hval]
  simp [h]

theorem grid_limit :
    Tendsto (fun m : ℕ => ((m:ℝ)+1) * (pairLaw (gaussianGridStep 0 1 m)).real (pairOpen 0))
      (atTop : Filter ℕ) (𝓝 (1/π)) := by
  simp_rw [← grid_mean]
  have he := integral_gaussianZeroCount_eq_length_div_pi (show (0:ℝ)<1 by norm_num)
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (gaussianZeroCount 1)
  · exact fun m => ((Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp
      (measurable_gaussianGridSignCount 0 1 m)).aestronglyMeasurable
  · by_contra h
    rw [integral_undef h] at he
    exact (by positivity : (0:ℝ) < 1/π).ne he
  · intro n
    filter_upwards [gaussianGridSignCount_le_zeroCount_ae (a:=0) (b:=1) zero_le_one] with w hw
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hw n)
  · filter_upwards [gaussianGridSignCount_eventually_eq_ae (a:=0) (b:=1) zero_lt_one] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    rw [hn]; rfl

end KacChapterSeven
