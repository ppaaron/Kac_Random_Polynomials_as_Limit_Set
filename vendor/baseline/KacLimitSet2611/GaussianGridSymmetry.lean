import KacLimitSet2611.GaussianGridWienerHopfApproximation

/-! On a uniform grid the averaged scalar kernel is symmetric, with
nonnegative entries and column and row masses at most one. -/
open Matrix MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem gaussianDiscreteWienerHopfMatrix_uniform_apply (L : ℝ) (m : ℕ)
    (i j : Fin (m+1)) :
    let x := gaussianUniformNodes L m
    let δ := gaussianGridStep 0 L m
    gaussianDiscreteWienerHopfMatrix x i j =
      (1/2)*(∫ t in (x i.castSucc-x j.castSucc-δ)..(x i.castSucc-x j.castSucc+δ), whDensity t) := by
  dsimp only
  let x := gaussianUniformNodes L m
  let δ := gaussianGridStep 0 L m
  let a := x i.castSucc-x j.castSucc
  have hi : x i.succ = x i.castSucc+δ := by
    have h := gaussianUniformNodes_succ_sub L m i
    change x i.succ-x i.castSucc = δ at h
    linarith
  have hj : x j.succ = x j.castSucc+δ := by
    have h := gaussianUniformNodes_succ_sub L m j
    change x j.succ-x j.castSucc = δ at h
    linarith
  rw [gaussianDiscreteWienerHopfMatrix_apply, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_sub_right]
  change 1/2*((∫ t in (x i.castSucc-x j.castSucc)..(x i.succ-x j.castSucc), whDensity t)+
      ∫ t in (x i.castSucc-x j.succ)..(x i.succ-x j.succ), whDensity t) =
    1/2*(∫ t in (a-δ)..(a+δ), whDensity t)
  rw [hi,hj]
  rw [show x i.castSucc+δ-x j.castSucc = a+δ by dsimp only [a]; ring,
    show x i.castSucc-(x j.castSucc+δ) = a-δ by dsimp only [a]; ring,
    show x i.castSucc+δ-(x j.castSucc+δ) = a by dsimp only [a]; ring]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
    (continuous_whDensity.intervalIntegrable _ _) (continuous_whDensity.intervalIntegrable _ _)]

theorem gaussianDiscreteWienerHopfMatrix_uniform_symmetric (L : ℝ) (m : ℕ) :
    (gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m)).IsSymm := by
  ext i j
  change gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) j i =
    gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) i j
  rw [gaussianDiscreteWienerHopfMatrix_uniform_apply, gaussianDiscreteWienerHopfMatrix_uniform_apply]
  congr 1
  let x := gaussianUniformNodes L m
  let δ := gaussianGridStep 0 L m
  let a := x j.castSucc-x i.castSucc
  have h := intervalIntegral.integral_comp_neg
    (a := a-δ) (b := a+δ) whDensity
  simp only [whDensity_even] at h
  convert h using 2 <;> dsimp only [a] <;> ring

theorem gaussianDiscreteWienerHopfMatrix_uniform_nonneg {L : ℝ} (hL : 0 ≤ L)
    (m : ℕ) (i j : Fin (m+1)) :
    0 ≤ gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) i j := by
  rw [gaussianDiscreteWienerHopfMatrix_uniform_apply]
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg _ (fun _ _ => (whDensity_pos _).le)
  have hδ : 0 ≤ gaussianGridStep 0 L m := by
    rw [gaussianGridStep, sub_zero]
    exact div_nonneg hL (by positivity)
  linarith

theorem gaussianDiscreteWienerHopfMatrix_uniform_column_le_one {L : ℝ} (hL : 0 ≤ L)
    (m : ℕ) (j : Fin (m+1)) :
    (∑ i, gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) i j) ≤ 1 := by
  let x := gaussianUniformNodes L m
  have ht (y : ℝ) : (∑ i : Fin (m+1), ∫ t in x i.castSucc..x i.succ, whDensity (t-y)) ≤ 1 := by
    let f (i : ℕ) := ∫ t in (gaussianGridPoint 0 L m i)..
      (gaussianGridPoint 0 L m (i+1)), whDensity (t-y)
    change (∑ i : Fin (m+1), f i.val) ≤ 1
    rw [Fin.sum_univ_eq_sum_range]
    change (∑ i ∈ Finset.range (m+1), ∫ t in (gaussianGridPoint 0 L m i)..
      (gaussianGridPoint 0 L m (i+1)), whDensity (t-y)) ≤ 1
    have hint (i : ℕ) (_ : i < m+1) :
        IntervalIntegrable (fun t => whDensity (t-y)) volume
          (gaussianGridPoint 0 L m i) (gaussianGridPoint 0 L m (i+1)) :=
      (continuous_whDensity.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, gaussianGridPoint_zero,
      gaussianGridPoint_last, intervalIntegral.integral_of_le hL]
    simpa only [← whDensity_sub_comm y] using whDensity_row_mass_le_one y (Ioc 0 L)
  simp_rw [gaussianDiscreteWienerHopfMatrix_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [ht (x j.castSucc),ht (x j.succ)]

theorem gaussianDiscreteWienerHopfMatrix_uniform_row_le_one {L : ℝ} (hL : 0 ≤ L)
    (m : ℕ) (i : Fin (m+1)) :
    (∑ j, gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) i j) ≤ 1 := by
  have h := gaussianDiscreteWienerHopfMatrix_uniform_symmetric L m
  calc
    _ = ∑ j, gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes L m) j i :=
      Finset.sum_congr rfl (fun j _ => (congrFun (congrFun h i) j).symm)
    _ ≤ _ := gaussianDiscreteWienerHopfMatrix_uniform_column_le_one hL m i

end KacLimitSet2611
