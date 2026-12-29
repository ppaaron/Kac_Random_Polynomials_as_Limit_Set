import KacLimitSet2611.KacWeakSignedCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem eventually_power_bound_below_sqrt
    {C η u : ℝ} (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n,
      C * ((j : ℝ) + 1) ^ (1 / 2 - η) < u * Real.sqrt (n : ℝ) := by
  let a := 1 / 2 - η
  have ha : 0 ≤ a := sub_nonneg.mpr hη₁
  have ha₁ : a ≤ 1 := by dsimp only [a]; linarith only [hη]
  have hGrow := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow.eventually (eventually_gt_atTop (2 * C / u))]
    with n hn hLarge j hj
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hArg : (j : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have hj' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hj', hn']
  have hPow : ((j : ℝ) + 1) ^ a ≤ 2 * (n : ℝ) ^ a := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ a := Real.rpow_le_rpow (by positivity) hArg ha
      _ = (2 : ℝ) ^ a * (n : ℝ) ^ a := Real.mul_rpow (by norm_num) hnpos.le
      _ ≤ _ := by
        have hTwo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha₁
        rw [Real.rpow_one] at hTwo
        exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hnpos.le a)
  have hCoef : 2 * C < u * (n : ℝ) ^ η := by
    have hh := (div_lt_iff₀ hu).mp hLarge
    have hh' : 2 * C < (n : ℝ) ^ η * u := hh
    linarith only [hh']
  calc
    _ ≤ C * (2 * (n : ℝ) ^ a) := mul_le_mul_of_nonneg_left hPow hC.le
    _ = (2 * C) * (n : ℝ) ^ a := by ring
    _ < (u * (n : ℝ) ^ η) * (n : ℝ) ^ a := mul_lt_mul_of_pos_right hCoef (Real.rpow_pos_of_pos hnpos a)
    _ = u * Real.sqrt (n : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, show η + a = 1 / 2 by dsimp only [a]; ring,
        Real.sqrt_eq_rpow]

theorem measureReal_tendsto_zero_of_ae_eventually_notMem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hAE : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n => (E n).indicator (fun _ => (1 : ℝ))) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ (fun ω => by by_cases hω : ω ∈ E n <;> simp [hω])) (by
      filter_upwards [hAE] with ω hω
      have heq : (fun n => (E n).indicator (fun _ => (1 : ℝ)) ω) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
        filter_upwards [hω] with n hn
        exact Set.indicator_of_notMem hn _
      exact (tendsto_congr' heq).mpr tendsto_const_nhds)
  simpa only [integral_indicator (hE _), setIntegral_const, smul_eq_mul, mul_one, integral_zero] using ht

theorem power_prefix_coupling_small_failure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X G : Ω → ℕ → ℝ) (hX : Measurable X) (hG : Measurable G)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hApprox : ∀ᵐ ω ∂P, ∃ C > (0 : ℝ), ∀ j : ℕ, ∀ σ : ℝ, |σ| = 1 →
      |kacSignedPrefixDifference (X ω) (G ω) σ j| ≤ C * ((j : ℝ) + 1) ^ (1 / 2 - η))
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => P.real {ω | ∃ j ≤ n, ∃ σ : Bool,
      u * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference (X ω) (G ω) (β σ) j|}) atTop (𝓝 0) := by
  let E (n : ℕ) := {ω | ∃ j ≤ n, ∃ σ : Bool,
    u * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference (X ω) (G ω) (β σ) j|}
  have hMeas (n : ℕ) : MeasurableSet (E n) := by
    have hPref (j : ℕ) (σ : Bool) : Measurable (fun ω => kacSignedPrefixDifference (X ω) (G ω) (β σ) j) := by
      exact Finset.measurable_sum _ (fun i _ =>
        (((measurable_pi_apply i).comp hX).sub ((measurable_pi_apply i).comp hG)).const_mul _)
    have heq : E n = ⋃ j : Fin (n + 1), ⋃ σ : Bool,
        {ω | u * Real.sqrt (n : ℝ) ≤ |kacSignedPrefixDifference (X ω) (G ω) (β σ) j.val|} := by
      ext ω
      constructor
      · rintro ⟨j, hj, σ, h⟩
        exact Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, Set.mem_iUnion.mpr ⟨σ, h⟩⟩
      · intro h
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hj
        exact ⟨j.val, by omega, σ, hσ⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun σ =>
      measurableSet_le measurable_const (hPref j.val σ).abs))
  apply measureReal_tendsto_zero_of_ae_eventually_notMem hMeas
  filter_upwards [hApprox] with ω hω
  obtain ⟨C, hC, hBound⟩ := hω
  filter_upwards [eventually_power_bound_below_sqrt hC hη hη₁ hu] with n hn
  rintro ⟨j, hj, σ, hLarge⟩
  exact (not_lt_of_ge hLarge) ((hBound j (β σ) (hβ σ)).trans_lt (hn j hj))

end KacSecondMomentLimitSet
