import KacLimitSet2611.ZeroGrid

/-! A uniform one-point small-ball estimate excludes double zeros of a C²
random function. The proof bounds the outer measure before using any
measurability of the event that a double zero exists. -/

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem measure_bounded_double_zero_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → ℝ) (a C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hsmooth : ∀ ω, ContDiff ℝ 2 (fun u => X u ω))
    (hsmall : ∀ u ∈ Icc a (a + 1), ∀ ε : ℝ, 0 ≤ ε →
      μ {ω | ‖X u ω‖ ≤ ε} ≤ ENNReal.ofReal (C * ε)) :
    μ {ω | (∀ u ∈ Icc a (a + 1), ‖deriv (deriv (fun t => X t ω)) u‖ ≤ B) ∧
      ∃ u ∈ Icc a (a + 1), X u ω = 0 ∧ deriv (fun t => X t ω) u = 0} = 0 := by
  let E : Set Ω := {ω | (∀ u ∈ Icc a (a + 1), ‖deriv (deriv (fun t => X t ω)) u‖ ≤ B) ∧
    ∃ u ∈ Icc a (a + 1), X u ω = 0 ∧ deriv (fun t => X t ω) u = 0}
  change μ E = 0
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((2 * C * B) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C * B)
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply le_antisymm _ (zero_le _)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro n
  let d : ℝ := (n : ℝ) + 1
  let ε := B * (1 / d) ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hε : 0 ≤ ε := mul_nonneg hB (sq_nonneg _)
  let S := fun j : Fin (n + 2) => {ω | ‖X (unitGridPoint a n j) ω‖ ≤ ε}
  have hsub : E ⊆ ⋃ j, S j := by
    rintro ω ⟨hb, u, hu, hz, hdz⟩
    obtain ⟨j,hj⟩ := exists_unitGridPoint_near a n hu
    refine mem_iUnion.mpr ⟨j,?_⟩
    have ht := norm_le_sq_of_double_zero (hsmooth ω) hu (unitGridPoint_mem a n j) hB hb hz hdz
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj 2) hB)
  calc
    μ E ≤ μ (⋃ j, S j) := measure_mono hsub
    _ ≤ ∑ j, μ (S j) := measure_iUnion_fintype_le μ S
    _ ≤ ∑ _j : Fin (n + 2), ENNReal.ofReal (C * ε) :=
      sum_le_sum (fun j _ => hsmall _ (unitGridPoint_mem a n j) ε hε)
    _ ≤ ENNReal.ofReal ((2 * C * B) * (1 / d)) := by
      rw [sum_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      apply ENNReal.ofReal_le_ofReal
      rw [nsmul_eq_mul]
      push_cast
      have hn : (n : ℝ) + 2 ≤ 2 * d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ ≤ (2 * d) * (C * ε) := mul_le_mul_of_nonneg_right hn (mul_nonneg hC hε)
        _ = _ := by
          dsimp [ε]
          field_simp [hd.ne']

theorem ae_no_double_zero_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → ℝ) (a C : ℝ) (hC : 0 ≤ C)
    (hsmooth : ∀ ω, ContDiff ℝ 2 (fun u => X u ω))
    (hsmall : ∀ u ∈ Icc a (a + 1), ∀ ε : ℝ, 0 ≤ ε →
      μ {ω | ‖X u ω‖ ≤ ε} ≤ ENNReal.ofReal (C * ε)) :
    ∀ᵐ ω ∂μ, ∀ u ∈ Icc a (a + 1), X u ω = 0 → deriv (fun t => X t ω) u ≠ 0 := by
  rw [ae_iff]
  push Not
  let E : ℕ → Set Ω := fun B =>
    {ω | (∀ u ∈ Icc a (a + 1), ‖deriv (deriv (fun t => X t ω)) u‖ ≤ B) ∧
      ∃ u ∈ Icc a (a + 1), X u ω = 0 ∧ deriv (fun t => X t ω) u = 0}
  have he : μ (⋃ B, E B) = 0 := measure_iUnion_null_iff.mpr (fun B =>
    measure_bounded_double_zero_unitInterval μ X a C B hC (Nat.cast_nonneg _) hsmooth hsmall)
  refine measure_mono_null (fun ω hw => ?_) he
  have hd : ContDiff ℝ 1 (deriv (fun u => X u ω)) := (hsmooth ω).deriv' (n := 1)
  have hc : Continuous (fun u => ‖deriv (deriv (fun t => X t ω)) u‖) :=
    (hd.deriv' (n := 0)).continuous.norm
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : a ≤ a + 1)) hc.continuousOn
  obtain ⟨B,hB⟩ := exists_nat_gt ‖deriv (deriv (fun t => X t ω)) u‖
  exact mem_iUnion.mpr ⟨B, fun t ht => (hmax ht).trans hB.le, hw⟩

theorem ae_no_double_zero_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hsmooth : ∀ ω, ContDiff ℝ 2 (fun u => X u ω))
    (hsmall : ∀ u ε : ℝ, 0 ≤ ε → μ {ω | ‖X u ω‖ ≤ ε} ≤ ENNReal.ofReal (C * ε)) :
    ∀ᵐ ω ∂μ, ∀ u : ℝ, X u ω = 0 → deriv (fun t => X t ω) u ≠ 0 := by
  have h := ae_all_iff.mpr (fun k : ℤ =>
    ae_no_double_zero_unitInterval μ X k C hC hsmooth (fun u _ => hsmall u))
  filter_upwards [h] with ω hω
  intro u
  exact hω ⌊u⌋ u ⟨Int.floor_le u,(Int.lt_floor_add_one u).le⟩

end KacLimitSet2611
