import KacFiniteMomentLimitSet.DyadicShallowWindowCover
import KacFiniteMomentLimitSet.SparseLogCoordinate

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def shallowUpperDyadicIndex (s : ℝ) : ℕ := ⌈2 * s / Real.log 2⌉₊

theorem shallowUpperDyadicIndex_log_lower (s : ℝ) :
    2 * s ≤ Real.log 2 * (shallowUpperDyadicIndex s : ℝ) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ hLog).mp (Nat.le_ceil (2 * s / Real.log 2))
  simpa only [shallowUpperDyadicIndex, mul_comm] using h

theorem inverse_dyadic_power_le_exp {R : ℕ} {s : ℝ}
    (hR : 2 * s ≤ Real.log 2 * (R : ℝ)) :
    1 / (2 : ℝ) ^ R ≤ Real.exp (-2 * s) := by
  have hEq : 1 / (2 : ℝ) ^ R = Real.exp (-(Real.log 2 * (R : ℝ))) := by
    rw [Real.exp_neg, mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [one_div]
  rw [hEq]
  exact Real.exp_le_exp.mpr (by linarith only [hR])

theorem tanh_window_subset_shallow_log_window {a b T : ℝ} {R : ℕ}
    (ha : 1 ≤ a) (hA : 4 * Real.exp (-2 * a) ≤ 1 / T ^ 4)
    (hR : 2 * b ≤ Real.log 2 * (R : ℝ)) :
    Icc (Real.tanh a) (Real.tanh b) ⊆
      (fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ R) (1 / T ^ 4) := by
  intro y hy
  have hab : a ≤ b := KacLimitSet2611.real_tanh_strictMono.le_iff_le.mp (hy.1.trans hy.2)
  have hB := sparseLogCoordinate_scale_bounds (ha.trans hab)
  have hA' := sparseLogCoordinate_scale_bounds ha
  have haPos := tanh_positive_of_positive (zero_lt_one.trans_le ha)
  have hyPos : 0 < y := haPos.trans_le hy.1
  have hLogA := Real.log_le_log haPos hy.1
  have hLogB := Real.log_le_log hyPos hy.2
  have hLo : 1 / (2 : ℝ) ^ R ≤ -Real.log y := by
    have h := inverse_dyadic_power_le_exp hR
    dsimp only [sparseLogCoordinate] at hB
    linarith only [h, hB.1, hLogB]
  have hHi : -Real.log y ≤ 1 / T ^ 4 := by
    dsimp only [sparseLogCoordinate] at hA'
    linarith only [hLogA, hA'.2.1, hA]
  refine ⟨-Real.log y, ⟨hLo, hHi⟩, ?_⟩
  change Real.exp (- -Real.log y) = y
  rw [neg_neg, Real.exp_log hyPos]

theorem eventually_tanh_middle_start_geometry :
    ∀ᶠ T : ℝ in atTop, 1 ≤ 3 * Real.log T ∧
      4 * Real.exp (-2 * (3 * Real.log T)) ≤ 1 / T ^ 4 := by
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1))] with T hT
  have hTwo : 2 ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := by linarith only [hTwo]
  have hLog : 1 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos (1 : ℝ)) ((le_max_right _ _).trans hT)
    rwa [Real.log_exp] at h
  refine ⟨by linarith only [hLog], ?_⟩
  have hEq : -2 * (3 * Real.log T) = -Real.log (T ^ 6) := by rw [Real.log_pow]; ring
  rw [hEq, Real.exp_neg, Real.exp_log (pow_pos hTpos 6), ← one_div, mul_one_div]
  apply (div_le_div_iff₀ (pow_pos hTpos 6) (pow_pos hTpos 4)).mpr
  have hSquare : 4 ≤ T ^ 2 := by nlinarith only [hTwo]
  have h := mul_le_mul_of_nonneg_left hSquare (pow_nonneg hTpos.le 4)
  nlinarith only [h]

theorem shallowUpperDyadicIndex_sublinear
    {ι : Type*} {l : Filter ι} (T s : ι → ℝ)
    (hT : Tendsto T l atTop) (hs : ∀ᶠ i in l, 0 ≤ s i)
    (hRatio : Tendsto (fun i => s i / T i) l (𝓝 0)) :
    Tendsto (fun i => ((shallowUpperDyadicIndex (s i) + 1 : ℕ) : ℝ) / T i) l (𝓝 0) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRight : Tendsto (fun i => (2 / Real.log 2) * (s i / T i) + 2 / T i) l (𝓝 0) := by
    have h := (hRatio.const_mul (2 / Real.log 2)).add
      (tendsto_const_nhds.div_atTop hT : Tendsto (fun i => (2 : ℝ) / T i) l (𝓝 0))
    simpa only [mul_zero, zero_add] using h
  have hBounds : ∀ᶠ i in l, 0 ≤ ((shallowUpperDyadicIndex (s i) + 1 : ℕ) : ℝ) / T i ∧
      ((shallowUpperDyadicIndex (s i) + 1 : ℕ) : ℝ) / T i ≤
        (2 / Real.log 2) * (s i / T i) + 2 / T i := by
    filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ)), hs] with i hTi hsi
    refine ⟨div_nonneg (Nat.cast_nonneg _) hTi.le, ?_⟩
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ 2 * s i / Real.log 2 by positivity)
    have hCast : ((shallowUpperDyadicIndex (s i) + 1 : ℕ) : ℝ) ≤ 2 * s i / Real.log 2 + 2 := by
      dsimp only [shallowUpperDyadicIndex]
      push_cast
      linarith only [hCeil]
    exact (div_le_div_of_nonneg_right hCast hTi.le).trans_eq (by ring)
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hRight

end KacFiniteMomentLimitSet
