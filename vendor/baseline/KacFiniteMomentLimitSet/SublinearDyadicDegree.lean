import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_linear_cap_dyadic_degree_cut {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ (R u n : ℕ), Real.log 2 * (R : ℝ) ≤ T / 2 → u ≤ R →
      Real.exp T ≤ (n : ℝ) →
      ⌈16 * (2 : ℝ) ^ u * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
  obtain ⟨H, hH, hDom⟩ := exists_exp_dominates_shifted_power
    (show 0 ≤ 2 * ρ + 16 by positivity) (by norm_num : (0 : ℝ) < 1 / 2) 1
  filter_upwards [eventually_ge_atTop H] with T hT
  intro R u n hR hu hn
  have hTone : 1 ≤ T := hH.trans hT
  have hCap : 16 * (⌈ρ * T / 8⌉₊ : ℝ) ≤ Real.exp (T / 2) := by
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ ρ * T / 8 by positivity)
    have hLinear : 16 * (⌈ρ * T / 8⌉₊ : ℝ) ≤ (2 * ρ + 16) * (1 + T) ^ 1 := by
      have hρT := mul_nonneg hρ.le (show 0 ≤ T by linarith only [hTone])
      nlinarith only [hCeil, hTone, hρT, hρ.le]
    exact hLinear.trans (by simpa only [one_div_mul_eq_div] using hDom T hT)
  have hPow : (2 : ℝ) ^ u ≤ Real.exp (T / 2) := by
    have hUR := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hExp : (2 : ℝ) ^ u = Real.exp (Real.log 2 * (u : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hExp]
    exact Real.exp_le_exp.mpr (hUR.trans hR)
  have hProduct : 16 * (2 : ℝ) ^ u * (⌈ρ * T / 8⌉₊ : ℝ) ≤ Real.exp T := by
    calc
      _ = (2 : ℝ) ^ u * (16 * (⌈ρ * T / 8⌉₊ : ℝ)) := by ring
      _ ≤ Real.exp (T / 2) * Real.exp (T / 2) := mul_le_mul hPow hCap (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply Nat.ceil_le.mpr
  have hn' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact hProduct.trans (hn.trans hn')

theorem eventually_large_shallow_scale_geometry {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℕ, T ^ 3 ≤ (2 : ℝ) ^ u →
      1 ≤ u ∧ 2 / (2 : ℝ) ^ u ≤ T₀ := by
  filter_upwards [eventually_ge_atTop (max 2 (2 / T₀))] with T hT
  intro u hu
  have hTwo : 2 ≤ T := (le_max_left _ _).trans hT
  have hFrac : 2 / T₀ ≤ T := (le_max_right _ _).trans hT
  have hPow : 8 ≤ T ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwo 3
    norm_num at h
    exact h
  have hU : 1 ≤ u := by
    by_contra h
    have hz : u = 0 := by omega
    rw [hz, pow_zero] at hu
    linarith only [hPow, hu]
  have hSelf : T ≤ T ^ 3 := by nlinarith only [hTwo, sq_nonneg (T - 1)]
  have hLow : 2 ≤ T₀ * T := by
    have h := (div_le_iff₀ hT₀).mp hFrac
    linarith only [h]
  refine ⟨hU, (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ u)).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_left (hSelf.trans hu) hT₀.le
  linarith only [hLow, h]

theorem eventually_sublinear_dyadic_height_budget
    {ι : Type*} {l : Filter ι} (T : ι → ℝ) (R : ι → ℕ)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hR : Tendsto (fun i => (R i : ℝ) / T i) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (R i : ℝ) ≤ δ * T i ∧ Real.log 2 * (R i : ℝ) ≤ T i / 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hT, hR.eventually (eventually_le_nhds (lt_min hδ
    (by positivity : (0 : ℝ) < 1 / (2 * Real.log 2))))] with i hTi hRi
  have hδ' := (div_le_iff₀ hTi).mp (hRi.trans (min_le_left _ _))
  have hLog' := (div_le_iff₀ hTi).mp (hRi.trans (min_le_right _ _))
  refine ⟨hδ', ?_⟩
  have h := mul_le_mul_of_nonneg_left hLog' hLog.le
  have hEq : Real.log 2 * (1 / (2 * Real.log 2) * T i) = T i / 2 := by field_simp <;> ring
  rwa [hEq] at h

end KacFiniteMomentLimitSet
