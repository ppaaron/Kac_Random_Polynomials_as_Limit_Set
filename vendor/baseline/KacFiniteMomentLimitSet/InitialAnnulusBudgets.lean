import KacFiniteMomentLimitSet.InitialWindowBudgets
import KacFiniteMomentLimitSet.SublinearDyadicDegree

set_option autoImplicit false

open Filter Finset Set
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def initialWindowRows (u₀ : ℕ) (T : ℝ) : Finset (Bool × ℕ) :=
  (Finset.univ : Finset Bool) ×ˢ Finset.Icc u₀ (shallowUpperDyadicIndex (3 * Real.log T))

theorem initialWindowRows_card_le (u₀ : ℕ) (T : ℝ) :
    ((initialWindowRows u₀ T).card : ℝ) ≤
      2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) := by
  have hSub : initialWindowRows u₀ T ⊆ (Finset.univ : Finset Bool) ×ˢ
      Finset.range (shallowUpperDyadicIndex (3 * Real.log T) + 1) := by
    intro s hs
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (by have h := (Finset.mem_Icc.mp (Finset.mem_product.mp hs).2).2; omega)⟩
  have hCard := Finset.card_le_card hSub
  have hCard' : (initialWindowRows u₀ T).card ≤
      2 * (shallowUpperDyadicIndex (3 * Real.log T) + 1) := by simpa using hCard
  exact_mod_cast hCard'

theorem initialWindowRows_scale {u₀ : ℕ} {T : ℝ} {s : Bool × ℕ}
    (hs : s ∈ initialWindowRows u₀ T) :
    u₀ ≤ s.2 ∧ s.2 ≤ shallowUpperDyadicIndex (3 * Real.log T) :=
  Finset.mem_Icc.mp (Finset.mem_product.mp hs).2

theorem exists_initial_annulus_scale {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ u₀ : ℕ, ∀ u ≥ u₀, 2 / (2 : ℝ) ^ u ≤ T₀ := by
  have hPow : Tendsto (fun u : ℕ => (2 : ℝ) ^ u) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp (hPow.eventually (eventually_ge_atTop (2 / T₀)))
  refine ⟨u₀, ?_⟩
  intro u hu
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ u)).mpr
  have h := (div_le_iff₀ hT₀).mp (hu₀ u hu)
  linarith only [h]

theorem eventually_initial_annulus_budgets {L₀ A ρ ε H δ : ℝ}
    (hL₀ : 1 ≤ L₀) (hA : 0 ≤ A) (hρ : 0 < ρ) (hε : 0 < ε)
    (hH : 512 ≤ H) (hδ : 0 < δ) (u₀ : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      16384 ≤ ρ * T ∧
      initialWindowJetBaseline T ≤ ⌈(ρ / 1024) * T / 8⌉₊ ∧
      H ≤ (initialWindowJetBaseline T : ℝ) ∧
      4 * initialWindowCut L₀ T + 4 ≤ Real.exp ((1 / 64 : ℝ) * (initialWindowJetBaseline T : ℝ)) ∧
      (initialWindowOutlierCap A T : ℝ) * Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) ≤
        ε * (initialWindowJetBaseline T : ℝ) ∧
      ((initialWindowRows u₀ T).card : ℝ) * (initialWindowJetBaseline T : ℝ) ≤ (ρ / 1024) * T / 8 ∧
      ((initialWindowRows u₀ T).card : ℝ) ≤ δ * T ∧
      Real.log 2 * (shallowUpperDyadicIndex (3 * Real.log T) : ℝ) ≤ T / 2 := by
  have hR := shallowUpperDyadicIndex_sublinear (fun T : ℝ => T) (fun T => 3 * Real.log T)
    tendsto_id ((eventually_ge_atTop (1 : ℝ)).mono
      (fun T hT => mul_nonneg (by norm_num) (Real.log_nonneg hT)))
    (by simpa only [mul_div_assoc, mul_zero, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.const_mul 3)
  have hHeight := eventually_sublinear_dyadic_height_budget (fun T : ℝ => T)
    (fun T => shallowUpperDyadicIndex (3 * Real.log T) + 1)
    (eventually_gt_atTop (0 : ℝ)) hR (by norm_num : (0 : ℝ) < 1)
  filter_upwards [(tendsto_id.const_mul_atTop hρ).eventually (eventually_ge_atTop (16384 : ℝ)),
    eventually_initialWindow_filter_admissible hA hρ hε (H := H),
    eventually_initialWindowCut_cap_bound hL₀,
    initialWindowJetBaseline_div_linear_tendsto.eventually
      (eventually_le_nhds (show (0 : ℝ) < (ρ / 1024) / 8 by positivity)),
    initialWindow_signed_baseline_sum_sublinear.eventually
      (eventually_le_nhds (lt_min (show (0 : ℝ) < (ρ / 1024) / 8 by positivity) hδ)),
    hHeight, eventually_gt_atTop (0 : ℝ)]
    with T hSize hFilter hCap hBase hSum hHeight hT
  have hb : 1 ≤ (initialWindowJetBaseline T : ℝ) := by linarith only [hFilter.1, hH]
  have hBase' : (initialWindowJetBaseline T : ℝ) ≤ (ρ / 1024) * T / 8 := by
    have h := (div_le_iff₀ hT).mp hBase
    nlinarith only [h]
  have hCard : ((initialWindowRows u₀ T).card : ℝ) * (initialWindowJetBaseline T : ℝ) ≤
      2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) * (initialWindowJetBaseline T : ℝ) :=
    mul_le_mul_of_nonneg_right (initialWindowRows_card_le u₀ T) (by positivity)
  have hSmall := (div_le_iff₀ hT).mp hSum
  have hSumRho : ((initialWindowRows u₀ T).card : ℝ) * (initialWindowJetBaseline T : ℝ) ≤
      (ρ / 1024) * T / 8 := by
    have hMin := mul_le_mul_of_nonneg_right (min_le_left ((ρ / 1024) / 8) δ) hT.le
    nlinarith only [hCard, hSmall, hMin]
  have hSumDelta : ((initialWindowRows u₀ T).card : ℝ) ≤ δ * T := by
    have hMin := mul_le_mul_of_nonneg_right (min_le_right ((ρ / 1024) / 8) δ) hT.le
    have hOne := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (initialWindowRows u₀ T).card)
    nlinarith only [hOne, hCard, hSmall, hMin]
  refine ⟨hSize, ?_, hFilter.1, hCap, hFilter.2, hSumRho, hSumDelta, ?_⟩
  · exact_mod_cast hBase'.trans (Nat.le_ceil ((ρ / 1024) * T / 8))
  · have hLog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hIndex : (shallowUpperDyadicIndex (3 * Real.log T) : ℝ) ≤
        ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact (mul_le_mul_of_nonneg_left hIndex hLog).trans hHeight.2

end KacFiniteMomentLimitSet
