import KacFiniteMomentLimitSet.ExponentialBlockTailRate

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem uniform_geometric_block_tail_rate
    {M a c b p₀ γ β A : ℝ} (hM : 1 ≤ M)
    (hc : 0 < c) (hb : 0 < b) (hp : 0 < p₀)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hGap : γ + β < a)
    (hDecay : 2 * b < c) (hA : 0 < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (h d K : ℝ), H ≤ h → 0 ≤ d → 0 < K → K ≤ Real.exp (β * h) →
      let p := p₀ * Real.exp (-b * d)
      M * Real.exp (-(p * Real.exp (-γ * h) /
        (4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d))))) ≤
          Real.exp (-(A * ((h + 1 + d) / p))) := by
  obtain ⟨H, hH, hRate⟩ := eventually_geometric_block_tail_rate
    (K := 1) (a := a - β) (c := c) (b := b) (γ := γ)
    (by norm_num) hM (by linarith only [hGap, hγ]) hc hb hp
    (by linarith only [hGap]) hDecay hA
  refine ⟨H, hH, ?_⟩
  intro h d K hh hd hK hCap
  dsimp only
  have hNonneg : 0 ≤ h + 1 := by linarith only [hH, hh]
  have hKernel : K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d) ≤
      (h + 1) * Real.exp (-(a - β) * h) * Real.exp (-c * d) := by
    calc
      _ ≤ Real.exp (β * h) * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d) := by
        gcongr
      _ = _ := by
        rw [show Real.exp (β * h) * (h + 1) * Real.exp (-a * h) =
          (h + 1) * (Real.exp (β * h) * Real.exp (-a * h)) by ring,
          ← Real.exp_add, show β * h + -a * h = -(a - β) * h by ring]
  have hRatio := div_le_div_of_nonneg_left
    (show 0 ≤ p₀ * Real.exp (-b * d) * Real.exp (-γ * h) by positivity)
    (show 0 < 4 * (K * (h + 1) * Real.exp (-a * h) * Real.exp (-c * d)) by
      have : 0 < h + 1 := by linarith only [hH, hh]
      positivity)
    (mul_le_mul_of_nonneg_left hKernel (by norm_num : (0 : ℝ) ≤ 4))
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hRatio)
  have hMult := mul_le_mul_of_nonneg_left hExp (show 0 ≤ M by linarith only [hM])
  exact hMult.trans (by simpa only [one_mul] using hRate h d hh hd)

end KacFiniteMomentLimitSet
