import KacChapterSeven.GapBlockScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

structure MarginalBound (ν : Measure ℝ) (B : ℝ) : Prop where
  large : 1 ≤ B
  bound : LocalLaplace ν B
  mean : (∫ x : ℝ, x ∂ν) = 0
  second : (∫ x : ℝ, x^2 ∂ν) = 1
  finite : Integrable (fun x : ℝ => |x|^3) ν
  thirdMoment : third ν + third (gaussianReal 0 1) ≤ B

theorem LocalLaplace.mono {ν : Measure ℝ} {A B : ℝ} (h : LocalLaplace ν A) (ha : A ≤ B) :
    LocalLaplace ν B := fun t ht => h t ((mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ht)

theorem marginal_control (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℝ),
      MarginalBound ν B →
      ∃ Q, CoupledToGaussian ν Q ∧ Q.real
        (controlFailure n (B*logHorizon n ^ gapPower P) ((logHorizon n ^ P)⁻¹)) ≤
          6*((n:ℝ)+2)^(-6:ℝ) := by
  obtain ⟨A,hA,h⟩ := variable_laplace_mgf
  filter_upwards [(probe_growth P).eventually h,logSlope hA P,
    horizon_growth.eventually (eventually_ge_atTop 1024)] with n hn hs ht
  intro ν _ B hν
  let T := logHorizon n
  have hT : 1 ≤ T := by change 1 ≤ logHorizon n; linarith
  obtain ⟨hd,hb,hc,_⟩ := gap_block_bounds hν.large hT (probe P)
  have ht' : Integrable (fun x : ℝ => |x| ^ (2 + (1:ℝ))) ν := by
    rw [show (2+(1:ℝ))=↑(3:ℕ) by norm_num]
    simpa only [Real.rpow_natCast] using hν.finite
  have hg := hn ν B hν.bound ht' hν.mean hν.second _ hd hb (by
    simp only [show (2+(1:ℝ))=↑(3:ℕ) by norm_num,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right hν.thirdMoment (by positivity)).trans hc)
  obtain ⟨Q,hQ,hc'⟩ := laplace_interval_coupling hd
    (show 0 < logVariance A P n by unfold logVariance; positivity) (hν.bound.mono hb) hg
  letI := hQ.1
  refine ⟨Q,hQ,le_trans ?_ (hc' n hT (hs.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hT))))⟩
  refine measureReal_mono ?_
  intro z hz hv
  apply hz
  intro i j hi hj
  exact (hv i j hi hj).trans (add_le_add (gap_block_slack hν.large ht P)
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)))

end KacChapterSeven
