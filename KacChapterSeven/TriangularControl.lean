import KacChapterSeven.OrdinaryControl

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def basePower (P : ℕ) := 11+8*probe P

/-- Ordinary (unsigned) approximation, with simultaneous bounds on all subintervals.
The threshold is chosen before the coefficient law. -/
theorem triangular_control (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      BoundedUnit (logHorizon n) ν →
      ∃ Q, CoupledToGaussian ν Q ∧
        Q.real (controlFailure n (logHorizon n ^ basePower P) ((logHorizon n ^ P)⁻¹)) ≤
          pathLoss n := by
  obtain ⟨A,hA,h⟩ := variable_bounded_mgf
  filter_upwards [(probe_growth P).eventually h,logSlope hA P,logOffset hA P,
    horizon_growth.eventually (eventually_ge_atTop 2),
    horizon_growth.eventually (eventually_ge_atTop (third (gaussianReal 0 1)))] with n hn hs ho ht hv
  intro ν _ hν
  let T := logHorizon n
  have hd := polyBlock_size ht (probe P)
  have hT : 2 ≤ T := ht
  have hh : third (gaussianReal 0 1) ≤ T^2 := hv.trans (by
    change T ≤ _
    nlinarith)
  obtain ⟨hi,hb⟩ := bounded_third hν
  have ht' : Integrable (fun x : ℝ => |x| ^ (2 + (1:ℝ))) ν := by
    rw [show (2+(1:ℝ))=↑(3:ℕ) by norm_num]
    simpa only [Real.rpow_natCast] using hi
  have hh' := hn ν _ hν.1 ht' hν.2.1 hν.2.2 _ hd.1 hd.2.1 (by
    simp only [show (2+(1:ℝ))=↑(3:ℕ) by norm_num,Real.rpow_natCast]
    exact polyBlock_scale ht (probe P) (by
      change third ν + third (gaussianReal 0 1) ≤ _
      linarith only [hb,hh]))
  obtain ⟨Q,hQ,hc⟩ := fixed_interval_coupling hd.1
    (show 0 < logVariance A P n by unfold logVariance; positivity) hh'
  refine ⟨Q,hQ,remove_cap hν hQ ho hs (hc _ ?_ n)⟩
  have := horizon_pos n
  positivity

end KacChapterSeven
