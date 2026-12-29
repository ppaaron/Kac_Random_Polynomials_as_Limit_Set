import KacChapterSeven.CoreTolerance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem core_approximation (B : ℕ) :
    ∀ᶠ n in atTop, ∀ g : Path, RootPrefix n (alternatingKacCoefficients g) →
      SeriesGood (coreCut n) (alternatingKacCoefficients g) →
      ∀ x : Path, SignedIntervals n (2*logHorizon n^B) (2*(logHorizon n^12)⁻¹) x g →
      ∀ β : ℝ, |β| ≤ 1 →
        ∀ t ∈ Icc (startSite (B+11) n) (endSite 10 n),
          JetClose (fun r => gaussianRegularProcess r (alternatingKacCoefficients g))
            (kacSechEval (tiltedPath n β x) n) t (jetScale (logHorizon n)/2) := by
  filter_upwards [coreCut_growth.eventually finite_jet_compare,
    coreCut_growth.eventually (eventually_ge_atTop 2),coreCut_lower,
    horizon_growth.eventually (eventually_ge_atTop 100),eventually_ge_atTop 2,
    horizon_sqrt B 2,horizon_sqrt 11 1,site_order (B+11) 10] with n h hm hl ht hn hu hw hs
  intro g hg hG x hx β hb t htv
  have ht' : 2 ≤ logHorizon n := by linarith only [ht]
  have hp := horizon_pos n
  have hv : 0 ≤ t := hs.1.trans htv.1
  have ht₁ : |t| ≤ gaussianFiniteCoreEndpoint (coreCut n) := by
    rw [abs_of_nonneg hv]
    exact htv.2.trans (coreCut_geometry hn ht' hm)
  have hmn : coreCut n ≤ n := by
    have hj : coreCut n * 2 ≤ n := by exact_mod_cast (coreCut_upper ht').2
    omega
  have he : 2*(logHorizon n^12)⁻¹ ≤ 2 :=
    mul_le_of_le_one_right (by norm_num)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ht] : 1 ≤ logHorizon n)))
  have hcoeff := tilted_envelope (by omega : 0 < n) ht' hu (by positivity) he hx hb hg
  have hc := core_prefix_close hn ht' hm hx hb hg
  have hd : JetClose (kacSechEval (tiltedPath n β x) (coreCut n))
      (kacSechEval (alternatingKacCoefficients g) (coreCut n)) t
      (14*(3*(2*logHorizon n^B+1))*Real.exp (-t) + 280*(30*(logHorizon n^11)⁻¹)) :=
    kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix hv (by positivity) (by positivity) hc
  apply (h n hmn _ _ hG (fun i hi => (hcoeff i hi).trans hl) t ht₁ _ hd).mono
  apply core_tolerance B ht _ htv.1
  rw [one_mul] at hw
  exact hw.trans ((le_mul_of_one_le_left (by positivity) (show 1 ≤ 100*logHorizon n by
    linarith only [ht])).trans hl)

end KacChapterSeven
