import KacFiniteMomentLimitSet.InheritedResults
import KacFiniteMomentLimitSet.IntervalTranslation

set_option autoImplicit false

/-! An abstract reduction of PDF Theorem 1.3 to exterior upper control and
Gaussian selected-degree transfer. Both inputs are proved from finite power
moments in FiniteMomentExteriorUpper and FiniteMomentSelectedDegreeTransfer.
MainTheorem assembles the unconditional result. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

def SubsequenceLimitAlong (A : Set ℕ) (x : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, φ k ∈ A) ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

/-- The conclusion required of Section 4.4 Lemma 4.4. Proving this from
finite moments requires the shared representation and comparison estimates. -/
def GaussianSelectedDegreeTransfer (ν : Measure ℝ) : Prop :=
  ∀ (A : Set ℕ) (a : ℝ),
    (∀ᵐ g ∂KacLimitSet2611.gaussianCoefficientMeasure,
      SubsequenceLimitAlong A (KacLimitSet2611.normalizedRootCount g {x | 1 < |x|}) a) →
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      SubsequenceLimitAlong A (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) a

/-- Required output of B.9, B.21 and the Gaussian exponential upper bound. -/
def ExteriorUpperControl (ν : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
    ∀ᶠ n in atTop, KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|} n ≤ Cstar + ε

theorem standardGaussian_exterior_interval :
    ∀ᵐ g ∂KacLimitSet2611.gaussianCoefficientMeasure, ExteriorConclusion g := by
  have h := paper_theorem_1_2
    (ν := gaussianReal 0 1)
    (show Standardized (gaussianReal 0 1) from
      ⟨integral_id_gaussianReal, KacLimitSet2611.integral_standardGaussian_sq⟩)
    KacLimitSet2611.hasAbsoluteExponentialMoment_standardGaussian
  exact h.mono (fun _ hg => hg.2)

theorem upper_control_on_one_event {ν : Measure ℝ} (h : ExteriorUpperControl ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|} n ≤ Cstar + ε := by
  have hcount := ae_all_iff.mpr (fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hcount] with ξ hξ
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hξ k).mono (fun n hn => by linarith)

theorem exterior_interval_of_upper_and_transfer
    {ν : Measure ℝ} (hUpper : ExteriorUpperControl ν)
    (hTransfer : GaussianSelectedDegreeTransfer ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν, ExteriorConclusion ξ := by
  have hRat (q : ℚ) : ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      0 < (q : ℝ) → (q : ℝ) < Cstar →
        MapClusterPt (q : ℝ) atTop (KacLimitSet2611.normalizedRootCount ξ {x | 1 < |x|}) := by
    by_cases hq₀ : 0 < (q : ℝ)
    · by_cases hq₁ : (q : ℝ) < Cstar
      · have hG : ∀ᵐ g ∂KacLimitSet2611.gaussianCoefficientMeasure,
            SubsequenceLimitAlong univ (KacLimitSet2611.normalizedRootCount g {x | 1 < |x|})
              (q : ℝ) := by
          filter_upwards [standardGaussian_exterior_interval] with g hg
          obtain ⟨φ, hφ, ht⟩ := (hg.2.2.1 (q : ℝ)).mpr ⟨hq₀.le, hq₁.le⟩
          exact ⟨φ, hφ, fun _ => mem_univ _, ht⟩
        filter_upwards [hTransfer univ (q : ℝ) hG] with ξ hξ
        intro _ _
        obtain ⟨φ, hφ, _, ht⟩ := hξ
        exact ht.mapClusterPt.of_comp hφ.tendsto_atTop
      · exact ae_of_all _ (fun _ _ hq => (hq₁ hq).elim)
    · exact ae_of_all _ (fun _ hq => (hq₀ hq).elim)
  filter_upwards [upper_control_on_one_event hUpper, ae_all_iff.mpr hRat] with ξ hU hQ
  exact hasInterval_of_rational_targets Cstar_pos
    (KacLimitSet2611.normalizedRootCount_nonneg ξ _) hU hQ

/-- Abstract assembly of the two analytic inputs. MainTheorem discharges both
inputs from the moment assumption and standardization. -/
theorem paper_theorem_1_3_of_upper_and_transfer
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hStd : Standardized ν) (hM : HasFinitePowerMoment ν)
    (hUpper : ExteriorUpperControl ν) (hTransfer : GaussianSelectedDegreeTransfer ν) :
    ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      WholeLineConclusion ξ ∧ ExteriorConclusion ξ := by
  filter_upwards [exterior_interval_of_upper_and_transfer hUpper hTransfer,
    finiteMoment_inner_strong_law hStd hM] with ξ hE hI
  exact ⟨wholeLine_of_exterior_and_inner hE hI, hE⟩

end KacFiniteMomentLimitSet
