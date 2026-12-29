import KacSecondMomentLimitSet.FiniteGaussianPairConvergence
import KacSecondMomentLimitSet.GaussianFiniteSampleLaw
import KacSecondMomentLimitSet.PathEventMixingOfCylinders

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_finite_spatial_event_probability_tendsto
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (u : ι → ℝ) (v : κ → ℝ) {A : Set (ι → ℝ)} {B : Set (κ → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => gaussianCoefficientMeasure.real
      ({g | (fun i => gaussianRegularProcess (u i+b n) g) ∈ A} ∩
        {g | (fun j => gaussianRegularProcess (-b n-v j) g) ∈ B})) atTop
      (𝓝 ((gaussianFiniteSampleMeasure u).real A*(gaussianFiniteSampleMeasure v).real B)) := by
  have hJoint (n : ℕ) : HasGaussianLaw
      (fun g (i : ι ⊕ κ) => Sum.elim (fun j => gaussianRegularProcess (u j+b n) g)
        (fun j => gaussianRegularProcess (-b n-v j) g) i) gaussianCoefficientMeasure := by
    convert gaussian_finite_samples_hasGaussianLaw (Sum.elim (fun i => u i+b n) (fun j => -b n-v j)) using 1
    funext g i
    cases i <;> rfl
  exact finite_gaussian_pair_event_probability_tendsto
    (fun n g i => gaussianRegularProcess (u i+b n) g) (fun n g j => gaussianRegularProcess (-b n-v j) g)
    (fun n => gaussian_translated_finite_samples_preserving u (b n))
    (fun n => gaussian_reflected_finite_samples_preserving v (-b n)) hJoint
    (fun i j => gaussian_spatial_cross_covariance_tendsto_zero hb (u i) (v j)) hA hB

theorem gaussian_spatial_path_event_probability_tendsto
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop) {A B : Set (ℚ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => gaussianCoefficientMeasure.real
      ({g | (fun q : ℚ => gaussianRegularProcess ((q : ℝ)+b n) g) ∈ A} ∩
        {g | (fun q : ℚ => gaussianRegularProcess (-b n-(q : ℝ)) g) ∈ B})) atTop
      (𝓝 (gaussianRationalPathMeasure.real A*gaussianRationalPathMeasure.real B)) := by
  apply path_event_mixing_of_cylinders
    (fun (n : ℕ) (g : ℕ → ℝ) (q : ℚ) => gaussianRegularProcess ((q : ℝ)+b n) g)
    (fun (n : ℕ) (g : ℕ → ℝ) (q : ℚ) => gaussianRegularProcess (-b n-(q : ℝ)) g)
    (fun n => gaussian_translated_rational_path_preserving (b n))
    (fun n => gaussian_reflected_rational_path_preserving (-b n)) ?_ hA hB
  intro S T C D hC hD
  rw [gaussian_rational_path_cylinder_probability S C hC,gaussian_rational_path_cylinder_probability T D hD]
  exact gaussian_finite_spatial_event_probability_tendsto b hb
    (fun q : S => (q.val : ℝ)) (fun q : T => (q.val : ℝ)) hC hD

end KacSecondMomentLimitSet
