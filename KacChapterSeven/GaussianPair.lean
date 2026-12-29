import KacChapterSeven.OpenTransfer
import KacLimitSet2611.GaussianStationaryCounts
import KacLimitSet2611.GaussianFirstMoment
import KacLimitSet2611.GaussianSignGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev PairPlane := EuclideanSpace ℝ (Fin 2)

def vec₂ (x y : ℝ) : PairPlane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x,y]

theorem vec₂_meas {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun w => vec₂ (x w) (y w)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
    (show Measurable (fun w => ![x w,y w]) from ?_)
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem vec₂_sq (x y : ℝ) : ‖vec₂ x y‖^2 = x^2+y^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖x‖^2+‖y‖^2 = _
  simp

def margin (a x y : ℝ) : Prop := x*y < 0 ∧ a < |x| ∧ a < |y|
def pairOpen (a : ℝ) := {z : PairPlane | margin a (z 0) (z 1)}

theorem isOpen_pairOpen (a : ℝ) : IsOpen (pairOpen a) := by
  have h₀ : Continuous (fun z : PairPlane => z 0) := (EuclideanSpace.proj 0).continuous
  have h₁ : Continuous (fun z : PairPlane => z 1) := (EuclideanSpace.proj 1).continuous
  exact (isOpen_lt (h₀.mul h₁) continuous_const).inter
    ((isOpen_lt continuous_const h₀.abs).inter (isOpen_lt continuous_const h₁.abs))

def gaussianPair (u h : ℝ) (w : ℕ → ℝ) :=
  vec₂ (gaussianRegularProcess u w) (gaussianRegularProcess (u+h) w)

theorem gaussianPair_meas (u h : ℝ) : Measurable (gaussianPair u h) :=
  vec₂_meas (measurable_gaussianRegularProcess _) (measurable_gaussianRegularProcess _)

def pairLaw (h : ℝ) := gaussianCoefficientMeasure.map (gaussianPair 0 h)

instance pairLaw_prob (h : ℝ) : IsProbabilityMeasure (pairLaw h) :=
  Measure.isProbabilityMeasure_map (gaussianPair_meas _ _).aemeasurable

theorem pair_translate (u h : ℝ) :
    gaussianCoefficientMeasure.map (gaussianPair u h) = pairLaw h := by
  let f (w : ℝ → ℝ) := vec₂ (w 0) (w h)
  have hf : Measurable f := vec₂_meas (measurable_pi_apply _) (measurable_pi_apply _)
  have he := congrArg (fun μ : Measure (ℝ → ℝ) => μ.map f)
    (gaussianRegularProcess_map_translate u)
  dsimp only at he
  rw [Measure.map_map hf (measurable_pi_lambda _ (fun _ => measurable_gaussianRegularProcess _)),
    Measure.map_map hf (measurable_pi_lambda _ (fun _ => measurable_gaussianRegularProcess _))] at he
  unfold pairLaw gaussianPair
  simpa only [Function.comp_def,f,zero_add,add_comm h u] using he

end KacChapterSeven
