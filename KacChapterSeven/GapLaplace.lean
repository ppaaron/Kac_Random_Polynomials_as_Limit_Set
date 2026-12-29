import KacChapterSeven.EndTail
import KacChapterSeven.GapMoments
import KacChapterSeven.SignedControl

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def LocalLaplace (ν : Measure ℝ) (B : ℝ) :=
  ∀ t : ℝ, |t| *B ≤ 1 → Integrable (fun x : ℝ => Real.exp (t*x)) ν ∧
    mgf id ν t ≤ Real.exp (3*t^2)

theorem gaussian_laplace (B : ℝ) : LocalLaplace (gaussianReal 0 1) B := by
  intro t _
  refine ⟨integrable_exp_mul_gaussianReal _,?_⟩
  rw [mgf_gaussianReal (Measure.map_id (μ:=gaussianReal 0 1))]
  simp only [NNReal.coe_one,zero_mul,zero_add,one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])

theorem gap_laplace {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) {B : ℝ} (hb : 2*Real.exp (gapStart L k/2) ≤ B) :
    LocalLaplace (gapLaw m b k) B := by
  have hm := all_scales hp (by linarith)
  let D := sd m b (k+1)
  have hd : 0 < D := zero_lt_one.trans_le (sd_large hm b _)
  let r := firstLayer (k+1)
  intro t ht
  have ha (i : ℕ) (hi : i < r) : |t/D| * (2*|b i|) ≤ 1 := by
    rw [abs_div,abs_of_pos hd]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (prefix_size hp hL k hi) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ |t|/D)).trans
    change |t|/D*(2*(D*Real.exp _)) ≤ 1
    rw [show |t|/D*(2*(D*Real.exp (gapStart L k/2))) = |t| *(2*Real.exp (gapStart L k/2)) by
      field_simp]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ht
  obtain ⟨hi,hu⟩ := truncated_exp_moment hm _ ha
  have he (w : MarkSpace) : t*gapVar m b k w = t/D*truncatedCoeff b r w := by
    change t*(truncatedCoeff b r w/D) = _
    ring
  have hx := (gapVar_meas m b k).aemeasurable (μ:=markSpaceLaw m)
  have hf : Measurable (fun x : ℝ => Real.exp (t*x)) := by fun_prop
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hx).mpr ?_,?_⟩
  · simpa only [Function.comp_def,he] using hi
  · unfold mgf gapLaw
    simp only [id_eq]
    rw [integral_map hx hf.aestronglyMeasurable]
    simp only [he]
    apply hu.trans_eq
    change Real.exp (t/D*truncatedMean m b (firstLayer (k+1))+
      3*(t/D)^2*D^2) = _
    rw [truncatedMean_zero hp hm]
    congr 1
    field_simp
    ring

end KacChapterSeven
