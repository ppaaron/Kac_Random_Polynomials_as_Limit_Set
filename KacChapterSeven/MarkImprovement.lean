import KacChapterSeven.MarkConcentration

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem mark_mixture_improvement {μ : Measure ℝ} [IsProbabilityMeasure μ] {r p θ a q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : ShortMass μ r (p+q)) (ha : 0 < |a|)
    (hs : 2*r ≤ |a| * p) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    ShortMass (Measure.conv μ (ENNReal.ofReal θ • uniformMark a +
       ENNReal.ofReal (1-θ) • Measure.dirac 0)) r (p + (1-θ)*q) := by
  letI := uniformMark_prob a
  have h := short_conv (uniform_short_mass ha hs) μ
  intro z
  rw [Measure.conv_add,Measure.conv_smul_right,Measure.conv_smul_right,Measure.conv_dirac_zero,
    Measure.conv_comm μ (uniformMark a), Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul]
  refine (add_le_add (mul_le_mul_right (h z) _) (mul_le_mul_right (hm z) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul (sub_nonneg.mpr ht'),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sub_nonneg.mpr ht') (by positivity))]
  congr 1
  ring

theorem mark_convolution_step {L : ℝ} {m b : Path} (h : InwardParameters L m b) (hL : 30 ≤ L)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (k : ℕ) {c r p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : ShortMass μ r (p+q)) (ha : 0 < |c*b k|)
    (hs : 2*r ≤ |c*b k| * p) :
    ShortMass (Measure.conv μ ((inwardLaw m b).map (fun x => c*x))) r
      (p + (1-1/m k)*q) := by
  obtain ⟨R,hR,hfull⟩ := split_mark_convolution h hL k
  letI := hR
  have hmk := all_scales h (by linarith) k
  letI := mark_prob hmk
  letI := Measure.isProbabilityMeasure_map (μ := markLaw (m k))
    (f := marked (b k)) (by unfold marked; fun_prop)
  letI := Measure.isProbabilityMeasure_map (μ := R) (f := fun x => c*x) (by fun_prop)
  have hc : Measurable (AddMonoidHom.mulLeft c : ℝ → ℝ) := measurable_const.mul measurable_id
  have he : (inwardLaw m b).map (fun x => c*x) = Measure.conv (R.map (fun x => c*x))
      (((markLaw (m k)).map (marked (b k))).map (fun x => c*x)) := by
    rw [hfull]
    exact Measure.map_conv_addMonoidHom (AddMonoidHom.mulLeft c) hc
  rw [he,← Measure.conv_assoc,scaled_mark]
  exact mark_mixture_improvement hp hq (short_conv hm _) ha hs
    (one_div_nonneg.mpr (by linarith))
    ((div_le_one (by linarith : 0 < m k)).mpr (by linarith))

end KacChapterSeven
