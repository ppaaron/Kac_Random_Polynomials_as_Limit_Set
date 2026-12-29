import KacLimitSet2611.GaussianCenteredPressure
import KacLimitSet2611.GaussianTiltCalculus

/-! Under the unnormalized scalar tilt, deviations at any fixed rational
centered fraction and excessive total count have an exponential deficit. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

def gaussianCenteredProfileLowerBad (L u a η : ℝ) : Set (ℕ → ℝ) :=
  {ω | gaussianCenteredZeroCount (u*L) ω < (a*u-η)*L}

def gaussianCenteredProfileUpperBad (L a η : ℝ) : Set (ℕ → ℝ) :=
  {ω | (a+η)*L < gaussianCenteredZeroCount L ω}

theorem measurableSet_gaussianCenteredProfileLowerBad (L u a η : ℝ) :
    MeasurableSet (gaussianCenteredProfileLowerBad L u a η) :=
  measurableSet_lt (measurable_gaussianCenteredZeroCount _) measurable_const

theorem measurableSet_gaussianCenteredProfileUpperBad (L a η : ℝ) :
    MeasurableSet (gaussianCenteredProfileUpperBad L a η) :=
  measurableSet_lt measurable_const (measurable_gaussianCenteredZeroCount _)

private theorem mgf_le_exp_of_cgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {s C : ℝ}
    (hY : Integrable (fun ω => Real.exp (s*Y ω)) μ) (hC : cgf Y μ s ≤ C) :
    mgf Y μ s ≤ Real.exp C := by
  have h := Real.exp_le_exp.mpr hC
  change Real.exp (Real.log (mgf Y μ s)) ≤ _ at h
  rwa [Real.exp_log (mgf_pos hY)] at h

theorem eventually_gaussianCenteredProfileLowerBad_tilt_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    {s t a η : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t < s) (hη : 0 < η)
    (hψ : kacPressure (s-t) ≤ kacPressure s-(a-η/2)*t) :
    ∀ᶠ L : ℝ in atTop,
      (∫ ω in gaussianCenteredProfileLowerBad L ((j:ℝ)/m) a η,
        Real.exp (s*gaussianCenteredZeroCount L ω) ∂gaussianCoefficientMeasure) ≤
        Real.exp ((kacPressure s-t*η/4)*L) := by
  let u : ℝ := (j:ℝ)/m
  let q := t*η/4
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hu₀ : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hm'.le
  have hu₁ : u ≤ 1 := (div_le_one hm').mpr (Nat.cast_le.mpr hj)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hst : 0 ≤ s+(-t) := by linarith
  have hpressure := eventually_gaussianCenteredTiltedCount_cgf_div_le hm hj hs.le hst hq
  filter_upwards [eventually_gt_atTop (0:ℝ),hpressure] with L hL h
  let X := gaussianCenteredZeroCount L
  let Y := gaussianCenteredTiltedCount L u s (-t)
  let A := gaussianCenteredProfileLowerBad L u a η
  let c := t*((a*u-η)*L)
  have hI : Integrable (fun ω => Real.exp (s*X ω)) gaussianCoefficientMeasure :=
    integrable_exp_gaussianCenteredZeroCount hL s
  have hY : Integrable (fun ω => Real.exp (Y ω)) gaussianCoefficientMeasure :=
    integrable_exp_gaussianCenteredCount_add_tilt hL hu₁ s (-t)
  have hy := setIntegral_exp_le_exp_mul hI hY (measurableSet_gaussianCenteredProfileLowerBad L u a η)
    (c := c) (fun ω hω => by
      have hv : gaussianCenteredZeroCount (u*L) ω ≤ (a*u-η)*L := hω.le
      have ht' := mul_le_mul_of_nonneg_left hv ht.le
      change s*X ω ≤ c+(s*X ω+(-t)*gaussianCenteredZeroCount (u*L) ω)
      dsimp only [c]
      linarith only [ht'])
  have hM : mgf Y gaussianCoefficientMeasure 1 ≤
      Real.exp ((kacPressure s+u*(kacPressure (s-t)-kacPressure s)+q)*L) := by
    apply mgf_le_exp_of_cgf_le (by simpa only [one_mul] using hY)
    have hh := (div_le_iff₀ hL).mp h
    simpa only [Y,u,sub_eq_add_neg] using hh
  have hgap : u*(kacPressure (s-t)-kacPressure s+a*t) ≤ t*η/2 := by
    have h₁ : kacPressure (s-t)-kacPressure s+a*t ≤ t*η/2 := by linarith only [hψ]
    have h₂ := mul_le_mul_of_nonneg_right hu₁ (show 0 ≤ t*η/2 by positivity)
    exact (mul_le_mul_of_nonneg_left h₁ hu₀).trans
      (by simpa only [one_mul] using h₂)
  change (∫ ω in A, Real.exp (s*X ω) ∂gaussianCoefficientMeasure) ≤ _
  calc
    _ ≤ Real.exp c*mgf Y gaussianCoefficientMeasure 1 := by simpa only [mgf,one_mul] using hy
    _ ≤ Real.exp c*Real.exp ((kacPressure s+u*(kacPressure (s-t)-kacPressure s)+q)*L) :=
      mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ = (kacPressure s+u*(kacPressure (s-t)-kacPressure s+a*t)-t*η+q)*L := by
          dsimp only [c]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hL.le
          dsimp only [q]
          linarith only [hgap]

theorem eventually_gaussianCenteredProfileUpperBad_tilt_le {s t a η : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hη : 0 < η)
    (hψ : kacPressure (s+t) ≤ kacPressure s+(a+η/2)*t) :
    ∀ᶠ L : ℝ in atTop,
      (∫ ω in gaussianCenteredProfileUpperBad L a η,
        Real.exp (s*gaussianCenteredZeroCount L ω) ∂gaussianCoefficientMeasure) ≤
        Real.exp ((kacPressure s-t*η/4)*L) := by
  let q := t*η/4
  have hst : 0 ≤ s+t := (add_pos hs ht).le
  have hq : 0 < q := by dsimp only [q]; positivity
  have hpressure := (tendsto_order.mp (tendsto_gaussianCenteredZeroCount_cgf_positive (s+t) hst)).2
    (kacPressure (s+t)+q) (lt_add_of_pos_right _ hq)
  filter_upwards [eventually_gt_atTop (0:ℝ),hpressure] with L hL h
  let X := gaussianCenteredZeroCount L
  let c := -(t*((a+η)*L))
  have hI := integrable_exp_gaussianCenteredZeroCount hL s
  have hY := integrable_exp_gaussianCenteredZeroCount hL (s+t)
  have hy := setIntegral_exp_le_exp_mul hI hY (measurableSet_gaussianCenteredProfileUpperBad L a η)
    (c := c) (fun ω hω => by
      have hv : (a+η)*L ≤ X ω := hω.le
      have ht' := mul_le_mul_of_nonneg_left hv ht.le
      change s*X ω ≤ c+(s+t)*X ω
      dsimp only [c]
      linarith only [ht'])
  have hM := mgf_le_exp_of_cgf_le hY ((div_lt_iff₀ hL).mp h).le
  calc
    _ ≤ Real.exp c*mgf X gaussianCoefficientMeasure (s+t) := hy
    _ ≤ Real.exp c*Real.exp ((kacPressure (s+t)+q)*L) :=
      mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ = (kacPressure (s+t)+q-(a+η)*t)*L := by dsimp only [c]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hL.le
          dsimp only [q]
          linarith only [hψ]

theorem eventually_exp_pressure_deficit_le_centered_mgf_mul {s g d : ℝ}
    (hs : 0 ≤ s) (hg : 0 < g) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, Real.exp ((kacPressure s-g)*L) ≤
      d*mgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s := by
  have he : Tendsto (fun L : ℝ => Real.exp (-(g/2*L))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity : 0 < g/2))
  have ht := (tendsto_order.mp (tendsto_gaussianCenteredZeroCount_cgf_positive s hs)).1
    (kacPressure s-g/2) (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht,(tendsto_order.mp he).2 d hd] with L hL h₁ h₂
  have h₃ : Real.exp ((kacPressure s-g/2)*L) ≤
      mgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s := by
    have h := Real.exp_le_exp.mpr ((lt_div_iff₀ hL).mp h₁).le
    change Real.exp ((kacPressure s-g/2)*L) ≤
      Real.exp (Real.log (mgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s)) at h
    rwa [Real.exp_log (mgf_pos (integrable_exp_gaussianCenteredZeroCount hL s))] at h
  calc
    _ = Real.exp (-(g/2*L))*Real.exp ((kacPressure s-g/2)*L) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul h₂.le h₃ (Real.exp_pos _).le hd.le

end KacLimitSet2611
