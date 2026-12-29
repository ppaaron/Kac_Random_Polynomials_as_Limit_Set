import KacChapterSeven.TaperedTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem tapered_density {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : IntervalDensity ν) (n : ℕ) (x : ℝ) :
    IntervalDensity ((iidCoefficientMeasure ν).map (fun ξ => kacEval (tapered n ξ) n x)) := by
  let F (i : ℕ) (ξ : Path) := tapered n ξ i * x ^ i
  have hf (i : ℕ) : Measurable (F i) := ((measurable_pi_apply i).comp (measurable_tapered n)).mul_const _
  have hi : iIndepFun F (iidCoefficientMeasure ν) :=
    (iidCoefficient_independent ν).comp (fun i z => (1-(i:ℝ)/n) * ((-1:ℝ)^i * z) * x ^ i)
      (fun _ => by fun_prop)
  let S := (Finset.range (n+1)).erase 0
  let G := ∑ i ∈ S, F i
  have hg : Measurable G := by
    have h := Finset.measurable_sum S (fun i _ => hf i)
    simpa only [G, ← Finset.sum_apply] using h
  have h0 : (iidCoefficientMeasure ν).map (F 0) = ν := by
    rw [show F 0 = Function.eval (β := fun _ : ℕ => ℝ) 0 by ext ξ; simp [F,tapered_zero]]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).map_eq
  have hd : IndepFun (F 0) G (iidCoefficientMeasure ν) :=
    (hi.indepFun_finset_sum_of_notMem hf (s := S) (by simp [S] : (0:ℕ) ∉ S)).symm
  have he : (fun ξ => kacEval (tapered n ξ) n x) = F 0 + G := by
    ext ξ
    rw [Pi.add_apply, show G ξ = ∑ i ∈ S, F i ξ by exact Finset.sum_apply ξ S F]
    exact (Finset.add_sum_erase (Finset.range (n+1)) (fun i => F i ξ) (by simp : 0 ∈ Finset.range (n+1))).symm
  letI := Measure.isProbabilityMeasure_map hg.aemeasurable (μ := iidCoefficientMeasure ν)
  rw [he,hd.map_add_eq_map_conv_map (hf 0) hg,h0]
  exact interval_density_convolution hv _

theorem tapered_small {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : IntervalDensity ν) (n : ℕ) (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (iidCoefficientMeasure ν).real {ξ | |kacEval (tapered n ξ) n x| ≤ δ} ≤ 2*δ := by
  have hm : Measurable (fun ξ => kacEval (tapered n ξ) n x) := by unfold kacEval tapered; fun_prop
  have h := tapered_density hv n x (-δ) δ (by linarith)
  rw [Measure.map_apply hm measurableSet_Icc,show δ - -δ = 2*δ by ring] at h
  rw [show {ξ | |kacEval (tapered n ξ) n x| ≤ δ} = (fun ξ => kacEval (tapered n ξ) n x) ⁻¹' Icc (-δ) δ by
    ext ξ; simp only [mem_setOf_eq,mem_preimage,mem_Icc,abs_le]]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h


def smallSamples (n : ℕ) (A : ℝ) :=
  ⋃ i ∈ Finset.range (sampleCount A),
    {x : Path | |kacEval (tapered n x) n (samplePoint i)| ≤ 1/A}

theorem smallSamples_bound (n : ℕ) {A : ℝ} (hA : 1 < A) :
    outP.real (smallSamples n A) ≤ (sampleCount A:ℝ) * (2/A) := by
  letI := outward_heavy.1
  letI := outP_probability
  have hp := zero_lt_one.trans hA
  apply (measureReal_biUnion_finset_le _ _).trans
  have h (i : ℕ) := tapered_small outward_density n (samplePoint i)
    (by positivity : 0 ≤ 1/A)
  simpa [outP,div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.range (sampleCount A))
    (fun i _ => h i)

theorem tapered_moderate {x : Path} {k n : ℕ} {A : ℝ} (hk : |shift| ≤ scale k)
    (ha : 2*scale k ≤ A) (hn : 0 < n) (hx : x ∈ safeBefore k n) :
    moderate A (tapered n x) n := by
  have hA : 0 ≤ A := by linarith [scale_one_le k]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  intro j hj
  apply le_trans _ (le_mul_of_one_le_right hA (one_le_pow₀ (by simp)))
  rcases hj.eq_or_lt with rfl|hl
  · simpa [tapered,hn'.ne'] using hA
  have hh : |x j| ≤ A := by
    have hs := abs_sub (x j+shift) shift
    rw [add_sub_cancel_right] at hs
    linarith only [hs,hx j hl,hk,ha]
  have ht : (j:ℝ)/n ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr hl.le)
  rw [tapered,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans hh

end KacChapterSeven
