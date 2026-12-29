import KacLimitSet2611.GaussianSignMomentBoundary
import KacLimitSet2611.GaussianSignsStein

/-! The first-row recurrence for the actual Gaussian sign moment at ordered sites. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem realSign_mul (x y : ℝ) : Real.sign (x*y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · norm_num [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx, Real.sign_of_neg hy]
    · simp
    · simp [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx, Real.sign_of_pos hy]
  · simp
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx, Real.sign_of_neg hy]
    · simp
    · simp [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]

theorem prod_realSign_sinh_ordered {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v) (i : Fin n) :
    (∏ j : {j : Fin n // j ≠ i}, Real.sign (Real.sinh (v j.val-v i))) = (-1 : ℝ)^i.val := by
  have he (j : {j : Fin n // j ≠ i}) :
      Real.sign (Real.sinh (v j.val-v i)) = if j.val < i then -1 else 1 := by
    by_cases h : j.val < i
    · have hn : Real.sinh (v j.val-v i) < 0 := by
        simpa only [Real.sinh_zero] using Real.sinh_strictMono (sub_neg.mpr (hv h))
      rw [if_pos h, Real.sign_of_neg hn]
    · have hj : i < j.val := lt_of_le_of_ne (le_of_not_gt h) j.property.symm
      have hp : 0 < Real.sinh (v j.val-v i) := by
        simpa only [Real.sinh_zero] using Real.sinh_strictMono (sub_pos.mpr (hv hj))
      rw [if_neg h, Real.sign_of_pos hp]
  simp_rw [he, ← Finset.prod_filter, Finset.prod_const]
  have hc : ((Finset.univ : Finset {j : Fin n // j ≠ i}).filter (fun j => j.val < i)).card =
      (Finset.Iio i).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro j hj
      have hj' := Finset.mem_Iio.mp hj
      exact ⟨⟨j,hj'.ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩, rfl⟩
  rw [hc, Fin.card_Iio]

theorem hasDerivAt_gaussianSignMomentWithLead_ordered {n : ℕ} (v : Fin n → ℝ)
    (hv : StrictMono v) (a : ℝ) (ha : ∀ i, a < v i) :
    HasDerivAt (fun t => gaussianSignMomentWithLead t v)
      (∑ i : Fin n, (-1 : ℝ)^i.val * ((2/Real.pi)*sechCovariance (v i) a) *
        shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0) a := by
  have h := hasDerivAt_gaussianSignMomentWithLead a v (fun i => (ha i).ne')
  have hs (i : Fin n) (ω : ℕ → ℝ) :
      Real.sign (Real.sinh (v i-a)*gaussianRegularProcess (v i) ω) =
        Real.sign (gaussianRegularProcess (v i) ω) :=
    realSign_mul_of_pos (by simpa only [Real.sinh_zero] using Real.sinh_strictMono (sub_pos.mpr (ha i)))
  have he (ω : ℕ → ℝ) : gaussianRegularProcess a ω *
      (gaussianPDFReal 0 1 0 * ∏ i, Real.sign (gaussianRegularProcess (v i) ω)) =
      gaussianPDFReal 0 1 0 * (gaussianRegularProcess a ω *
        ∏ i, Real.sign (gaussianRegularProcess (v i) ω)) := by ring
  simp_rw [hs, he, integral_const_mul] at h
  rw [integral_gaussianRegularProcess_mul_signProduct_eq_sum a v hv.injective] at h
  have hj (i : Fin n) :
      (∫ ω, gaussianPDFReal 0 1 0 * ∏ j : {j : Fin n // j ≠ i},
        Real.sign (Real.sinh (v j.val-v i)*gaussianRegularProcess (v j.val) ω) ∂gaussianCoefficientMeasure) =
      gaussianPDFReal 0 1 0 * ((-1 : ℝ)^i.val *
        shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0) := by
    simp_rw [realSign_mul, Finset.prod_mul_distrib, prod_realSign_sinh_ordered v hv i,
      integral_const_mul]
    simp only [shiftedGaussianSignMoment, shiftedGaussianSignProduct, Pi.zero_apply, add_zero]
  simp_rw [hj] at h
  have hconst : 4*(gaussianPDFReal 0 1 0)^2 = 2/Real.pi := by
    rw [standardGaussianPDFReal_at_zero, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
    norm_num
  convert h using 1
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hconst]
  ring

theorem gaussianSignMomentWithLead_eq_ordered_sum {n : ℕ} (v : Fin n → ℝ)
    (hv : StrictMono v) (a : ℝ) (ha : ∀ i, a < v i) :
    gaussianSignMomentWithLead a v =
      ∑ i : Fin n, (-1 : ℝ)^i.val * gaussianOrderedSignKernel a (v i) *
        shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0 := by
  let U := ⋂ i, Iio (v i)
  let G (t : ℝ) := ∑ i : Fin n, (-1 : ℝ)^i.val * gaussianOrderedSignKernel t (v i) *
    shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0
  have hU : IsOpen U := isOpen_iInter_of_finite (fun _ => isOpen_Iio)
  have hconv : Convex ℝ U := convex_iInter (fun _ => convex_Iio _)
  have hau : a ∈ U := mem_iInter.mpr ha
  have hG (t : ℝ) : HasDerivAt G
      (∑ i : Fin n, (-1 : ℝ)^i.val*((2/Real.pi)*sechCovariance (v i) t) *
        shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0) t :=
    HasDerivAt.fun_sum (fun i _ => ((hasDerivAt_gaussianOrderedSignKernel t (v i)).const_mul
      ((-1 : ℝ)^i.val)).mul_const _)
  have hd (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun x => gaussianSignMomentWithLead x v-G x) 0 t := by
    simpa only [sub_self] using
      (hasDerivAt_gaussianSignMomentWithLead_ordered v hv t (mem_iInter.mp ht)).sub (hG t)
  have he : Set.EqOn (fun t => gaussianSignMomentWithLead t v-G t)
      (fun _ => gaussianSignMomentWithLead a v-G a) U :=
    hU.eqOn_of_deriv_eq hconv.isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
      (fun t ht => by rw [(hd t ht).deriv, deriv_const]) hau rfl
  have hbot : ∀ᶠ t in atBot, t ∈ U := by
    have h := (Finset.eventually_all (Finset.univ : Finset (Fin n))).mpr
      (fun i _ => eventually_lt_atBot (v i))
    exact h.mono (fun t ht => mem_iInter.mpr (fun i => ht i (Finset.mem_univ _)))
  have hGlim : Tendsto G atBot (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
      ((tendsto_gaussianOrderedSignKernel_atBot (v i)).const_mul ((-1 : ℝ)^i.val)).mul_const
        (shiftedGaussianSignMoment (fun j : {j : Fin n // j ≠ i} => v j.val) 0))
    simpa only [G,mul_zero,zero_mul,Finset.sum_const_zero] using h
  have hl := (tendsto_gaussianSignMomentWithLead_atBot v).sub hGlim
  rw [sub_zero] at hl
  have hz := tendsto_nhds_unique tendsto_const_nhds
    (hl.congr' (hbot.mono (fun t ht => he ht)))
  exact sub_eq_zero.mp hz

end KacLimitSet2611
