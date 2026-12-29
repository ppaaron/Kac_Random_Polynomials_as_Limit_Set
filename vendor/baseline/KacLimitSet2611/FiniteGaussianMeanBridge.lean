import KacLimitSet2611.GaussianFinFourierKernel

/-! Replacing the mean coordinate of a standard Gaussian vector by an
independent standard Gaussian preserves its full product law. -/
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def finiteGaussianMeanBridge {d : ℕ}
    (w : Fin (d+1) → ℝ) (i : Fin d) : ℝ :=
  w i.succ+(w 0-(∑ j : Fin d,w j.succ)/Real.sqrt (d:ℝ))/Real.sqrt (d:ℝ)

theorem measurable_finiteGaussianMeanBridge (d : ℕ) :
    Measurable (@finiteGaussianMeanBridge d) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold finiteGaussianMeanBridge
  have h0 : Measurable (fun w : Fin (d+1) → ℝ => w 0) := measurable_pi_apply _
  have hi : Measurable (fun w : Fin (d+1) → ℝ => w i.succ) := measurable_pi_apply _
  have hsum : Measurable (fun w : Fin (d+1) → ℝ => ∑ j : Fin d,w j.succ) :=
    Finset.measurable_sum _ (fun j _ => measurable_pi_apply _)
  exact hi.add ((h0.sub (hsum.div_const _)).div_const _)

theorem sum_finiteGaussianMeanBridge {d : ℕ} (hd : 0 < d)
    (w : Fin (d+1) → ℝ) :
    ∑ j : Fin d,finiteGaussianMeanBridge w j = Real.sqrt (d:ℝ)*w 0 := by
  let s := Real.sqrt (d:ℝ)
  let W := ∑ j : Fin d,w j.succ
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hs₂ : s^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  simp only [finiteGaussianMeanBridge,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  change W+(d:ℝ)*((w 0-W/s)/s)=s*w 0
  rw [←hs₂]
  field_simp [hs.ne']
  ring

noncomputable def finiteGaussianBridgeDual {d : ℕ} (v : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.cons ((∑ j,v j)/Real.sqrt (d:ℝ)) (fun i => v i-(∑ j,v j)/(d:ℝ))

theorem sum_mul_finiteGaussianMeanBridge {d : ℕ} (hd : 0 < d)
    (v : Fin d → ℝ) (w : Fin (d+1) → ℝ) :
    ∑ i,v i*finiteGaussianMeanBridge w i=∑ i,finiteGaussianBridgeDual v i*w i := by
  let s := Real.sqrt (d:ℝ)
  let V := ∑ j,v j
  let W := ∑ j : Fin d,w j.succ
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hs₂ : s^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [Fin.sum_univ_succ]
  simp only [finiteGaussianMeanBridge,finiteGaussianBridgeDual,Fin.cons_zero,Fin.cons_succ,mul_add,
    sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]
  change (∑ i : Fin d,v i*w i.succ)+V*((w 0-W/s)/s)=
    (V/s)*w 0+((∑ i : Fin d,v i*w i.succ)-(V/(d:ℝ))*W)
  rw [←hs₂]
  field_simp [hs.ne']
  ring

theorem sum_sq_finiteGaussianBridgeDual {d : ℕ} (hd : 0 < d) (v : Fin d → ℝ) :
    ∑ j,(finiteGaussianBridgeDual v j)^2 = ∑ j,(v j)^2 := by
  let V := ∑ j,v j
  have hd₀ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [Fin.sum_univ_succ]
  simp only [finiteGaussianBridgeDual,Fin.cons_zero,Fin.cons_succ,div_pow,Real.sq_sqrt hd₀.le,
    sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hS : (∑ j,2*v j*(V/(d:ℝ)))=(2*(V/(d:ℝ)))*V := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change V^2/(d:ℝ)+((∑ j,(v j)^2)-(∑ j,2*v j*(V/(d:ℝ)))+(d:ℝ)*(V^2/(d:ℝ)^2))=_
  rw [hS]
  field_simp [hd₀.ne']
  ring

theorem map_finiteGaussianMeanBridge {d : ℕ} (hd : 0 < d) :
    (standardGaussianFinProduct (d+1)).map finiteGaussianMeanBridge=standardGaussianFinProduct d := by
  have hm := measurable_finiteGaussianMeanBridge d
  haveI := Measure.isProbabilityMeasure_map (μ:=standardGaussianFinProduct (d+1)) hm.aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  let v (i : Fin d) := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i) 1
  have hL (x : Fin d → ℝ) : L x=∑ j,v j*x j := by
    refine (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin d => ℝ) L x).symm.trans (Finset.sum_congr rfl ?_)
    intro j _
    have h := (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) j)).map_smul (x j) (1:ℝ)
    simp only [smul_eq_mul,mul_one] at h
    exact h.trans (mul_comm _ _)
  have hProbe : Measurable (fun x : Fin d → ℝ => Complex.exp ((L x:ℂ)*Complex.I)) := by fun_prop
  simp only [charFunDual_apply]
  rw [integral_map hm.aemeasurable hProbe.aestronglyMeasurable]
  simp only [hL,sum_mul_finiteGaussianMeanBridge hd]
  rw [integral_standardGaussianFin_exp_dot,integral_standardGaussianFin_exp_dot,
    sum_sq_finiteGaussianBridgeDual hd]

end KacLimitSet2611

