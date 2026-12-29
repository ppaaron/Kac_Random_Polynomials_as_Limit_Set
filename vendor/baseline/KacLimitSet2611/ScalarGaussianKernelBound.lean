import Mathlib

/-! A linear small-ball bound controls the expectation of the scalar
Gaussian kernel with a universal geometric-sum constant. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

private theorem natCast_le_square (n : ℕ) : (n:ℝ)≤(n:ℝ)^2 := by
  by_cases h : n=0
  · simp [h]
  · have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (Nat.cast_nonneg (α:=ℝ) n)]

theorem integral_gaussian_kernel_le_of_linear_small_ball
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r C A : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0≤t → μ.real (Icc (-r*t) (r*t))≤C*(1+A*t)) :
    (∫ x, Real.exp (-((x/r)^2)/2) ∂μ) ≤ (4*C*(1+A))/(1-Real.exp (-(1/4:ℝ))) := by
  let z (x : ℝ) := |x|/r
  let F (x : ℝ) := Real.exp (-(z x)^2/2)
  let B (j : ℕ) := Icc (-r*((j:ℝ)+1)) (r*((j:ℝ)+1))
  let c (j : ℕ) := Real.exp (-(j:ℝ)/2)
  let G (j : ℕ) := (B j).indicator (fun _ : ℝ => c j)
  let R := Real.exp (-(1/4:ℝ))
  let L := 4*C*(1+A)/(1-R)
  have hR : 0 < R := Real.exp_pos _
  have hR₁ : R < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hz (x : ℝ) : 0≤z x := div_nonneg (abs_nonneg _) hr.le
  have hF (x : ℝ) : 0 ≤ F x ∧ F x≤1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (z x)])⟩
  have hFInt : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (show Measurable F by unfold F z; fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hF x).1]; exact (hF x).2))
  have hG (j : ℕ) : Integrable (G j) μ :=
    (integrable_const (c j)).indicator measurableSet_Icc
  have hG₀ (j : ℕ) (x : ℝ) : 0 ≤ G j x := by
    unfold G
    rw [Set.indicator_apply]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hGB (j : ℕ) : (∫ x,G j x ∂μ) ≤ (4*C*(1+A))*R^j := by
    have hb := h ((j:ℝ)+1) (by positivity)
    have hI : (∫ x,G j x ∂μ) = μ.real (B j)*c j := by
      unfold G
      rw [integral_indicator measurableSet_Icc,integral_const,smul_eq_mul]
      simp only [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      rfl
    rw [hI]
    have hc : 0≤c j := (Real.exp_pos _).le
    have h4 : (j:ℝ)+1≤4*Real.exp ((j:ℝ)/4) := by
      linarith only [Real.add_one_le_exp ((j:ℝ)/4)]
    have hq : 1+A*((j:ℝ)+1) ≤ (1+A)*((j:ℝ)+1) := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hExp : Real.exp ((j:ℝ)/4)*c j=R^j := by
      unfold c R
      rw [←Real.exp_add,←Real.exp_nat_mul]
      congr 1
      ring
    calc
      _ ≤ (C*(1+A*((j:ℝ)+1)))*c j := mul_le_mul_of_nonneg_right hb hc
      _ ≤ (C*((1+A)*((j:ℝ)+1)))*c j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hC) hc
      _ ≤ (C*((1+A)*(4*Real.exp ((j:ℝ)/4))))*c j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 (by linarith only [hA])) hC) hc
      _ = _ := by rw [←hExp]; ring
  have hpoint (n : ℕ) (x : ℝ) : F x ≤ (∑ j ∈ Finset.range n,G j x)+c n := by
    by_cases hlt : z x < n
    · let j := ⌊z x⌋₊
      have hj₀ : (j:ℝ)≤z x := Nat.floor_le (hz x)
      have hj : j<n := Nat.cast_lt.mp (hj₀.trans_lt hlt)
      have hu : z x < (j:ℝ)+1 := Nat.lt_floor_add_one _
      have hxB : x∈B j := by
        have he := (div_lt_iff₀ hr).mp hu
        change |x| < ((j:ℝ)+1)*r at he
        change x∈Icc (-r*((j:ℝ)+1)) (r*((j:ℝ)+1))
        rw [neg_mul]
        exact abs_le.mp (by simpa only [mul_comm] using he.le)
      have hsq : (j:ℝ)≤(z x)^2 :=
        (natCast_le_square j).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj₀ _)
      have hh : F x≤c j := Real.exp_le_exp.mpr (by linarith only [hsq])
      exact (hh.trans ((show c j=G j x by unfold G; rw [Set.indicator_of_mem hxB]).le.trans
        (Finset.single_le_sum (fun k _ => hG₀ k x) (Finset.mem_range.mpr hj)))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hnz : (n:ℝ)≤z x := le_of_not_gt hlt
      have hsq : (n:ℝ)≤(z x)^2 :=
        (natCast_le_square n).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnz _)
      have hh : F x≤c n := Real.exp_le_exp.mpr (by linarith only [hsq])
      exact hh.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => hG₀ j x)))
  have hUpper (n : ℕ) : (∫ x,F x ∂μ) ≤ L+c n := by
    have hi : Integrable (fun x => ∑ j ∈ Finset.range n,G j x) μ :=
      integrable_finset_sum _ (fun j _ => hG j)
    have hh := integral_mono hFInt (hi.add (integrable_const (c n))) (hpoint n)
    change _ ≤ ∫ x, (∑ j ∈ Finset.range n,G j x)+c n ∂μ at hh
    rw [integral_add hi (integrable_const _),integral_finset_sum _ (fun j _ => hG j),integral_const,
      probReal_univ (μ:=μ),one_smul] at hh
    refine hh.trans (add_le_add_left ?_ _)
    calc
      _ ≤ ∑ j ∈ Finset.range n,(4*C*(1+A))*R^j := Finset.sum_le_sum (fun j _ => hGB j)
      _ ≤ L := by
        rw [←Finset.mul_sum]
        unfold L
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hs := hasSum_geometric_of_lt_one hR.le hR₁
        exact (hs.summable.sum_le_tsum _ (fun j _ => pow_nonneg hR.le _)).trans_eq hs.tsum_eq
  have ht : Tendsto c atTop (𝓝 0) := by
    have hscale : Tendsto (fun n : ℕ => (1/2:ℝ)*(n:ℝ)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).congr (fun n => ?_)
    unfold c
    simp only [Function.comp_apply]
    congr 1
    ring
  have hh : Tendsto (fun n => L+c n) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=L)).add ht
  have hFinal := ge_of_tendsto hh (Eventually.of_forall hUpper)
  have he (x : ℝ) : Real.exp (-((x/r)^2)/2)=F x := by
    unfold F z
    rw [div_pow,div_pow,sq_abs]
  simpa only [he,L,R] using hFinal

end KacLimitSet2611
