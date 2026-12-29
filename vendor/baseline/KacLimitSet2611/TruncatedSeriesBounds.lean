import KacLimitSet2611.ReciprocalPolynomial
import KacLimitSet2611.GaussianPowerSeries
import KacLimitSet2611.ZeroGrid

/-! Uniform deterministic estimates for a finite Taylor section on the
unit interval and its difference from the full series. -/
open Finset Set
open scoped BigOperators

namespace KacLimitSet2611

theorem hasDerivAt_kacEval (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (kacEval ξ n)
      (∑ j ∈ range (n+1), ξ j * (j:ℝ) * x^(j-1)) x := by
  unfold kacEval
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  simpa only [mul_assoc] using (hasDerivAt_pow j x).const_mul (ξ j)

theorem contDiff_kacEval (ξ : ℕ → ℝ) (n : ℕ) : ContDiff ℝ 2 (kacEval ξ n) := by
  unfold kacEval
  fun_prop

theorem norm_second_deriv_kacEval_le (ξ : ℕ → ℝ) (n : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hξ : ∀ j ≤ n, |ξ j| ≤ A) {x : ℝ} (hx : |x| ≤ 1) :
    ‖deriv (deriv (kacEval ξ n)) x‖ ≤ A*((n:ℝ)+1)^3 := by
  have hd : deriv (kacEval ξ n) = fun x => ∑ j ∈ range (n+1), ξ j * (j:ℝ) * x^(j-1) :=
    funext (fun x => (hasDerivAt_kacEval ξ n x).deriv)
  rw [hd]
  have h : HasDerivAt (fun t : ℝ => ∑ j ∈ range (n+1), ξ j * (j:ℝ) * t^(j-1))
      (∑ j ∈ range (n+1), ξ j * (j:ℝ)*((j-1:ℕ):ℝ)* x^(j-1-1)) x := by
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    simpa only [mul_assoc] using (hasDerivAt_pow (j-1) x).const_mul (ξ j*(j:ℝ))
  rw [h.deriv,Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (n+1), A*((n:ℝ)+1)*((n:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have hj' : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hjn.trans (Nat.le_succ _)
      have hsub : ((j-1:ℕ):ℝ) ≤ (n:ℝ)+1 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hj'
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j-1:ℕ)),abs_pow]
      calc
        _ ≤ (A*((n:ℝ)+1)*((n:ℝ)+1))*1 := by
          apply mul_le_mul _ (pow_le_one₀ (abs_nonneg _) hx) (pow_nonneg (abs_nonneg _) _) (by positivity)
          exact mul_le_mul (mul_le_mul (hξ j hjn) hj' (Nat.cast_nonneg _) hA) hsub
            (Nat.cast_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

theorem norm_le_quadratic_of_zero_and_critical {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a b x c y M : ℝ} (hx : x∈Icc a b) (hc : c∈Icc a b) (hy : y∈Icc a b)
    (hM : 0 ≤ M) (hb : ∀ t ∈ Icc a b, ‖deriv (deriv f) t‖ ≤ M)
    (hzero : f x=0) (hcrit : deriv f c=0) :
    ‖f y‖ ≤ M*(b-a)^2 := by
  have hδ : 0 ≤ b-a := sub_nonneg.mpr (hx.1.trans hx.2)
  have hd (u v : ℝ) (hu : u∈Icc a b) (hv : v∈Icc a b) : ‖u-v‖≤b-a := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have hm (t : ℝ) (ht : t∈Icc a b) : ‖deriv f t‖≤M*(b-a) := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hf.deriv' (n := 1)).differentiable (by norm_num) t) hb (convex_Icc a b) hc ht
    rw [hcrit,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hd _ _ ht hc) hM)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable (by norm_num) t) hm (convex_Icc a b) hx hy
  rw [hzero,sub_zero] at h
  exact h.trans (by
    rw [pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd _ _ hy hx) (mul_nonneg hM hδ))

theorem exists_zero_and_critical_of_bad_zero_cell {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hbad : (∃ x∈Icc a b, f x=0 ∧ deriv f x=0) ∨
      ¬ {x | x∈Icc a b ∧ f x=0}.Subsingleton) :
    ∃ x c, x∈Icc a b ∧ c∈Icc a b ∧ f x=0 ∧ deriv f c=0 := by
  rcases hbad with ⟨x,hx,hz,hd⟩ | h
  · exact ⟨x,x,hx,hx,hz,hd⟩
  · rw [Set.not_subsingleton_iff] at h
    obtain ⟨u,hu,v,hv,huv⟩ := h
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · obtain ⟨c,hc,h⟩ := exists_deriv_eq_zero hlt hf.continuousOn (hu.2.trans hv.2.symm)
      exact ⟨u,c,hu.1,⟨hu.1.1.trans hc.1.le,hc.2.le.trans hv.1.2⟩,hu.2,h⟩
    · obtain ⟨c,hc,h⟩ := exists_deriv_eq_zero hgt hf.continuousOn (hv.2.trans hu.2.symm)
      exact ⟨v,c,hv.1,⟨hv.1.1.trans hc.1.le,hc.2.le.trans hu.1.2⟩,hv.2,h⟩

set_option maxHeartbeats 600000 in
theorem abs_powerSeries_sub_kacEval_le (ξ : ℕ → ℝ) (n : ℕ)
    {C r x : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1) (hx : |x| ≤ r)
    (hξ : ∀ j : ℕ, |ξ j| ≤ C*((j:ℝ)+1)) :
    |gaussianPowerSeries ξ x-kacEval ξ n x| ≤
      C*r^(n+1)*(((n:ℝ)+2)/(1-r)+r/(1-r)^2) := by
  have hr' : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hr] using hr₁
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one hr'
  have hp := hasSum_geometric_of_lt_one hr hr₁
  have hs : HasSum (fun j : ℕ => ((j:ℝ)+1)*r^j) (r/(1-r)^2+(1-r)⁻¹) := by
    simpa only [add_mul,one_mul,one_div] using hg.add hp
  have hsξ : Summable (fun j : ℕ => ξ j*x^j) := by
    apply (hs.summable.mul_left C).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_pow,←mul_assoc]
    exact mul_le_mul (hξ j) (pow_le_pow_left₀ (abs_nonneg _) hx j) (pow_nonneg (abs_nonneg _) _)
      (mul_nonneg hC (by positivity))
  let F (j : ℕ) := ξ (j+(n+1))*x^(j+(n+1))
  let B (j : ℕ) := C*r^(n+1)*(((n:ℝ)+2)*r^j+(j:ℝ)*r^j)
  have hB : HasSum B (C*r^(n+1)*(((n:ℝ)+2)/(1-r)+r/(1-r)^2)) := by
    simpa only [B,div_eq_mul_inv] using ((hp.mul_left ((n:ℝ)+2)).add hg).mul_left (C*r^(n+1))
  have hF : Summable F := (summable_nat_add_iff (n+1)).mpr hsξ
  have hle (j : ℕ) : ‖F j‖≤B j := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _ ≤ (C*(((j+(n+1):ℕ):ℝ)+1))*r^(j+(n+1)) := mul_le_mul
        (hξ _) (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = B j := by simp only [B,Nat.cast_add,Nat.cast_one,pow_add]; ring
  have he : gaussianPowerSeries ξ x-kacEval ξ n x = ∑' j, F j := by
    have h := hsξ.sum_add_tsum_nat_add (n+1)
    change kacEval ξ n x+(∑' j,F j)=gaussianPowerSeries ξ x at h
    linarith
  rw [he,←Real.norm_eq_abs,←hB.tsum_eq]
  exact norm_tsum_le_tsum_norm hF.norm |>.trans (hF.norm.tsum_le_tsum hle hB.summable)

end KacLimitSet2611
