import KacLimitSet2611.KacDampedLogPrefix

/-! A logarithmic error in the forward coefficient prefixes gives
an exponentially decreasing error in both normalized values and derivatives,
uniformly over the truncation degree. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

theorem kacEval_value_and_weighted_deriv_le_of_log_prefix
    {ξ : ℕ → ℝ} {n : ℕ} {C x : ℝ} (hC : 0 ≤ C) (hx : x∈Ico 0 1)
    (hlog : ∀ k ≤ n+1, |∑ j ∈ Finset.range k,ξ j| ≤ C*Real.log ((k:ℝ)+1)) :
    let H := C*(Real.log ((1-(1+x)/2)⁻¹)+2)
    |kacEval ξ n x| ≤ H ∧ (1-x)*|deriv (kacEval ξ n) x| ≤ 6*H := by
  let r := (1+x)/2
  let y := x/r
  let H := C*(Real.log ((1-r)⁻¹)+2)
  let ζ (j : ℕ) := r^j*ξ j
  have hr : 0 < r := by unfold r; linarith only [hx.1]
  have hr₁ : r < 1 := by unfold r; linarith only [hx.2]
  have hy : y∈Icc 0 1 := ⟨div_nonneg hx.1 hr.le,
    (div_le_one hr).mpr (by unfold r; linarith only [hx.2])⟩
  have hH : 0 ≤ H := by
    apply mul_nonneg hC
    have h := Real.log_nonneg ((one_le_inv₀ (sub_pos.mpr hr₁)).mpr (by linarith only [hr]))
    linarith only [h]
  have hζ (k : ℕ) (hk : k ≤ n+1) : |∑ j ∈ Finset.range k,ζ j| ≤ H :=
    abs_geometrically_damped_prefix_le_of_logarithmic hC hr.le hr₁
      (fun m hm => hlog m (hm.trans hk))
  have hf : kacEval ζ n=(fun u => kacEval ξ n (r*u)) := by
    funext u
    simp only [kacEval,ζ,mul_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hyx : r*y=x := by unfold y; field_simp [hr.ne']
  have hD := mul_abs_deriv_kacEval_le_of_abs_prefix hy hH hζ
  have hd := (((hasDerivAt_kacEval ξ n (r*y)).differentiableAt.hasDerivAt).comp y
    ((hasDerivAt_id y).const_mul r)).deriv
  change deriv (fun u => kacEval ξ n (r*u)) y=deriv (kacEval ξ n) (r*y)*(r*1) at hd
  rw [←hf,hyx,mul_one] at hd
  rw [hd,abs_mul,abs_of_pos hr] at hD
  have he : (1-y)*(|deriv (kacEval ξ n) x| * r) =
      ((1-x)/2)*|deriv (kacEval ξ n) x| := by
    calc
      _ = (r-r*y)*|deriv (kacEval ξ n) x| := by ring
      _ = _ := by rw [hyx]; unfold r; ring
  rw [he] at hD
  change |kacEval ξ n x| ≤ H ∧ (1-x)*|deriv (kacEval ξ n) x| ≤ 6*H
  exact ⟨by simpa only [hf,hyx] using abs_kacEval_le_of_abs_prefix hy hζ,
    by nlinarith only [hD]⟩

private theorem reciprocal_half_tanh_gap (t : ℝ) :
    (1-(1+Real.tanh t)/2)⁻¹=1+Real.exp (2*t) := by
  have h₀ : 0 < Real.exp t+Real.exp (-t) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h : 1-(1+Real.tanh t)/2=Real.exp (-t)/(Real.exp t+Real.exp (-t)) := by
    rw [Real.tanh_eq]
    field_simp [h₀.ne']
    ring
  rw [h,inv_div,div_eq_iff (Real.exp_ne_zero _)]
  have ha : Real.exp (2*t)*Real.exp (-t)=Real.exp t := by
    rw [←Real.exp_add,show 2*t+ -t=t by ring]
  rw [add_mul,one_mul,ha,add_comm]

theorem kacSechEval_value_and_deriv_le_of_log_prefix
    {ξ : ℕ → ℝ} {n : ℕ} {C t : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hlog : ∀ k ≤ n+1, |∑ j ∈ Finset.range k,ξ j| ≤ C*Real.log ((k:ℝ)+1)) :
    |kacSechEval ξ n t| ≤ 78*C*(1+t)*Real.exp (-t) ∧
      |deriv (kacSechEval ξ n) t| ≤ 78*C*(1+t)*Real.exp (-t) := by
  let w := Real.tanh t
  let s := (Real.cosh t)⁻¹
  let P := kacEval ξ n
  let H := C*(Real.log ((1-(1+w)/2)⁻¹)+2)
  have hw₀ : 0 ≤ w := by simpa only [w,Real.tanh_zero] using real_tanh_strictMono.monotone ht
  have hw₁ : w < 1 := Real.tanh_lt_one _
  have hs₀ : 0 ≤ s := (inv_pos.mpr (Real.cosh_pos t)).le
  have hs : s ≤ 2*Real.exp (-t) := by
    simpa only [abs_of_nonneg ht] using inv_cosh_le_exp_abs t
  have h := kacEval_value_and_weighted_deriv_le_of_log_prefix hC
    (show w∈Ico 0 1 from ⟨hw₀,hw₁⟩) hlog
  have hP : |P w| ≤ H := h.1
  have hD : (1-w)*|deriv P w| ≤ 6*H := h.2
  have hH : 0 ≤ H := (abs_nonneg _).trans hP
  have hH' : H ≤ 3*C*(1+t) := by
    have he : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by linarith only [ht])
    have hlog' : Real.log (1+Real.exp (2*t)) ≤ 1+2*t := by
      calc
        _ ≤ Real.log (2*Real.exp (2*t)) := Real.log_le_log (by positivity) (by linarith only [he])
        _ = Real.log 2+2*t := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
        _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    unfold H w
    rw [reciprocal_half_tanh_gap]
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hlog',ht] :
      Real.log (1+Real.exp (2*t))+2 ≤ 3*(1+t)) hC
    linarith only [hmul]
  have hscale : s*H ≤ 6*C*(1+t)*Real.exp (-t) := by
    calc
      _ ≤ (2*Real.exp (-t))*(3*C*(1+t)) := mul_le_mul hs hH' hH (by positivity)
      _ = _ := by ring
  have hsquare : s^2=1-w^2 := by
    change ((Real.cosh t)⁻¹)^2=1-Real.tanh t^2
    linarith only [tanh_sq_add_sech_sq t]
  constructor
  · change |s*P w| ≤ _
    rw [abs_mul,abs_of_nonneg hs₀]
    have hh := (mul_le_mul_of_nonneg_left hP hs₀).trans hscale
    nlinarith only [hh,mul_nonneg (mul_nonneg hC (by linarith only [ht] : 0 ≤ 1+t)) (Real.exp_pos (-t)).le]
  · have hPderiv : HasDerivAt P (deriv P w) w :=
      (hasDerivAt_kacEval ξ n w).differentiableAt.hasDerivAt
    have hd := ((hasDerivAt_sech_reciprocal t).mul
      (hPderiv.comp t (hasDerivAt_tanh_reciprocal t))).deriv
    change deriv (kacSechEval ξ n) t=(-w)*s*P w+s*(deriv P w*s^2) at hd
    rw [hd]
    have h₁ : |(-w)*s*P w| ≤ s*H := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hw₀,abs_of_nonneg hs₀]
      exact (mul_le_mul_of_nonneg_left hP (mul_nonneg hw₀ hs₀)).trans
        (by rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg hs₀ hH) hw₁.le)
    have h₂ : |s*(deriv P w*s^2)| ≤ 12*(s*H) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hs₀,abs_of_nonneg (sq_nonneg s),hsquare,
        show 1-w^2=(1+w)*(1-w) by ring,
        show |deriv P w| * ((1+w)*(1-w))=(1+w)*((1-w)*|deriv P w|) by ring]
      calc
        _ ≤ s*(2*(6*H)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith only [hw₁]) hD
            (mul_nonneg (sub_nonneg.mpr hw₁.le) (abs_nonneg _)) (by norm_num)) hs₀
        _ = _ := by ring
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith only [hscale]))

end KacLimitSet2611
