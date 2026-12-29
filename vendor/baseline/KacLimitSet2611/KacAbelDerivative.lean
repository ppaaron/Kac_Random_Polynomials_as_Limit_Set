import KacLimitSet2611.KacPrefixApproximation
import KacLimitSet2611.TruncatedSeriesBounds
import KacLimitSet2611.GaussianPairIntensityDecay
import KacLimitSet2611.WienerHopfDensity

/-! Abel summation bounds both the value and first derivative of the
normalized finite section in terms of the coefficient prefix error. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem mul_geom_sum_eq_sub_pow (x : ℝ) (n : ℕ) :
    (1-x)*(∑ j ∈ Finset.range n,x^j)=1-x^n := by
  rw [←neg_sub x 1,neg_mul,mul_comm (x-1),geom_sum_mul,neg_sub]

private theorem mul_sum_nat_succ_mul_pow (x : ℝ) (n : ℕ) :
    (1-x)*(∑ j ∈ Finset.range n,((j:ℝ)+1)*x^j) =
      (∑ j ∈ Finset.range n,x^j)-(n:ℝ)*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

private theorem mul_sq_sum_nat_succ_mul_pow_le_one {x : ℝ} (hx : 0≤x) (h₁ : x≤1) (n : ℕ) :
    (1-x)^2*(∑ j ∈ Finset.range n,((j:ℝ)+1)*x^j)≤1 := by
  calc
    _ = (1-x)*((1-x)*(∑ j ∈ Finset.range n,((j:ℝ)+1)*x^j)) := by ring
    _ ≤ (1-x)*(∑ j ∈ Finset.range n,x^j) := by
      rw [mul_sum_nat_succ_mul_pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx _)))
        (sub_nonneg.mpr h₁)
    _ ≤ _ := by rw [mul_geom_sum_eq_sub_pow]; exact sub_le_self _ (pow_nonneg hx _)

private theorem mul_nat_mul_pow_pred_le_one {x : ℝ} (hx : 0≤x) (hy : x≤1) (n : ℕ) :
    (1-x)*((n:ℝ)*x^(n-1))≤1 := by
  have hterm : (n:ℝ)*x^(n-1) ≤∑ j ∈ Finset.range n,x^j := by
    calc
      _ = ∑ _ ∈ Finset.range n,x^(n-1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj => pow_le_pow_of_le_one hx hy (by
        have hh := Finset.mem_range.mp hj
        omega))
  exact (mul_le_mul_of_nonneg_left hterm (sub_nonneg.mpr hy)).trans
    (by rw [mul_geom_sum_eq_sub_pow]; exact sub_le_self _ (pow_nonneg hx _))

theorem mul_abs_deriv_kacEval_le_of_abs_prefix {ξ : ℕ → ℝ} {n : ℕ} {H x : ℝ}
    (hx : x∈Icc 0 1) (hH : 0≤H) (h : ∀ k ≤ n+1, |∑ j ∈ Finset.range k,ξ j|≤H) :
    (1-x)*|deriv (kacEval ξ n) x|≤3*H := by
  let S (k : ℕ) : ℝ := ∑ j ∈ Finset.range k,ξ j
  let B (t : ℝ) := ∑ j ∈ Finset.range n,t^j*S (j+1)
  let D := ∑ j ∈ Finset.range n,((j:ℝ)*x^(j-1))*S (j+1)
  let a := (n:ℝ)*x^(n-1)
  have hB : HasDerivAt B D x := by
    exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j x).mul_const (S (j+1)))
  have he := ((hasDerivAt_pow n x).mul_const (S (n+1))).add (((hasDerivAt_id x).const_sub 1).mul hB)
  have hd : deriv (kacEval ξ n) x=a*S (n+1)-B x+(1-x)*D := by
    have hh : (fun t : ℝ => t^n*S (n+1)+(1-t)*B t)=kacEval ξ n := funext (fun t => (kacEval_abel_eq ξ n t).symm)
    have hf := he.deriv
    change deriv (fun t : ℝ => t^n*S (n+1)+(1-t)*B t) x= _ at hf
    rw [hh] at hf
    rw [hf]
    simp only [id_eq, a]
    ring
  have ha : 0≤a := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)
  have hh₁ : (1-x)*(a*|S (n+1)|) ≤ H := by
    calc
      _ ≤ (1-x)*(a*H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ le_rfl) ha)
        (sub_nonneg.mpr hx.2)
      _ = ((1-x)*a)*H := by ring
      _ ≤ H := mul_le_of_le_one_left hH (mul_nat_mul_pow_pred_le_one hx.1 hx.2 n)
  have hB' : |B x|≤H*(∑ j ∈ Finset.range n,x^j) := by
    unfold B
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _),mul_comm H]
    exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_le_succ (Finset.mem_range.mp hj).le)) (pow_nonneg hx.1 _)
  have hh₂ : (1-x)*|B x|≤H := by
    apply (mul_le_mul_of_nonneg_left hB' (sub_nonneg.mpr hx.2)).trans
    rw [mul_left_comm, mul_geom_sum_eq_sub_pow]
    exact mul_le_of_le_one_right hH (sub_le_self _ (pow_nonneg hx.1 _))
  have hD : |D|≤H*(∑ j ∈ Finset.range n,((j:ℝ)+1)*x^j) := by
    unfold D
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_succ,Nat.add_sub_cancel]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j ∈ Finset.range n, H*(((j:ℝ)+1)*x^j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hcoeff : 0 ≤ ((j:ℝ)+1)*x^j :=
            mul_nonneg (by positivity) (pow_nonneg hx.1 _)
          rw [abs_mul,abs_of_nonneg hcoeff,mul_comm H]
          apply mul_le_mul_of_nonneg_left _ hcoeff
          have hh := Finset.mem_range.mp hj
          exact h _ (by omega)
        _ = H*(∑ j ∈ Finset.range n,((j:ℝ)+1)*x^j) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self n)))
          (fun j _ _ => mul_nonneg (by positivity) (pow_nonneg hx.1 j))) hH
  have hh₃ : (1-x)^2*|D|≤H := by
    apply (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hH (mul_sq_sum_nat_succ_mul_pow_le_one hx.1 hx.2 n)
  have htri : |deriv (kacEval ξ n) x|≤ a*|S (n+1)|+|B x|+(1-x)*|D| := by
    rw [hd]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact add_le_add ((abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg ha])) le_rfl
  refine (mul_le_mul_of_nonneg_left htri (sub_nonneg.mpr hx.2)).trans ?_
  rw [show (1-x)*(a*|S (n+1)|+|B x|+(1-x)*|D|) =
    (1-x)*(a*|S (n+1)|)+(1-x)*|B x|+(1-x)^2*|D| by ring]
  linarith only [hh₁,hh₂,hh₃]

noncomputable def kacSechEval (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Real.cosh t)⁻¹*kacEval ξ n (Real.tanh t)

theorem kacSechEval_value_and_deriv_le_of_abs_prefix {ξ : ℕ → ℝ} {n : ℕ} {H t : ℝ}
    (ht : 0≤t) (hH : 0≤H) (h : ∀ k ≤ n+1, |∑ j ∈ Finset.range k,ξ j|≤H) :
    |kacSechEval ξ n t|≤2*H*Real.exp (-t) ∧
    |deriv (kacSechEval ξ n) t|≤14*H*Real.exp (-t) := by
  let w := Real.tanh t
  let s := (Real.cosh t)⁻¹
  let P := kacEval ξ n
  have hw₀ : 0≤w := by simpa only [w,Real.tanh_zero] using real_tanh_strictMono.monotone ht
  have hw₁ : w≤1 := (Real.tanh_lt_one _).le
  have hs₀ : 0 ≤ s := (inv_pos.mpr (Real.cosh_pos t)).le
  have hs : s ≤ 2*Real.exp (-t) := by
    simpa only [abs_of_nonneg ht] using inv_cosh_le_exp_abs t
  have hP := abs_kacEval_le_of_abs_prefix (show w∈Icc 0 1 from ⟨hw₀,hw₁⟩) h
  have hD := mul_abs_deriv_kacEval_le_of_abs_prefix (show w∈Icc 0 1 from ⟨hw₀,hw₁⟩) hH h
  have he : s^2=1-w^2 := by
    change ((Real.cosh t)⁻¹)^2 = 1-Real.tanh t^2
    linarith only [tanh_sq_add_sech_sq t]
  constructor
  · change |s*P w|≤_
    rw [abs_mul,abs_of_nonneg hs₀]
    exact (mul_le_mul hs hP (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have hPderiv : HasDerivAt P (deriv P w) w :=
      (hasDerivAt_kacEval ξ n w).differentiableAt.hasDerivAt
    have hcomp := hPderiv.comp t (hasDerivAt_tanh_reciprocal t)
    have hd := ((hasDerivAt_sech_reciprocal t).mul hcomp).deriv
    change deriv (kacSechEval ξ n) t= -w*s*P w+s*(deriv P w*s^2) at hd
    rw [hd]
    have ha : |(-w)*s*P w| ≤ s*H := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hw₀,abs_of_nonneg hs₀]
      exact (mul_le_mul_of_nonneg_left hP (mul_nonneg hw₀ hs₀)).trans
        (by rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg hs₀ hH) hw₁)
    have hb : |s*(deriv P w*s^2)| ≤ s*(6*H) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hs₀,abs_of_nonneg (sq_nonneg s),he,
        show 1-w^2=(1+w)*(1-w) by ring]
      apply mul_le_mul_of_nonneg_left _ hs₀
      rw [show |deriv P w| *((1+w)*(1-w))=(1+w)*((1-w)* |deriv P w|) by ring]
      exact (mul_le_mul (show 1+w≤2 by linarith only [hw₁]) hD
        (mul_nonneg (sub_nonneg.mpr hw₁) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hs hH]))

end KacLimitSet2611
