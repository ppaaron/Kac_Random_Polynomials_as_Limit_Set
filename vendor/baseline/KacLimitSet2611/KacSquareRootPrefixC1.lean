import KacLimitSet2611.KacSquareRootDisk
import KacLimitSet2611.KacAbelDerivative
import Mathlib.Analysis.Complex.Liouville

/-! A square-root bound on all prefix sums controls the normalized value
and derivative at every nonnegative logarithmic coordinate. -/
open Set Metric Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem kacEval_value_deriv_scaled_le_of_sqrt_prefix {ξ : ℕ → ℝ} {n : ℕ} {s H : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hH : 0 ≤ H)
    (hprefix : ∀ k ≤ n+1, |∑ i∈range k,ξ i|≤H*Real.sqrt ((k:ℝ)+1)) :
    Real.sqrt s*|kacEval ξ n (1-s)| ≤ 28*H ∧
      s*(Real.sqrt s*|deriv (kacEval ξ n) (1-s)|) ≤ 56*H := by
  let w : ℝ := 1-s
  let F (z : ℂ) := (Real.sqrt s:ℂ)*kacComplexEval ξ n z
  have hD (z : ℂ) : HasDerivAt F
      ((Real.sqrt s:ℂ)*∑ j∈range (n+1), (ξ j:ℂ)*(j:ℂ)*z^(j-1)) z := by
    have hw : HasDerivAt (kacComplexEval ξ n)
        (∑ j∈range (n+1), (ξ j:ℂ)*(j:ℂ)*z^(j-1)) z := by
      unfold kacComplexEval
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      simpa only [mul_assoc] using (hasDerivAt_pow j z).const_mul (ξ j:ℂ)
    exact hw.const_mul _
  have hd : Differentiable ℂ F := fun z => (hD z).differentiableAt
  have hbound {z : ℂ} (hz : ‖z-(w:ℂ)‖ ≤ s/2) : ‖F z‖ ≤ 28*H := by
    have h := sqrt_mul_norm_kacLocalDisk_le_of_sqrt_prefix hs hs₁ hH hprefix hz
    change Real.sqrt s*‖kacComplexEval ξ n ((w:ℂ)+(z-(w:ℂ)))‖≤_ at h
    rw [show (w:ℂ)+(z-(w:ℂ))=z by ring] at h
    simpa only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have hval : ‖F (w:ℂ)‖≤28*H := hbound (by rw [sub_self,norm_zero]; positivity)
  have hder : ‖deriv F (w:ℂ)‖ ≤ (28*H)/(s/2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      hd.differentiableOn.diffContOnCl (fun z hz => hbound (by simpa only [dist_eq_norm] using (mem_sphere.mp hz).le))
  have hder' : deriv F (w:ℂ) = (Real.sqrt s : ℂ)*((deriv (kacEval ξ n) w : ℝ):ℂ) := by
    rw [(hD (w:ℂ)).deriv,(hasDerivAt_kacEval ξ n w).deriv]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  refine ⟨?_,?_⟩
  · simpa only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      kacComplexEval_ofReal,w] using hval
  · rw [hder',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real,Real.norm_eq_abs] at hder
    change s*(Real.sqrt s*|deriv (kacEval ξ n) w|) ≤ _
    calc
      _ ≤ s*((28*H)/(s/2)) := mul_le_mul_of_nonneg_left hder hs.le
      _ = _ := by field_simp [hs.ne']; ring

theorem kacSechEval_value_and_deriv_le_of_sqrt_prefix {ξ : ℕ → ℝ} {n : ℕ} {H t : ℝ}
    (ht : 0≤t) (hH : 0≤H)
    (h : ∀ k ≤ n+1, |∑ i∈range k,ξ i|≤H*Real.sqrt ((k:ℝ)+1)) :
    |kacSechEval ξ n t|≤56*H ∧ |deriv (kacSechEval ξ n) t|≤280*H := by
  let w := Real.tanh t
  let s := 1-w
  let c := (Real.cosh t)⁻¹
  let P := kacEval ξ n
  have hw₀ : 0≤w := by simpa only [w,Real.tanh_zero] using real_tanh_strictMono.monotone ht
  have hw₁ : w < 1 := Real.tanh_lt_one _
  have hs : 0 < s := sub_pos.mpr hw₁
  have hs₁ : s≤1 := sub_le_self _ hw₀
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.cosh_pos t).le
  have hc₂ : c^2 = s*(1+w) := by unfold c s w; nlinarith only [tanh_sq_add_sech_sq t]
  have h₂ : 1+w≤2 := by linarith only [hw₁]
  have hco : c≤2*Real.sqrt s := by
    apply (sq_le_sq₀ hc (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    rw [hc₂,mul_pow,Real.sq_sqrt hs.le]
    have h := mul_le_mul_of_nonneg_left h₂ hs.le
    nlinarith only [h,hs]
  have heq : 1-s=w := by unfold s; ring
  obtain ⟨hP,hD⟩ := kacEval_value_deriv_scaled_le_of_sqrt_prefix hs hs₁ hH h
  rw [heq] at hP hD
  have hV : c*|P w|≤56*H := calc
    _ ≤ (2*Real.sqrt s)*|P w| := mul_le_mul_of_nonneg_right hco (abs_nonneg _)
    _ ≤ _ := by nlinarith only [hP]
  constructor
  · change |c*P w|≤56*H
    rwa [abs_mul,abs_of_nonneg hc]
  ·
    have hPderiv : HasDerivAt P (deriv P w) w :=
      (hasDerivAt_kacEval ξ n w).differentiableAt.hasDerivAt
    have hcomp := hPderiv.comp t (hasDerivAt_tanh_reciprocal t)
    have hd := ((hasDerivAt_sech_reciprocal t).mul hcomp).deriv
    change deriv (kacSechEval ξ n) t= -w*c*P w+c*(deriv P w*c^2) at hd
    rw [hd]
    have ha : |(-w)*c*P w|≤56*H := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hw₀,abs_of_nonneg hc,mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hc (abs_nonneg _)) hw₁.le).trans hV
    have hb : |c*(deriv P w*c^2)|≤224*H := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (sq_nonneg c),hc₂]
      calc
        _ ≤ (2*Real.sqrt s)*(|deriv P w| * (s*2)) := by
          have hD' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hs.le) (abs_nonneg (deriv P w))
          exact mul_le_mul hco hD' (by positivity) (by positivity)
        _ ≤ _ := by nlinarith only [hD]
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

end KacLimitSet2611

