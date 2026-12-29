import KacLimitSet2611.KacSquareRootDisk
import KacLimitSet2611.KacAbelDerivative

/-! A fixed-width interval in the hyperbolic coordinate fits in an
analytic disk scaled to its distance from the endpoint. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem tanh_sub_le_two_mul_distance {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    Real.tanh b-Real.tanh a ≤ 2*(1-Real.tanh a)*(b-a) := by
  have h₀ : 0≤Real.tanh a := by simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone ha
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      ‖deriv Real.tanh t‖≤2*(1-Real.tanh a) := by
    have h := real_tanh_strictMono.monotone ht.1
    have h₁ := (Real.tanh_lt_one t).le
    rw [(hasDerivAt_tanh_reciprocal t).deriv,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      show ((Real.cosh t)⁻¹)^2=(1-Real.tanh t)*(1+Real.tanh t) by
        nlinarith only [tanh_sq_add_sech_sq t]]
    refine (mul_le_mul (sub_le_sub_left h 1) (show 1+Real.tanh t≤2 by linarith only [h₁])
      (by linarith only [h,h₀]) (sub_nonneg.mpr (Real.tanh_lt_one a).le)).trans_eq (by ring)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_tanh_reciprocal t).differentiableAt) he (convex_Icc a b)
    (show a∈Icc a b from ⟨le_rfl,hab⟩) (show b∈Icc a b from ⟨hab,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (real_tanh_strictMono.monotone hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem abs_kacSechEval_le_of_many_short_cell_roots {ξ : ℕ → ℝ} {n k : ℕ} {a b H : ℝ}
    (ha : 0≤a) (hab : a≤b) (hlen : b-a≤1/8) (hH : 0≤H) (hP : kacPolynomial ξ n≠0)
    (hprefix : ∀ j≤n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H*Real.sqrt ((j:ℝ)+1))
    (hk : k ≤ realRootCount (kacPolynomial ξ n) (Icc (Real.tanh a) (Real.tanh b)))
    {t : ℝ} (ht : t∈Icc a b) :
    |kacSechEval ξ n t| ≤ (56*H)*(1/2:ℝ)^k := by
  let s := 1-Real.tanh a
  have hs : 0<s := sub_pos.mpr (Real.tanh_lt_one a)
  have htan : 0≤Real.tanh a := by simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone ha
  have hs₁ : s≤1 := by unfold s; linarith only [htan]
  have he : 1-s=Real.tanh a := by unfold s; ring
  have hlen' : Real.tanh b≤1-s+s/4 := by
    have h₁ := tanh_sub_le_two_mul_distance ha hab
    change Real.tanh b-Real.tanh a≤(2*s)*(b-a) at h₁
    have h₂ := mul_le_mul_of_nonneg_left hlen (show 0≤2*s by positivity)
    rw [he]
    linarith only [h₁,h₂]
  have hsub : Icc (Real.tanh a) (Real.tanh b) ⊆ Icc (1-s) (1-s+s/4) :=
    Icc_subset_Icc he.le hlen'
  have hθ : Real.tanh t∈Icc (Real.tanh a) (Real.tanh b) :=
    ⟨real_tanh_strictMono.monotone ht.1,real_tanh_strictMono.monotone ht.2⟩
  have h := sqrt_mul_abs_kacEval_le_by_local_rootCount hs hs₁ hH hP hprefix
    (hk.trans (realRootCount_mono _ hsub)) (hsub hθ)
  have hsech : (Real.cosh t)⁻¹≤2*Real.sqrt s := by
    apply (sq_le_sq₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    calc
      _ = (1-Real.tanh t)*(1+Real.tanh t) := by nlinarith only [tanh_sq_add_sech_sq t]
      _ ≤ s*2 := mul_le_mul (sub_le_sub_left hθ.1 _) (by linarith only [Real.tanh_lt_one t])
        (by linarith only [hθ.1,htan]) hs.le
      _ ≤ _ := by rw [mul_pow,Real.sq_sqrt hs.le]; linarith only [hs]
  rw [kacSechEval,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
  calc
    _ ≤ (2*Real.sqrt s)*|kacEval ξ n (Real.tanh t)| :=
      mul_le_mul_of_nonneg_right hsech (abs_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; nlinarith only [h]

end KacLimitSet2611

