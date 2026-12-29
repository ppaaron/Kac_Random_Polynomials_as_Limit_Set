import KacLimitSet2611.KacIntervalParity
import KacLimitSet2611.KacAffineSqrtPrefixC1

/-! A fixed power saving in prefix length gives a uniform exponential
comparison in the forward logarithmic coordinate. -/
open Filter Finset
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem kacSignedIntervalDifference_zero_eq_prefix (x g : ℕ → ℝ) (σ : ℝ) (k : ℕ) :
    kacSignedIntervalDifference x g σ 0 k=kacSignedPrefixDifference x g σ k := by
  simp only [kacSignedIntervalDifference,kacSignedPrefixDifference,Nat.Ico_zero_eq_range]

theorem exists_signed_prefix_power_bound_of_eventually
    {x g : ℕ → ℝ} {a : ℝ} (ha : 0≤a)
    (h : ∀ᶠ k : ℕ in atTop, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference x g σ k|≤2*(k:ℝ)^a) :
    ∃ C > (0:ℝ), ∀ k : ℕ, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference x g σ k|≤C*((k:ℝ)+1)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let w (k : ℕ) := ((k:ℝ)+1)^a
  let b (k : ℕ) := max (|kacSignedPrefixDifference x g 1 k|)
      (|kacSignedPrefixDifference x g (-1) k|)/w k
  let D := ∑ k∈range N,b k
  have hw (k : ℕ) : 0<w k := Real.rpow_pos_of_pos (by positivity) _
  have hb (k : ℕ) : 0≤b k := div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (hw k).le
  have hD : 0≤D := Finset.sum_nonneg (fun k _ => hb k)
  refine ⟨2+D,by linarith only [hD],?_⟩
  intro k σ hσ
  by_cases hk : k<N
  · have h₁ : |kacSignedPrefixDifference x g σ k| ≤ b k*w k := by
      have he : b k*w k =
          max (|kacSignedPrefixDifference x g 1 k|) (|kacSignedPrefixDifference x g (-1) k|) :=
        div_mul_cancel₀ _ (hw k).ne'
      rw [he]
      rcases (abs_eq (show 0≤(1:ℝ) by norm_num)).mp hσ with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h₂ : b k≤D := Finset.single_le_sum (fun j _ => hb j) (mem_range.mpr hk)
    exact h₁.trans (mul_le_mul_of_nonneg_right (h₂.trans (by linarith)) (hw k).le)
  · have h₁ := hN k (le_of_not_gt hk) σ hσ
    have h₂ : (k:ℝ)^a≤w k :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) ha
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) (hw k).le))

theorem kacSechEval_sub_C1_le_of_power_prefix
    {x g : ℕ → ℝ} {n : ℕ} {C η t : ℝ} (hC : 0≤C)
    (hη : 0≤η) (hη' : η≤1/2) (ht : 0≤t)
    (h : ∀ k ≤ n+1, |∑ i∈range k,(x i-g i)|≤C*((k:ℝ)+1)^(1/2-η)) :
    |kacSechEval x n t-kacSechEval g n t|≤294*C*Real.exp (-η*t) ∧
      |deriv (kacSechEval x n) t-deriv (kacSechEval g n) t|≤294*C*Real.exp (-η*t) := by
  let U := C*Real.exp (t/2)
  let E := C*Real.exp (-η*t)
  have hU : 0≤U := mul_nonneg hC (Real.exp_pos _).le
  have hE : 0≤E := mul_nonneg hC (Real.exp_pos _).le
  have hf (k : ℕ) (hk : k≤n+1) : |∑ i∈range k,(x i-g i)|≤U+E*Real.sqrt ((k:ℝ)+1) := by
    let w := (k:ℝ)+1
    have hw : 1≤w := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hw₀ : 0 < w := zero_lt_one.trans_le hw
    have hW := h k hk
    by_cases hscale : w≤Real.exp t
    · have he : (Real.exp t)^(1/2:ℝ)=Real.exp (t/2) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos t),Real.log_exp]
        congr 1
        ring
      have hPow : w^(1/2-η)≤Real.exp (t/2) := calc
        _ ≤ w^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hw (sub_le_self _ hη)
        _ ≤ (Real.exp t)^(1/2:ℝ) := Real.rpow_le_rpow hw₀.le hscale (by norm_num)
        _ = _ := he
      exact hW.trans ((mul_le_mul_of_nonneg_left hPow hC).trans
        (le_add_of_nonneg_right (mul_nonneg hE (Real.sqrt_nonneg _))))
    · have hPow : w^(-η)≤Real.exp (-η*t) := calc
        _ ≤ (Real.exp t)^(-η) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos t) (le_of_not_ge hscale) (neg_nonpos.mpr hη)
        _ = _ := by rw [Real.rpow_def_of_pos (Real.exp_pos t),Real.log_exp,mul_comm]
      have he : w^(1/2-η)=w^(-η)*Real.sqrt w := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add hw₀]
        congr 1
        ring
      change _ ≤ C*w^(1/2-η) at hW
      refine hW.trans ?_
      rw [he,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left hU)
  obtain ⟨hv,hd⟩ := kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix ht hU hE hf
  have hrate : 14*U*Real.exp (-t)+280*E≤294*C*Real.exp (-η*t) := by
    have he : U*Real.exp (-t)=C*Real.exp (-t/2) := by
      unfold U
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    have hcomp : Real.exp (-t/2)≤Real.exp (-η*t) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hη' ht])
    have hr := mul_le_mul_of_nonneg_left hcomp hC
    rw [mul_assoc,he]
    change 14*(C*Real.exp (-t/2))+280*(C*Real.exp (-η*t))≤_
    linarith only [hr]
  exact ⟨hv.trans hrate,hd.trans hrate⟩

end KacLimitSet2611

