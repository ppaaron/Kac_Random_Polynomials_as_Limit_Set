import KacChapterSeven.BoundarySites

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem middle_bounds {x : ℝ} {n : ℕ} (hx : x ∈ Icc (0:ℝ) 1)
    (ht : 16 ≤ Real.log n) (he : x ∉ endRegions n) :
    2*(Real.log n)^4 < -Real.log x*n ∧
    2*(-Real.log x)*(Real.log n)^12 < 1 ∧
    ∃ t ∈ Icc (0:ℝ) (Real.log n), logPoint t = x := by
  have ha : 2*(Real.log n)^4 < -Real.log x*n := lt_of_not_ge (fun h => he ⟨hx,Or.inl h⟩)
  have hb : 2*(-Real.log x)*(Real.log n)^12 < 1 := lt_of_not_ge (fun h => he ⟨hx,Or.inr h⟩)
  have ho : 1 ≤ Real.log n := by linarith
  have hh : 1 < 2*(Real.log n)^4 := by linarith [one_le_pow₀ ho (n:=4)]
  have hw : 0 < -Real.log x := pos_of_mul_pos_left (by linarith only [ha,hh])
    (Nat.cast_nonneg _)
  have hx' : 0 < x := hx.1.lt_of_ne (fun h => by rw [←h,Real.log_zero] at hw; linarith)
  have hv : -Real.log x ≤ 1 := by
    have h₁ := one_le_pow₀ ho (n:=12)
    nlinarith only [hb,h₁,hw]
  have h₀ : 0 < (n:ℝ) := by
    by_contra! hu
    have h : (n:ℝ) = 0 := le_antisymm hu (Nat.cast_nonneg _)
    rw [h,Real.log_zero] at ht
    norm_num at ht
  have h₁ := Real.log_nonneg (hh.le.trans ha.le)
  rw [Real.log_mul hw.ne' h₀.ne'] at h₁
  refine ⟨ha,hb,-Real.log (-Real.log x),⟨neg_nonneg.mpr (Real.log_nonpos hw.le hv),by linarith⟩,?_⟩
  rw [logPoint,neg_neg,Real.exp_log hw,neg_neg,Real.exp_log hx']

theorem middle_annulus {n : ℕ} {ρ t : ℝ} (hr : 0 < ρ) (hρ : ρ ≤ 1)
    (ht : 16 ≤ Real.log n) (hh : 3 ≤ Real.log (Real.log n))
    (hx : logPoint t ∈ Icc (0:ℝ) 1) (he : logPoint t ∉ endRegions n) :
    ∃ p : ℕ, inAnnulusRange n p ρ ∧ |(p:ℝ)*Real.log 2 - t| ≤ 1 ∧ logPoint t ∈ annulusZone p := by
  obtain ⟨ha,hb,_⟩ := middle_bounds hx ht he
  rw [logPoint,Real.log_exp,neg_neg] at ha hb
  let T := Real.log n
  have hT : 16 ≤ T := ht
  have ho : 1 ≤ T := by linarith
  have hw : Real.exp (-t) ≤ 3*originWidth (Real.log T) := by
    rw [originWidth,mul_one_div,le_div_iff₀ (by change 3 ≤ Real.log T at hh; positivity)]
    have hl : 16*Real.log T ≤ T^12 :=
      (mul_le_mul hT (Real.log_le_self (by linarith : 0 ≤ T))
        (Real.log_nonneg ho) (by linarith)).trans (by
          rw [←sq]; exact pow_le_pow_right₀ ho (by decide))
    change 2*Real.exp (-t)*T^12 < 1 at hb
    linarith only [hb,mul_le_mul_of_nonneg_left hl (Real.exp_pos (-t)).le]
  obtain ⟨p,hp,hp',h₁,h₂⟩ := annulus_geometry hh (Real.exp_pos _) hw
  refine ⟨p,⟨hp,hp',?_⟩,?_,?_⟩
  · have hg : (gridCap ρ n:ℝ) ≤ T :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ*Real.log n/8)).le.trans (by
        unfold T; linarith only [ht,mul_le_of_le_one_left (Real.log_natCast_nonneg n) hρ])
    have hl : 16*T ≤ T^4 := by
      apply le_trans (show 16*T ≤ T^2 by nlinarith)
      exact pow_le_pow_right₀ ho (by decide)
    rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
    have hs := mul_le_mul_of_nonneg_right (show 16*(gridCap ρ n:ℝ) ≤ T^4 by linarith)
      (by positivity : 0 ≤ (2:ℝ)^p)
    change 2*T^4 < _ at ha
    linarith only [hs,mul_lt_mul_of_pos_right ha (by positivity : 0 < (2:ℝ)^p),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n)]
  · have h := Real.log_nonneg h₁
    have h' := Real.log_le_log (by positivity) h₂
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at h h'
    exact abs_le.mpr (by constructor <;> linarith [Real.log_two_lt_d9])
  exact ⟨Real.exp (-t),⟨(div_le_iff₀ (by positivity)).mpr h₁,
    (le_div_iff₀ (by positivity)).mpr h₂⟩,rfl⟩

end KacChapterSeven
