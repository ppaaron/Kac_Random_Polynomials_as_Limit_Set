import KacLimitSet2611.ZeroGrid

/-! Under a uniform derivative bound, a finite unit grid detects simultaneous
small values of a function and its derivative. -/
open Set

namespace KacLimitSet2611

theorem exists_unitGridPoint_small_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a x B δ : ℝ} {m : ℕ} (hx : x ∈ Icc a (a+1)) (hB : 0 ≤ B)
    (hmesh : B / ((m:ℝ)+1) ≤ δ)
    (hd : ∀ t ∈ Icc a (a+1), |deriv f t| ≤ B ∧ |deriv (deriv f) t| ≤ B)
    (hf₀ : |f x| ≤ δ) (hf₁ : |deriv f x| ≤ δ) :
    ∃ j : Fin (m+2), |f (unitGridPoint a m j)| ≤ 2*δ ∧
      |deriv f (unitGridPoint a m j)| ≤ 2*δ := by
  obtain ⟨j,hj⟩ := exists_unitGridPoint_near a m hx
  let y := unitGridPoint a m j
  have hy : y ∈ Icc a (a+1) := unitGridPoint_mem _ _ _
  have hdiff : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hscale : B*‖y-x‖ ≤ δ := by
    calc
      _ ≤ B*(1/((m:ℝ)+1)) := mul_le_mul_of_nonneg_left hj hB
      _ = B/((m:ℝ)+1) := by ring
      _ ≤ _ := hmesh
  have h₀ := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable (by norm_num) t)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hd t ht).1)
    (convex_Icc a (a+1)) hx hy
  have h₁ := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hdiff.differentiable (by norm_num) t)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hd t ht).2)
    (convex_Icc a (a+1)) hx hy
  have htri (u v : ℝ) : |u| ≤ |u-v|+|v| := by
    calc
      |u| = |(u-v)+v| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have h₀' : |f y-f x| ≤ δ := by simpa only [Real.norm_eq_abs] using h₀.trans hscale
  have h₁' : |deriv f y-deriv f x| ≤ δ := by
    simpa only [Real.norm_eq_abs] using h₁.trans hscale
  exact ⟨j, by linarith only [htri (f y) (f x),h₀',hf₀],
    by linarith only [htri (deriv f y) (deriv f x),h₁',hf₁]⟩

end KacLimitSet2611
