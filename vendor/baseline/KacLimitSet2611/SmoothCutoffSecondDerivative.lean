import KacLimitSet2611.SmoothCDFCutoff

/-! Simultaneous derivative bounds for the fractional-moment smoothing test. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

private theorem exists_uniform_smoothCDFCutoff_second_bound :
    ∃ B > (0:ℝ), ∀ z e : ℝ, 0 < e →
      ∀ x : ℝ, |iteratedDeriv 2 (smoothCDFCutoff z e) x| ≤ B/e^2 := by
  let f (x : ℝ) := 1-Real.smoothTransition x
  let g (x : ℝ) := |iteratedDeriv 2 f x|
  have hf (n : ℕ) : ContDiff ℝ n f := contDiff_const.sub Real.smoothTransition.contDiff
  have hg : Continuous g := ((hf 2).continuous_iteratedDeriv' 2).abs
  obtain ⟨y,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hg.continuousOn
  let B := g y+1
  have hB : 0 < B := by dsimp [B,g]; positivity
  have hbase (u : ℝ) : |iteratedDeriv 2 f u| ≤ B := by
    by_cases hu : u∈Icc (0:ℝ) 1
    · exact (hmax hu).trans (le_add_of_nonneg_right zero_le_one)
    have hzero : iteratedDeriv 2 f u=0 := by
      rcases not_and_or.mp hu with h | h
      · have he : f=ᶠ[𝓝 u] (fun _ : ℝ => (1:ℝ)) := by
          filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with t ht
          simp [f,Real.smoothTransition.zero_of_nonpos (show t≤0 from ht.le)]
        simpa only [iteratedDeriv_const,OfNat.ofNat_ne_zero,if_false] using he.iteratedDeriv_eq 2
      · have he : f=ᶠ[𝓝 u] (fun _ : ℝ => (0:ℝ)) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with t ht
          simp [f,Real.smoothTransition.one_of_one_le (show 1≤t from ht.le)]
        simpa using he.iteratedDeriv_eq 2
    rw [hzero,abs_zero]
    exact hB.le
  refine ⟨B,hB,?_⟩
  intro z e he x
  have heq : smoothCDFCutoff z e = fun y => f (e⁻¹*y+(-z/e)) := by
    funext y
    unfold smoothCDFCutoff f
    congr 2
    ring
  rw [heq,iteratedDeriv_comp_affine_of_smooth hf,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr he),inv_pow]
  exact (mul_le_mul_of_nonneg_left (hbase _) (by positivity)).trans_eq (by ring)

theorem exists_uniform_smoothCDFCutoff_second_and_third_bound :
    ∃ B > (0:ℝ), ∀ z e : ℝ, 0 < e → e ≤ 1 → ∀ x : ℝ,
      |iteratedDeriv 2 (smoothCDFCutoff z e) x| ≤ B/e^3 ∧
      |iteratedDeriv 3 (smoothCDFCutoff z e) x| ≤ B/e^3 := by
  obtain ⟨B₂,h₂,hD₂⟩ := exists_uniform_smoothCDFCutoff_second_bound
  obtain ⟨B₃,h₃,hD₃⟩ := exists_uniform_smoothCDFCutoff_third_bound
  refine ⟨max B₂ B₃,h₂.trans_le (le_max_left _ _),?_⟩
  intro z e he he₁ x
  have hp : e^3 ≤ e^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) he₁
  exact ⟨(hD₂ z e he x).trans ((div_le_div_of_nonneg_left h₂.le (by positivity) hp).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))),
    (hD₃ z e he x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end KacLimitSet2611

