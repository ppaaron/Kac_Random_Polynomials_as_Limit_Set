import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib

/-! Smooth interval indicators with a uniform third-derivative bound
after rescaling. These are the test functions for scalar normal approximation. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem iteratedDeriv_comp_affine_of_smooth {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (a b : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => f (a*x+b)) =
      fun x => a^k*iteratedDeriv k f (a*x+b) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      funext x
      have hx := ((hasDerivAt_id x).const_mul a).add_const b
      have hd := (((hf (k+1)).differentiable_iteratedDeriv' k) (a*x+b)).hasDerivAt
      have hg := (hd.comp x hx).const_mul (a^k)
      have hEq :
          deriv (fun y => a^k*iteratedDeriv k f (a*y+b)) x =
            a^k*(deriv (iteratedDeriv k f) (a*x+b)*a) := by simpa only [Function.comp_apply,id_eq,mul_one] using hg.deriv
      rw [hEq,iteratedDeriv_succ,pow_succ]
      ring

theorem exists_bound_iteratedDeriv_smoothCDFBase :
    ∃ B > (0:ℝ), ∀ x : ℝ, |iteratedDeriv 3 (fun y => 1-Real.smoothTransition y) x|≤B := by
  let f (x : ℝ) := 1-Real.smoothTransition x
  let U (x : ℝ) := |iteratedDeriv 3 f x|
  have hf (n : ℕ) : ContDiff ℝ n f := contDiff_const.sub (Real.smoothTransition.contDiff (n:=n))
  have hU : Continuous U := ((hf 3).continuous_iteratedDeriv' 3).abs
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hU.continuousOn
  let B := U z+1
  have hb : 0 < B := by unfold B U; positivity
  refine ⟨B,hb,?_⟩
  intro x
  by_cases hx : x∈Icc (0:ℝ) 1
  · change U x≤B
    exact (hmax hx).trans (le_add_of_nonneg_right zero_le_one)
  have hx' : x < 0 ∨ 1 < x := not_and_or.mp hx |>.imp lt_of_not_ge lt_of_not_ge
  have hzero : iteratedDeriv 3 f x=0 := by
    rcases hx' with h | h
    · have he : f=ᶠ[𝓝 x] (fun _ : ℝ => (1:ℝ)) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        simp [f,Real.smoothTransition.zero_of_nonpos (show y≤0 from hy.le)]
      simpa only [iteratedDeriv_const,OfNat.ofNat_ne_zero,if_false] using he.iteratedDeriv_eq 3
    · have he : f=ᶠ[𝓝 x] (fun _ : ℝ => (0:ℝ)) := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        simp [f,Real.smoothTransition.one_of_one_le (show 1≤y from hy.le)]
      simpa using he.iteratedDeriv_eq 3
  change |iteratedDeriv 3 f x|≤B
  rw [hzero,abs_zero]
  exact hb.le

noncomputable def smoothCDFCutoff (z e x : ℝ) : ℝ :=
  1-Real.smoothTransition ((x-z)/e)

theorem contDiff_smoothCDFCutoff (z e : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (smoothCDFCutoff z e) := by
  unfold smoothCDFCutoff
  fun_prop

theorem smoothCDFCutoff_bounds (z e x : ℝ) :
    0 ≤ smoothCDFCutoff z e x ∧ smoothCDFCutoff z e x ≤ 1 := by
  unfold smoothCDFCutoff
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem smoothCDFCutoff_one_of_le {z e x : ℝ} (he : 0 < e) (hx : x ≤ z) :
    smoothCDFCutoff z e x=1 := by
  rw [smoothCDFCutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le),sub_zero]

theorem smoothCDFCutoff_zero_of_le {z e x : ℝ} (he : 0 < e) (hx : z+e≤x) :
    smoothCDFCutoff z e x=0 := by
  have h : 1≤(x-z)/e := (le_div_iff₀ he).mpr (by linarith only [hx])
  rw [smoothCDFCutoff,Real.smoothTransition.one_of_one_le h,sub_self]

theorem exists_uniform_smoothCDFCutoff_third_bound :
    ∃ B > (0:ℝ), ∀ (z e : ℝ), 0 < e →
      ∀ x : ℝ, |iteratedDeriv 3 (smoothCDFCutoff z e) x|≤B/e^3 := by
  obtain ⟨B,hB,h⟩ := exists_bound_iteratedDeriv_smoothCDFBase
  refine ⟨B,hB,?_⟩
  intro z e he x
  let f (x : ℝ) := 1-Real.smoothTransition x
  have hf (n : ℕ) : ContDiff ℝ n f := contDiff_const.sub (Real.smoothTransition.contDiff (n:=n))
  have hz : smoothCDFCutoff z e=fun y => f (e⁻¹*y-z/e) := by
    funext y
    unfold smoothCDFCutoff f
    congr 2
    ring
  rw [hz,show (fun y => f (e⁻¹*y-z/e))=(fun y => f (e⁻¹*y+(-z/e))) by
    funext y; congr 1; ring,iteratedDeriv_comp_affine_of_smooth hf]
  rw [abs_mul,abs_pow,abs_of_pos (inv_pos.mpr he),inv_pow]
  refine (mul_le_mul_of_nonneg_left (h _) (by positivity)).trans_eq ?_
  ring

end KacLimitSet2611

