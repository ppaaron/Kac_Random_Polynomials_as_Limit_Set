import KacChapterSeven.RepeatedTrials

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

/- The restart estimate of GaussianPowerBlockCoupling with a common block
length M for all blocks in the same window. -/
def trialMismatch (K M j : ℕ) : Set GaussianBlockSample :=
  ⋃ i : Fin (M), {ω |
    gaussianDegreeCenteredZeroCount (trialDegree K M j i:ℤ)
        (gaussianBlockWindow (M)) (gaussianBlockOriginal ω) ≠
      gaussianDegreeCenteredZeroCount (trialDegree K M j i:ℤ)
        (gaussianBlockWindow (M)) (trialRow K M j ω)}

theorem trial_mismatch_small :
    ∀ᶠ M in atTop, ∀ K j,
      gaussianBlockMeasure.real (trialMismatch K M j) ≤ (M:ℝ)^(-2:ℝ) := by
  obtain ⟨C,hC,hcomparison⟩ := exists_gaussianDegreeBlock_count_comparison_bound
  filter_upwards [eventually_gaussianBlock_restart_error_le_power C hC 3,
    tendsto_gaussianBlockWindow_atTop.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with M herror hL hM K j
  let L := gaussianBlockWindow M
  change 0 < L at hL
  let x := Real.log (M:ℝ)
  let w := gaussianBlockMargin M
  let s (j : ℕ) : ℤ := trialStart K M j
  let t (j : ℕ) : ℤ := trialEnd K M j
  let A (i : Fin M) : Set GaussianBlockSample :=
    {ω | gaussianDegreeCenteredZeroCount (trialDegree K M j i:ℤ) L (gaussianBlockOriginal ω) ≠
      gaussianDegreeCenteredZeroCount (trialDegree K M j i:ℤ) L
        (trialRow K M j ω)}
  have hK : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hLx : L ≤ x := sub_le_self _ (Real.sqrt_nonneg _)
  have hA (i : Fin M) : gaussianBlockMeasure.real (A i) ≤ Real.exp (-3*x) := by
    let h := M+i.val
    have hi : s j+(h:ℤ)=(trialDegree K M j i:ℤ) := by
      unfold h s trialDegree
      push_cast
      ring
    have hvalid : s j+(h:ℤ) ≤ t j := by
      rw [hi]
      change (trialDegree K M j i:ℤ) ≤ (trialEnd K M j:ℤ)
      exact_mod_cast (trialDegree_range K M j i).2.le
    have hab : -(L/2) < L/2 := by linarith
    have hb := hcomparison s t j h hvalid hab (L/2) (fun _ hx => abs_le.mpr hx)
    rw [hi] at hb
    have hEq : gaussianBlockMeasure.real (A i) ≤ C*(1+L^2)*Real.exp (-(h:ℝ)*Real.exp (-L)/3) := by
      have hlen : L/2- -(L/2)=L := by ring
      rw [hlen,show -2*(L/2)= -L by ring] at hb
      apply le_trans _ hb
      apply measureReal_mono _ (measure_ne_top gaussianBlockMeasure _)
      intro ω hω hEq
      apply hω
      exact congrArg (Nat.cast : ℕ → ℝ) hEq
    have hhe : Real.exp w ≤ (h:ℝ)*Real.exp (-L) := by
      have hle : (M:ℝ) ≤ h := by exact_mod_cast (show M ≤ h by unfold h; omega)
      have hh := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-L)).le
      have hLw : -L=w-Real.log (M:ℝ) := by unfold L gaussianBlockWindow w; ring
      rw [hLw,Real.exp_sub,Real.exp_log hK] at hh
      have he : (M:ℝ)*(Real.exp w/(M:ℝ))=Real.exp w := by field_simp [hK.ne']
      rw [hLw,Real.exp_sub,Real.exp_log hK]
      rwa [he] at hh
    have hsq := pow_le_pow_left₀ hL.le hLx 2
    have herr : C*(1+L^2)*Real.exp (-(h:ℝ)*Real.exp (-L)/3) ≤
        C*(1+x^2)*Real.exp (-Real.exp w/3) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC)
      · exact Real.exp_le_exp.mpr (by linarith only [hhe])
      · exact (Real.exp_pos _).le
      · positivity
    exact hEq.trans (herr.trans herror)
  change gaussianBlockMeasure.real (⋃ i, A i) ≤ _
  calc
    _ ≤ ∑ i, gaussianBlockMeasure.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _ : Fin M, Real.exp (-3*x) := Finset.sum_le_sum (fun i _ => hA i)
    _ = (M:ℝ)^(-2:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.rpow_def_of_pos hK]
      conv_lhs => rw [←Real.exp_log hK,←Real.exp_add]
      congr 1
      dsimp only [x]
      ring

end KacChapterSeven
