import KacLimitSet2611.GaussianEqualBlockNodes
import KacLimitSet2611.GaussianStationaryCounts
import KacLimitSet2611.GaussianZeroExponentialMoments

/-! Sign sums on the segmented grid converge to the weighted counts of
distinct zeros on the corresponding intervals. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def gaussianBlockWeightedCount (L : ℝ) (k : ℕ) (θ : Fin k → ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ b, θ b * gaussianIntervalZeroCount (blockGridStart L k b) (blockGridStart L k b+L/k) ω

theorem measurable_gaussianBlockWeightedCount (L : ℝ) (k : ℕ) (θ : Fin k → ℝ) :
    Measurable (gaussianBlockWeightedCount L k θ) := by
  unfold gaussianBlockWeightedCount
  exact Finset.measurable_sum _ (fun b _ => ((Measurable.of_discrete :
    Measurable (fun n : ℕ => (n:ℝ))).comp (measurable_gaussianIntervalZeroCount _ _)).const_mul _)

theorem equalBlockUniformNodes_eq_gridPoint (L : ℝ) (k n : ℕ) (b : Fin k) (j : Fin (n+2)) :
    equalBlockUniformNodes L k n (equalBlockNode k (n+1) (j,b)) =
      gaussianGridPoint (blockGridStart L k b) (blockGridStart L k b+L/k) n j.val := by
  rw [equalBlockUniformNodes_eq_shift,add_comm]
  have h := gaussianGridPoint_translate 0 (L/k) (blockGridStart L k b) n j.val
  simpa only [zero_add,add_comm (L/k),gaussianUniformNodes] using h.symm

theorem gaussianWeightedUniformGrid_eq_sum_block_signs (L : ℝ) (k n : ℕ)
    (θ : Fin k → ℝ) (ω : ℕ → ℝ) :
    let e := equalBlockCellEquiv k (n+1)
    let x := equalBlockUniformNodes L k n
    gaussianWeightedSignValue (fun i => x i.castSucc) (fun i => x i.succ)
        (fun i => θ (e.symm i).2) ω =
      ∑ b, θ b * gaussianGridSignCount (blockGridStart L k b) (blockGridStart L k b+L/k) n ω := by
  dsimp only
  let e := equalBlockCellEquiv k (n+1)
  let x := equalBlockUniformNodes L k n
  unfold gaussianWeightedSignValue
  rw [← e.sum_comp (fun i => if gaussianRegularProcess (x i.castSucc) ω*
    gaussianRegularProcess (x i.succ) ω<0 then θ (e.symm i).2 else 0)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let point (j : ℕ) := gaussianGridPoint (blockGridStart L k b) (blockGridStart L k b+L/k) n j
  let f (j : ℕ) := if gaussianRegularProcess (point j) ω *
    gaussianRegularProcess (point (j+1)) ω<0 then θ b else 0
  calc
    _ = ∑ i : Fin (n+1), f i.val := by
      apply Finset.sum_congr rfl
      intro i _
      change (if gaussianRegularProcess (x (e (i,b)).castSucc) ω*
        gaussianRegularProcess (x (e (i,b)).succ) ω<0 then θ b else 0) = f i.val
      rw [←equalBlockNode_castSucc k (n+1) (i,b),←equalBlockNode_succ k (n+1) (i,b)]
      simp only [x,equalBlockUniformNodes_eq_gridPoint,Fin.val_castSucc,Fin.val_succ,point,f]
    _ = ∑ j ∈ Finset.range (n+1), f j := Fin.sum_univ_eq_sum_range f (n+1)
    _ = _ := by
      simp only [gaussianGridSignCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Finset.mul_sum,mul_ite,mul_one,mul_zero,point,f]

theorem gaussianBlockGridStart_bounds {L : ℝ} (hL : 0<L) {k : ℕ} (hk : 0<k) (b : Fin k) :
    0≤blockGridStart L k b ∧ blockGridStart L k b+L/k≤L := by
  have hℓ := div_pos hL (Nat.cast_pos.mpr hk)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hℓ.le,?_⟩
  have hb : (b.val:ℝ)+1≤(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.isLt
  calc
    _ = ((b.val:ℝ)+1)*(L/k) := by unfold blockGridStart; ring
    _ ≤ (k:ℝ)*(L/k) := mul_le_mul_of_nonneg_right hb hℓ.le
    _ = L := by rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem integrable_exp_gaussianBlockWeightedCount {L : ℝ} (hL : 0<L)
    {k : ℕ} (hk : 0<k) (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b) :
    Integrable (fun ω => Real.exp (gaussianBlockWeightedCount L k θ ω)) gaussianCoefficientMeasure := by
  apply (integrable_exp_gaussianZeroCount L (∑ b, θ b)).mono'
    (measurable_gaussianBlockWeightedCount L k θ).exp.aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  unfold gaussianBlockWeightedCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  have h := gaussianBlockGridStart_bounds hL hk b
  apply mul_le_mul_of_nonneg_left _ (hθ b)
  change _ ≤ (gaussianIntervalZeroCount 0 L ω:ℝ)
  exact_mod_cast gaussianIntervalZeroCount_mono h.1 h.2 ω

theorem gaussianBlockWeightedCount_mgf_pos {L : ℝ} (hL : 0<L) {k : ℕ} (hk : 0<k)
    (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b) :
    0 < mgf (gaussianBlockWeightedCount L k θ) gaussianCoefficientMeasure 1 := by
  simp only [mgf,one_mul]
  have hi := integrable_exp_gaussianBlockWeightedCount hL hk θ hθ
  have h := integral_mono (integrable_const (1:ℝ)) hi (fun ω => by
    apply Real.one_le_exp
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (hθ b) (Nat.cast_nonneg _)))
  rw [integral_const,probReal_univ,one_smul] at h
  exact zero_lt_one.trans_le h

theorem tendsto_gaussianWeightedUniformGrid_mgf {L : ℝ} (hL : 0<L) {k : ℕ} (hk : 0<k)
    (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b) :
    Tendsto (fun n : ℕ => let x := equalBlockUniformNodes L k n
      mgf (gaussianWeightedSignValue (fun i => x i.castSucc) (fun i => x i.succ)
        (fun i => θ ((equalBlockCellEquiv k (n+1)).symm i).2)) gaussianCoefficientMeasure 1)
      atTop (𝓝 (mgf (gaussianBlockWeightedCount L k θ) gaussianCoefficientMeasure 1)) := by
  let a (b : Fin k) := blockGridStart L k b
  let z (b : Fin k) := a b+L/k
  let P (n : ℕ) (ω : ℕ → ℝ) := ∑ b, θ b*(gaussianGridSignCount (a b) (z b) n ω:ℝ)
  let S := ∑ b, θ b
  have he (n : ℕ) (ω : ℕ → ℝ) := gaussianWeightedUniformGrid_eq_sum_block_signs L k n θ ω
  simp only [mgf,one_mul,he]
  change Tendsto (fun n : ℕ => ∫ ω, Real.exp (P n ω) ∂gaussianCoefficientMeasure) atTop _
  have hlt (b : Fin k) : a b<z b := lt_add_of_pos_right _ (div_pos hL (Nat.cast_pos.mpr hk))
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => Real.exp (S*gaussianZeroCount L ω))
  · apply Eventually.of_forall
    intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.exp
    exact Finset.measurable_sum _ (fun b _ => ((Measurable.of_discrete :
      Measurable (fun j : ℕ => (j:ℝ))).comp (measurable_gaussianGridSignCount _ _ _)).const_mul _)
  · have h₁ : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ b : Fin k, ∀ n,
        gaussianGridSignCount (a b) (z b) n ω ≤ gaussianIntervalZeroCount (a b) (z b) ω :=
      ae_all_iff.mpr (fun b => gaussianGridSignCount_le_zeroCount_ae (hlt b).le)
    apply Eventually.of_forall
    intro n
    filter_upwards [h₁] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    dsimp only [P,S]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (hθ b)
    have h := gaussianBlockGridStart_bounds hL hk b
    change _ ≤ (gaussianIntervalZeroCount 0 L ω:ℝ)
    exact_mod_cast (hω b n).trans (gaussianIntervalZeroCount_mono h.1 h.2 ω)
  · exact integrable_exp_gaussianZeroCount L S
  · have h₂ := ae_all_iff.mpr (fun b : Fin k => gaussianGridSignCount_eventually_eq_ae (hlt b))
    filter_upwards [h₂] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr hω] with n hn
    dsimp only [P,gaussianBlockWeightedCount]
    congr 1
    exact Finset.sum_congr rfl (fun b _ => by rw [hn b])

end KacLimitSet2611
