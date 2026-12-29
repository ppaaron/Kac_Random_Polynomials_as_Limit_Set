import KacSecondMomentLimitSet.FirstPrefixCrossing
import KacChapterSeven.SeriesProjection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem crossing_independent (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (t : ℝ) (j m : ℕ) :
    IndepFun ((firstRealPrefixCrossing X t j).indicator (realPrefixSum X j))
      (realPrefixSum (fun i => X (j+i)) m) P := by
  let U (ω : Ω) (i : Fin j) := X i.val ω
  let W (i : ℕ) (x : Fin j → ℝ) := extendFiniteCoefficients x i
  let C := firstRealPrefixCrossing W t j
  have hW (i : ℕ) : Measurable (W i) := measurable_extendFiniteCoefficients j i
  have hc : Measurable (C.indicator (realPrefixSum W j)) :=
    (measurable_realPrefixSum hW j).indicator (measurableSet_firstRealPrefixCrossing hW t j)
  have he (ω : Ω) (k : ℕ) (hk : k ≤ j) : realPrefixSum W k (U ω) = realPrefixSum X k ω := by
    apply Finset.sum_congr rfl
    intro i hi'
    have hij : i < j := (Finset.mem_range.mp hi').trans_le hk
    simp only [W,U,extendFiniteCoefficients,dif_pos hij]
  have hh : C.indicator (realPrefixSum W j) ∘ U =
      (firstRealPrefixCrossing X t j).indicator (realPrefixSum X j) := by
    funext ω
    have hp : U ω ∈ C ↔ ω ∈ firstRealPrefixCrossing X t j := by
      change (t ≤ |realPrefixSum W j (U ω)| ∧ ∀ k < j, |realPrefixSum W k (U ω)| < t) ↔ _
      rw [he ω j le_rfl]
      constructor
      · exact fun h => ⟨h.1,fun k hk => (he ω k hk.le) ▸ h.2 k hk⟩
      · exact fun h => ⟨h.1,fun k hk => (he ω k hk.le).symm ▸ h.2 k hk⟩
    rw [Function.comp_apply]
    by_cases h : U ω ∈ C
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hp.mp h),he ω j le_rfl]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hp.mpr h)]
  rw [← hh]
  exact (indep_iid_prefix_tail hm hi j).comp hc
    (Finset.measurable_sum (Finset.range m) fun i _ => (measurable_pi_apply i (X := fun _ : ℕ => ℝ)))

theorem crossing_energy (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (h2 : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0)
    {t : ℝ} (ht : 0 ≤ t) {j N : ℕ} (hj : j ≤ N) :
    P.real (firstRealPrefixCrossing X t j) * t^2 ≤
      ∫ ω, (firstRealPrefixCrossing X t j).indicator (fun x => realPrefixSum X N x ^ 2) ω ∂P := by
  let E := firstRealPrefixCrossing X t j
  let S := realPrefixSum X j
  let T := realPrefixSum (fun i => X (j+i)) (N-j)
  have he : MeasurableSet E := measurableSet_firstRealPrefixCrossing hm t j
  have ha : MemLp (E.indicator S) 2 P :=
    (memLp_finset_sum (Finset.range j) fun i _ => h2 i).indicator he
  have hb : MemLp T 2 P := memLp_finset_sum _ fun i _ => h2 (j+i)
  have hz : (∫ ω, T ω ∂P) = 0 := by
    unfold T realPrefixSum
    rw [integral_finset_sum _ (fun i _ => (h2 (j+i)).integrable (by norm_num))]
    simp [h0]
  have hx : (∫ ω, (E.indicator S * T) ω ∂P) = 0 := by
    rw [(crossing_independent hm hi t j (N-j)).integral_mul_eq_mul_integral ha.1 hb.1,hz,mul_zero]
  have hl : Integrable (fun ω => realPrefixSum X N ω ^ 2) P :=
    (memLp_finset_sum _ fun i _ => h2 i).integrable_sq
  have hmul : Integrable (E.indicator S * T) P := ha.integrable_mul hb
  have hle : ∀ ω, E.indicator (fun _ => t^2) ω + 2 * (E.indicator S * T) ω ≤
      E.indicator (fun x => realPrefixSum X N x ^ 2) ω := by
    intro ω
    have hsplit : realPrefixSum X N ω = S ω + T ω := by
      unfold S T realPrefixSum
      conv_lhs => rw [←Nat.add_sub_of_le hj]
      rw [Finset.sum_range_add]
    by_cases h : ω ∈ E
    · simp only [Pi.mul_apply,Set.indicator_of_mem h,hsplit]
      have hv := pow_le_pow_left₀ ht (show t ≤ |S ω| from h.1) 2
      rw [sq_abs] at hv
      nlinarith [sq_nonneg (T ω)]
    · simp [h]
  have h := integral_mono (((integrable_const (t^2)).indicator he).add (hmul.const_mul 2))
    (hl.indicator he) hle
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_const (t^2)).indicator he) (hmul.const_mul 2),
    integral_const_mul,hx,integral_indicator_const _ he,smul_eq_mul,mul_zero,add_zero] at h
  exact h

end KacChapterSeven
