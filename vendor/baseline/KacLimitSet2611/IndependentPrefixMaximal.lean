import KacLimitSet2611.IndependentCenteredSums
import KacLimitSet2611.IidTail
import KacLimitSet2611.LindleyTransition

/-! Kolmogorov's finite maximal inequality, proved by disjoint first
crossings and independence of each remaining tail. -/
open MeasureTheory ProbabilityTheory Set Finset

namespace KacLimitSet2611

private def randomPrefixSum {Ω : Type*} (X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i∈range j, X i ω

private theorem measurable_randomPrefixSum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (j : ℕ) :
    Measurable (randomPrefixSum X j) :=
  Finset.measurable_sum _ (fun i _ => hX i)

private def firstPrefixCrossing {Ω : Type*} (X : ℕ → Ω → ℝ) (T : ℝ) (j : ℕ) : Set Ω :=
  {ω | T ≤ |randomPrefixSum X j ω| ∧ ∀ k < j, |randomPrefixSum X k ω| < T}

private theorem measurableSet_firstPrefixCrossing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (T : ℝ) (j : ℕ) :
    MeasurableSet (firstPrefixCrossing X T j) := by
  have hE : firstPrefixCrossing X T j =
      {ω | T ≤ |randomPrefixSum X j ω|} ∩
        ⋂ k, ⋂ (_ : k < j), {ω | |randomPrefixSum X k ω| < T} := by
    ext ω
    simp [firstPrefixCrossing]
  rw [hE]
  exact (measurableSet_le measurable_const (measurable_randomPrefixSum hX j).abs).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ : k<j =>
      measurableSet_lt (measurable_randomPrefixSum hX k).abs measurable_const)

private theorem indep_prefixCrossing_indicator_tailSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (T : ℝ) (j m : ℕ) :
    IndepFun ((firstPrefixCrossing X T j).indicator (randomPrefixSum X j))
      (randomPrefixSum (fun i => X (j+i)) m) μ := by
  let U (ω : Ω) (i : Fin j) := X i.val ω
  let V (ω : Ω) (i : ℕ) := X (j+i) ω
  let E : ℕ → (Fin j → ℝ) → ℝ := fun i a => extendFiniteCoefficients a i
  let F := (firstPrefixCrossing E T j).indicator (randomPrefixSum E j)
  let G (b : ℕ → ℝ) := ∑ i∈range m, b i
  have hE (i : ℕ) : Measurable (E i) := measurable_extendFiniteCoefficients j i
  have hF : Measurable F := (measurable_randomPrefixSum hE j).indicator
    (measurableSet_firstPrefixCrossing hE T j)
  have hG : Measurable G := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have h := (indep_iid_prefix_tail hX hi j).comp hF hG
  change IndepFun (F ∘ U) (G ∘ V) μ at h
  have hEq (ω : Ω) (k : ℕ) (hk : k ≤ j) : randomPrefixSum E k (U ω)=randomPrefixSum X k ω := by
    unfold randomPrefixSum
    apply Finset.sum_congr rfl
    intro i hi'
    have hlt : i < j := (mem_range.mp hi').trans_le hk
    simp only [E,extendFiniteCoefficients,dif_pos hlt,U]
  have hObs : F ∘ U = (firstPrefixCrossing X T j).indicator (randomPrefixSum X j) := by
    funext ω
    have he : U ω ∈ firstPrefixCrossing E T j ↔ ω ∈ firstPrefixCrossing X T j := by
      simp only [firstPrefixCrossing,mem_setOf_eq,hEq ω j le_rfl]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₁,fun k hk => (hEq ω k hk.le) ▸ h₂ k hk⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₁,fun k hk => (hEq ω k hk.le).symm ▸ h₂ k hk⟩
    change (firstPrefixCrossing E T j).indicator (randomPrefixSum E j) (U ω) =
      (firstPrefixCrossing X T j).indicator (randomPrefixSum X j) ω
    by_cases hω : ω ∈ firstPrefixCrossing X T j
    · rw [Set.indicator_of_mem (he.mpr hω),Set.indicator_of_mem hω,hEq ω j le_rfl]
    · rw [Set.indicator_of_notMem (fun h => hω (he.mp h)),Set.indicator_of_notMem hω]
  rwa [hObs] at h

private theorem firstCrossing_mul_measure_le_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, (∫ ω,X i ω ∂μ)=0)
    (hi : iIndepFun X μ) {j N : ℕ} (hj : j≤N) {T : ℝ} (hT : 0 ≤ T) :
    T^2*μ.real (firstPrefixCrossing X T j) ≤
      ∫ ω in firstPrefixCrossing X T j, (randomPrefixSum X N ω)^2 ∂μ := by
  let A := randomPrefixSum X j
  let B := randomPrefixSum (fun i => X (j+i)) (N-j)
  let E := firstPrefixCrossing X T j
  have hE : MeasurableSet E := measurableSet_firstPrefixCrossing hX T j
  have hA : MemLp A 2 μ := memLp_finite_sum_two h₂ _
  have hB : MemLp B 2 μ := memLp_finite_sum_two (fun i => h₂ (j+i)) _
  have hMean : (∫ ω, B ω ∂μ)=0 :=
    integral_finite_sum_eq_zero (fun i => (h₂ (j+i)).integrable (by norm_num)) (fun i => hm (j+i)) _
  have hInd : IndepFun (E.indicator A) B μ :=
    indep_prefixCrossing_indicator_tailSum hX hi T j (N-j)
  have hZero : (∫ ω in E, A ω*B ω ∂μ)=0 := by
    rw [← integral_indicator hE]
    have hEq : E.indicator (fun ω => A ω*B ω) = (fun ω => (E.indicator A) ω*B ω) := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [hEq,hInd.integral_fun_mul_eq_mul_integral (hA.indicator hE).aestronglyMeasurable
      hB.aestronglyMeasurable,hMean,mul_zero]
  have hSplit (ω : Ω) : randomPrefixSum X N ω=A ω+B ω := by
    unfold randomPrefixSum A B
    conv_lhs => rw [← Nat.add_sub_of_le hj]
    rw [Finset.sum_range_add]
    rfl
  have hBound : T^2*μ.real E ≤ ∫ ω in E, (A ω)^2 ∂μ := by
    have h := setIntegral_mono_on (integrable_const (T^2)) hA.integrable_sq.integrableOn hE
      (fun ω hω => by
        have hz : T ≤ |A ω| := hω.1
        exact (pow_le_pow_left₀ hT hz 2).trans_eq (sq_abs _))
    simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter,mul_comm] using h
  apply hBound.trans
  simp only [hSplit]
  have hP : Integrable (fun ω => A ω*B ω) μ := hA.integrable_mul hB
  have hI : Integrable (fun ω => (A ω)^2+2*(A ω*B ω)) (μ.restrict E) :=
    (hA.integrable_sq.add (hP.const_mul 2)).integrableOn
  have hAint : Integrable (fun ω => (A ω)^2) (μ.restrict E) := hA.integrable_sq.integrableOn
  have hBint : Integrable (fun ω => (B ω)^2) (μ.restrict E) := hB.integrable_sq.integrableOn
  have hMix : Integrable (fun ω => 2*(A ω*B ω)) (μ.restrict E) := (hP.const_mul 2).integrableOn
  have hEq : (fun ω => (A ω+B ω)^2) =
    (fun ω => (A ω)^2+2*(A ω*B ω)+(B ω)^2) := by funext ω; ring
  rw [hEq,integral_add hI hBint,integral_add hAint hMix,integral_const_mul,hZero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

theorem independent_centered_max_prefix_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, (∫ ω, X i ω ∂μ)=0)
    (hi : iIndepFun X μ) (N : ℕ) {T : ℝ} (hT : 0<T) :
    μ.real {ω | ∃ j ≤ N, T ≤ |∑ i∈range j,X i ω|} ≤
      (∑ i∈range N, ∫ ω,(X i ω)^2 ∂μ)/T^2 := by
  classical
  let E (j : Fin (N+1)) := firstPrefixCrossing X T j.val
  let W (ω : Ω) := (randomPrefixSum X N ω)^2
  let B : Set Ω := {ω | ∃ j ≤ N, T ≤ |randomPrefixSum X j ω|}
  have hE (j : Fin (N+1)) : MeasurableSet (E j) :=
    measurableSet_firstPrefixCrossing hX T j.val
  have hSub : B ⊆ ⋃ j, E j := by
    intro ω hω
    obtain ⟨j,hj,hbig⟩ := hω
    have he : ∃ k, T ≤ |randomPrefixSum X k ω| := ⟨j,hbig⟩
    let k := Nat.find he
    have hk : k ≤ N := (Nat.find_min' he hbig).trans hj
    refine mem_iUnion.mpr ⟨⟨k,by omega⟩,Nat.find_spec he,?_⟩
    intro i hi'
    exact lt_of_not_ge (Nat.find_min he hi')
  have hUnique (ω : Ω) (i j : Fin (N+1)) (hi' : ω∈E i) (hj' : ω∈E j) : i=j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((not_lt_of_ge hi'.1) (hj'.2 _ h))
    · exact h
    · exact False.elim ((not_lt_of_ge hj'.1) (hi'.2 _ h))
  have hW : Integrable W μ := (memLp_finite_sum_two h₂ (range N)).integrable_sq
  have hsum (ω : Ω) : (∑ j, (E j).indicator W ω) ≤ W ω := by
    by_cases he : ∃ j, ω∈E j
    · obtain ⟨j,hj⟩ := he
      rw [Finset.sum_eq_single j,Set.indicator_of_mem hj]
      · intro i _ h
        exact Set.indicator_of_notMem (fun hi' => h (hUnique ω i j hi' hj)) _
      · simp
    · simp only [Set.indicator_of_notMem (fun h => he ⟨_,h⟩),Finset.sum_const_zero]
      exact sq_nonneg _
  have hs (j : Fin (N+1)) : Integrable ((E j).indicator W) μ := hW.indicator (hE j)
  apply (le_div_iff₀ (sq_pos_of_pos hT)).2
  rw [mul_comm]
  change T^2*μ.real B ≤ _
  calc
    _ ≤ T^2*∑ j, μ.real (E j) := mul_le_mul_of_nonneg_left
      ((measureReal_mono hSub).trans (measureReal_iUnion_fintype_le _)) (sq_nonneg _)
    _ = ∑ j, T^2*μ.real (E j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j, ∫ ω,(E j).indicator W ω ∂μ := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_indicator (hE j)]
      exact firstCrossing_mul_measure_le_setIntegral hX h₂ hm hi (Nat.le_of_lt_succ j.isLt) hT.le
    _ = ∫ ω,∑ j,(E j).indicator W ω ∂μ := (integral_finset_sum _ (fun j _ => hs j)).symm
    _ ≤ ∫ ω,W ω ∂μ := integral_mono (integrable_finset_sum _ (fun j _ => hs j)) hW hsum
    _ = _ := integral_sq_finite_sum_of_centered_independent h₂ hm hi _

end KacLimitSet2611

