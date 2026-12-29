import KacLimitSet2611.L2RandomMoments

/-! The second-moment bound for the probability of a success in a finite block. -/

open MeasureTheory Filter Set
open scoped BigOperators RealInnerProductSpace

namespace KacLimitSet2611

theorem integral_sq_le_event_prob_mul_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hsupp : ∀ ω ∉ A, X ω = 0) :
    (∫ ω, X ω ∂μ)^2 ≤ μ.real A * ∫ ω, (X ω)^2 ∂μ := by
  let I := A.indicator (fun _ : Ω => (1:ℝ))
  have hI : MemLp I 2 μ := (memLp_const _).indicator hA
  let Y := hI.toLp I
  let Z := hX.toLp X
  have hZY : ⟪Y,Z⟫ = ∫ ω, X ω ∂μ := by
    rw [l2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hI.coeFn_toLp,hX.coeFn_toLp] with ω h₁ h₂
    rw [show Y ω = I ω from h₁, show Z ω = X ω from h₂]
    by_cases h : ω ∈ A
    · simp [I, indicator_of_mem h]
    · simp [I, indicator_of_notMem h, hsupp ω h]
  have hYY : ⟪Y,Y⟫ = μ.real A := by
    rw [l2_inner_eq_integral_mul, ← integral_indicator_one hA]
    apply integral_congr_ae
    filter_upwards [hI.coeFn_toLp] with ω hω
    change Y ω*Y ω = I ω
    rw [show Y ω = I ω from hω]
    by_cases h : ω ∈ A
    · simp [I, indicator_of_mem h]
    · simp [I, indicator_of_notMem h]
  have hZZ : ⟪Z,Z⟫ = ∫ ω, (X ω)^2 ∂μ := by
    rw [l2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hX.coeFn_toLp] with ω hω
    rw [show Z ω = X ω from hω, pow_two]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm Y Z) 2
  rwa [sq_abs, hZY, mul_pow, ← real_inner_self_eq_norm_sq Y, ← real_inner_self_eq_norm_sq Z,
    hYY, hZZ] at h

private theorem pair_indicator_mul {Ω : Type*} (A B : Set Ω) :
    (fun ω => A.indicator (fun _ => (1:ℝ)) ω * B.indicator (fun _ => (1:ℝ)) ω) =
      (A∩B).indicator (fun _ => (1:ℝ)) := by
  funext ω
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha,hb]

theorem finite_event_union_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) (E : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) :
    (∑ i ∈ s, μ.real (E i))^2 ≤
      μ.real (⋃ i ∈ s, E i) * ∑ i ∈ s, ∑ j ∈ s, μ.real (E i∩E j) := by
  classical
  let I (i : ι) := (E i).indicator (fun _ => (1:ℝ))
  let S (ω : Ω) := ∑ i ∈ s, I i ω
  let A := ⋃ i ∈ s, E i
  have hA : MeasurableSet A := s.measurableSet_biUnion (fun i _ => hm i)
  have hI (i : ι) : MemLp (I i) 2 μ := (memLp_const _).indicator (hm i)
  have hS : MemLp S 2 μ := memLp_finset_sum _ (fun i _ => hI i)
  have hs (ω : Ω) (hω : ω ∉ A) : S ω = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (fun h => hω (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩)) _
  have hj := integral_sq_le_event_prob_mul_second_moment hA hS hs
  have hsum : (∫ ω, S ω ∂μ) = ∑ i ∈ s, μ.real (E i) := by
    rw [show S = (fun ω => ∑ i ∈ s, I i ω) from rfl,
      integral_finset_sum _ (fun i _ => (integrable_const (1:ℝ)).indicator (hm i))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_indicator_one (hm i)
  have hpair i j : (∫ ω, I i ω*I j ω ∂μ) = μ.real (E i∩E j) := by
    change (∫ ω, (fun ω => I i ω*I j ω) ω ∂μ) = _
    rw [show (fun ω => I i ω*I j ω) = (E i∩E j).indicator (fun _ => (1:ℝ)) from
      pair_indicator_mul _ _]
    exact integral_indicator_one ((hm i).inter (hm j))
  have hipair i j : Integrable (fun ω => I i ω*I j ω) μ := by
    rw [show (fun ω => I i ω*I j ω) = (E i∩E j).indicator (fun _ => (1:ℝ)) from
      pair_indicator_mul _ _]
    exact (integrable_const _).indicator ((hm i).inter (hm j))
  have hsq : (∫ ω, (S ω)^2 ∂μ) = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i∩E j) := by
    simp only [S, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hipair j i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hipair j i)]
    exact Finset.sum_congr rfl (fun j _ => (hpair j i).trans (by rw [inter_comm]))
  rw [hsum, hsq] at hj
  exact hj

end KacLimitSet2611
