import Mathlib

/-! The finite union over assignments factors into independent label
sums as an algebraic identity. No probabilistic independence is assumed. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_iInter_iUnion_le_prod_sum_of_selected_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i,Fintype (J i)]
    (E : ∀ i,J i → Set Ω) (w : ∀ i,J i → ℝ)
    (h : ∀ u : (i : ι) → J i, μ.real (⋂ i,E i (u i)) ≤ ∏ i,w i (u i)) :
    μ.real (⋂ i,⋃ j,E i j) ≤ ∏ i,∑ j,w i j := by
  classical
  have he : (⋂ i,⋃ j,E i j)=⋃ u : (i : ι) → J i,⋂ i,E i (u i) := by
    ext x
    simp only [Set.mem_iInter,Set.mem_iUnion]
    exact ⟨fun hx => ⟨fun i => Classical.choose (hx i),fun i => Classical.choose_spec (hx i)⟩,
      fun ⟨u,hu⟩ i => ⟨u i,hu i⟩⟩
  rw [he]
  calc
    _ ≤ ∑ u : (i : ι) → J i, μ.real (⋂ i,E i (u i)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ u : (i : ι) → J i, ∏ i,w i (u i) := Finset.sum_le_sum (fun u _ => h u)
    _ = _ := (Fintype.prod_sum w).symm

theorem measureReal_iInter_iUnion_le_exp_neg_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] {J : ι → Type*} [∀ i,Fintype (J i)]
    (E : ∀ i,J i → Set Ω) (w : ∀ i,J i → ℝ)
    (hw : ∀ i j, 0≤w i j)
    (hsel : ∀ u : (i : ι) → J i, μ.real (⋂ i,E i (u i)) ≤ ∏ i,w i (u i))
    {L C : ℝ} (hL : 0 < L) (q : ι → ℝ) (hq : ∀ i,0≤q i)
    (hlarge : ∀ i,4*C≤L^2*q i)
    (hW : ∀ i, (∑ j,w i j)≤Real.exp (-(2*L*q i))*(1+C*q i)) :
    μ.real (⋂ i,⋃ j,E i j) ≤ Real.exp (-(L*∑ i,q i)) := by
  have he (i : ι) : 1+C*q i≤Real.exp (L*q i) := by
    have h₁ := mul_le_mul_of_nonneg_right (hlarge i) (hq i)
    have h₂ : 0≤L*q i := mul_nonneg hL.le (hq i)
    have hh : 1+C*q i≤(1+L*q i/2)^2 := by
      nlinarith only [h₁,h₂]
    have hpow := pow_le_pow_left₀ (show 0≤1+L*q i/2 by linarith only [h₂])
      (by linarith only [Real.add_one_le_exp (L*q i/2)] : 1+L*q i/2≤Real.exp (L*q i/2)) 2
    exact hh.trans (hpow.trans_eq (by rw [pow_two,←Real.exp_add]; apply congrArg Real.exp; ring))
  refine (measureReal_iInter_iUnion_le_prod_sum_of_selected_bound E w hsel).trans ?_
  calc
    _ ≤ ∏ i,Real.exp (-(L*q i)) := by
      apply Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun j _ => hw i j))
      intro i _
      refine (hW i).trans ((mul_le_mul_of_nonneg_left (he i) (Real.exp_pos _).le).trans_eq ?_)
      rw [←Real.exp_add]
      apply congrArg Real.exp
      ring
    _ = _ := by
      rw [←Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib,←Finset.mul_sum]

end KacLimitSet2611
