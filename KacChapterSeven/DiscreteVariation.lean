import KacChapterSeven.SignBreaks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem bounded_variation_of_polarity {f : Path} {P : ℝ[X]} {a b : ℕ} {M : ℝ}
    (hm : 0 ≤ M) (hab : a ≤ b) (hf : ∀ i ∈ Finset.Icc a b, |f i| ≤ M)
    (hp : ∀ i, |f (i+1)-f i| = stepPolarity P i * (f (i+1)-f i)) :
    ∑ i ∈ Finset.Ico a b, |f (i+1)-f i| ≤ (2+4*P.natDegree)*M := by
  let g (i : ℕ) := stepPolarity P i * f i
  have hg (i : ℕ) (hi : i ∈ Finset.Icc a b) : |g i| ≤ M := by
    rw [show g i = stepPolarity P i * f i from rfl,abs_mul,polarity_abs,one_mul]
    exact hf _ hi
  have hs (i : ℕ) (hi : i ∈ Finset.Ico a b) :
      |f (i+1)-f i| ≤ g (i+1)-g i + (if i ∈ signBreaks P then (1:ℝ) else 0)*(2*M) := by
    have hi' : i+1 ∈ Finset.Icc a b := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega,h₂⟩
    rw [hp]
    split_ifs with h
    · have h₁ : |stepPolarity P i * f (i+1)| ≤ M := by
        rw [abs_mul,polarity_abs,one_mul]; exact hf _ hi'
      have h₂ := (abs_le.mp (hg _ hi')).1
      dsimp only [g] at h₂ ⊢
      linarith only [(abs_le.mp h₁).2,h₂]
    · have he : stepPolarity P i = stepPolarity P (i+1) :=
        by_contra fun hn => h (signBreaks_change hn)
      simp only [g,he,mul_sub,zero_mul,add_zero,le_refl]
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub g hab,← Finset.sum_mul,Finset.sum_boole]
  have hcard : ((Finset.Ico a b).filter (· ∈ signBreaks P)).card ≤ 2*P.natDegree :=
    (Finset.card_le_card (fun _ hi => (Finset.mem_filter.mp hi).2)).trans (signBreaks_card _)
  have h₀ : (((Finset.Ico a b).filter (· ∈ signBreaks P)).card:ℝ) ≤ 2*P.natDegree :=
    by exact_mod_cast hcard
  linarith only [(abs_le.mp (hg a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩))).1,
    (abs_le.mp (hg b (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩))).2,mul_le_mul_of_nonneg_right h₀ hm]

def discreteDifference (P : ℝ[X]) (x : ℝ) := P.comp (X+1) * C (Real.exp (-x))-P

theorem discreteDifference_degree (P : ℝ[X]) (x : ℝ) :
    (discreteDifference P x).natDegree ≤ P.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le _ le_rfl
  rw [natDegree_mul_C (Real.exp_pos _).ne']
  apply natDegree_comp_le.trans
  rw [← C_1,natDegree_X_add_C,mul_one]

end KacChapterSeven
