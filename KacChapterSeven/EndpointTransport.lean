import KacChapterSeven.TranslatedTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem translate_eval (ξ : Path) (t x : ℝ) (n : ℕ) :
    (kacPolynomial (translateRow t ξ) n).eval (Real.exp (-t)*x) = (kacPolynomial ξ n).eval x := by
  rw [kacPolynomial_eval,kacPolynomial_eval,kacEval,kacEval]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [translateRow,mul_pow,←Real.exp_nat_mul,show (i:ℝ)*(-t) = -(t*i) by ring,Real.exp_neg]
  field_simp

theorem translate_roots (ξ : Path) (t : ℝ) (n : ℕ) :
    realRootCount (kacPolynomial ξ n) (Icc (Real.exp (-(t/1024))) 1) ≤
      shallowLogRootCount (translateRow t ξ) n t := by
  classical
  by_cases hx : kacPolynomial ξ n = 0
  · simp [realRootCount,hx]
  have hy : kacPolynomial (translateRow t ξ) n ≠ 0 := by
    intro h
    apply hx
    rw [kacPolynomial_eq_zero_iff] at h ⊢
    intro i hi
    exact (mul_eq_zero.mp (h i hi)).resolve_left (Real.exp_pos _).ne'
  unfold shallowLogRootCount realRootCount
  apply Finset.card_le_card_of_injOn (fun x => Real.exp (-t)*x)
  · intro x hx'
    simp only [Finset.mem_coe,Finset.mem_filter,mem_Icc] at hx'
    obtain ⟨hr,hl,hu⟩ := hx'
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [Multiset.mem_toFinset,Polynomial.mem_roots hy,Polynomial.IsRoot.def,translate_eval]
      rwa [Multiset.mem_toFinset,Polynomial.mem_roots hx,Polynomial.IsRoot.def] at hr
    · have hp : 0 < x := (Real.exp_pos _).trans_le hl
      have h₁ := (Real.le_log_iff_exp_le hp).mpr hl
      have h₂ := Real.log_nonpos hp.le hu
      refine ⟨t-Real.log x,⟨by linarith,by linarith⟩,?_⟩
      dsimp only
      rw [show -(t-Real.log x) = -t+Real.log x by ring,Real.exp_add,Real.exp_log hp]
  · exact fun _ _ _ _ h => mul_left_cancel₀ (Real.exp_pos _).ne' h

def rim (ρ : ℝ) (n : ℕ) := Icc (Real.exp (-(endpointTime ρ n/1024))) 1

theorem rim_tail {m b : Path} {L ρ D : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hr : 0 < ρ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ), |σ| = 1 →
      (iidCoefficientMeasure (inwardLaw m b)).real
        {ξ | 2*endpointHeight ρ n ≤
          realRootCount (kacPolynomial (fun i => σ^i*ξ i) n) (rim ρ n)} ≤ (n:ℝ)^(-D) := by
  letI := (inward_heavy hp hL).1
  filter_upwards [translated_tail hp hL hr hd] with n hn
  intro σ hσ
  apply le_trans _ (hn σ hσ)
  exact measureReal_mono (fun ξ h => Nat.le_trans h (translate_roots _ _ _))

end KacChapterSeven
