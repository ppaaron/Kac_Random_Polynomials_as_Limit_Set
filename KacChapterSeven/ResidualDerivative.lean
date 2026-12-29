import KacChapterSeven.ResidualSupport
import KacSecondMomentLimitSet.SechDerivativePolynomials

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem feature_deriv_split (n : ℕ) (u : ℝ) :
    sechFeatureDeriv n u =
      n*sechFeature (n-1) u - ((n:ℝ)+1)*sechFeature (n+1) u := by
  unfold sechFeatureDeriv sechFeature
  cases n with
  | zero => simp [mul_comm]
  | succ n =>
    rw [show (Real.cosh u)⁻¹ ^ 3 = (Real.cosh u)⁻¹ * (1 - Real.tanh u ^ 2)
      by rw [←KacSecondMomentLimitSet.sech_square_identity]; ring]
    rw [Nat.add_sub_cancel,pow_succ,pow_succ,pow_succ]
    push_cast
    ring

theorem FewTerms.differentiable {f : ℝ → ℝ} {M : ℕ} (hf : FewTerms f M) :
    Differentiable ℝ f := by
  obtain ⟨d,_,c,r,rfl⟩ := hf
  intro u
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (hasDerivAt_sechFeature (r i) u).const_mul (c i))).differentiableAt

theorem FewTerms.derivative {f : ℝ → ℝ} {M : ℕ} (hf : FewTerms f M) :
    FewTerms (deriv f) (2*M) := by
  obtain ⟨d,hd,c,r,rfl⟩ := hf
  let a : Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun i => c i * r i) (fun i => -(c i * ((r i:ℝ)+1)))
  let b : Fin d ⊕ Fin d → ℕ := Sum.elim (fun i => r i - 1) (fun i => r i + 1)
  let e := Fintype.equivFin (Fin d ⊕ Fin d)
  refine ⟨Fintype.card (Fin d ⊕ Fin d),by simp; omega,a ∘ e.symm,b ∘ e.symm,?_⟩
  funext u
  have hh : HasDerivAt (fun t => ∑ i, c i*sechFeature (r i) t)
      (∑ i, c i * sechFeatureDeriv (r i) u) u :=
    HasDerivAt.fun_sum (fun i _ => (hasDerivAt_sechFeature (r i) u).const_mul (c i))
  have he := Fintype.sum_equiv e.symm
    (fun i => (a ∘ e.symm) i * sechFeature ((b ∘ e.symm) i) u)
    (fun i => a i * sechFeature (b i) u) (fun i => rfl)
  rw [hh.deriv,he,Fintype.sum_sum_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [a,b,Sum.elim_inl,Sum.elim_inr,feature_deriv_split]
  ring

theorem few_terms_profile {d : ℕ} (c : Fin d → ℝ) (r : Fin d → ℕ) :
    (fun u => ∑ i, c i * sechFeature (r i) u) = sparseTanhProfile c r := by
  funext u
  rw [sparseTanhProfile,sparsePolynomial_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold sechFeature
  ring

end KacChapterSeven
