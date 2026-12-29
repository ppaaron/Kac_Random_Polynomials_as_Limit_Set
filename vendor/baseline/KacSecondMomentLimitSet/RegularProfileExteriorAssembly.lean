import KacSecondMomentLimitSet.RegularProfileRootAssembly
import KacSecondMomentLimitSet.RegularSignedProfileSum
import KacFiniteMomentLimitSet.ExteriorCoreError

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem regular_profile_exterior_assembly {a A w L c τ E δ U : ℝ} {B N m n j₀ : ℕ} {ξ : ℕ → ℝ}
    (hA : a ≤ A) (hApos : 0 < A) (hw : 0 < w) (hGap : L < w) (hB : 0 < B) (hN : 0 < N)
    (hm : m ≤ B) (hDegree : j₀ ≤ n) (hNonzero : ξ j₀ ≠ 0) (hE : 0 ≤ E)
    (hBudget : A-a+4+(B : ℝ)*(w-L+2)+max 0 (a+(N : ℝ)-A-w*(B : ℝ)) ≤ δ*U)
    (hProfile : RegularSignedRootProfile c τ A w L B (prefixProfilePattern B m) ξ n)
    (hCoreError : |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ)-
      reversedSignedRootCount ξ n (Icc (Real.tanh a) (Real.tanh (a+(N : ℝ))))| ≤ E)
    (hMass : ∀ F : Finset (Fin N), (F.card : ℝ) ≤ δ*U →
      (∑ i ∈ F, reversedSignedRootCount ξ n
        (Icc (Real.tanh (a+(i.val : ℝ))) (Real.tanh (a+(i.val : ℝ)+1)))) ≤ E) :
    |(realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ)-2*c*L*(m : ℝ)| ≤
      2*τ*L*(B : ℝ)+2*E := by
  obtain ⟨F,hF,hAssembly⟩ := regular_profile_root_assembly hA hw hGap hB hN
  have hSum := regular_signed_profile_sum_bounds hm hProfile
  have hMassF := hMass F (hF.trans hBudget)
  let P := kacPolynomial (reverseKacCoefficients n ξ) n
  let Q := kacPolynomial (alternatingKacCoefficients (reverseKacCoefficients n ξ)) n
  have hLowP : (∑ i : Fin B, (realRootCount P (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) : ℝ) ≤
      (realRootCount P (Icc (Real.tanh A) (Real.tanh (A+w*(B : ℝ))))) := by exact_mod_cast (hAssembly P).1
  have hLowQ : (∑ i : Fin B, (realRootCount Q (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) : ℝ) ≤
      (realRootCount Q (Icc (Real.tanh A) (Real.tanh (A+w*(B : ℝ))))) := by exact_mod_cast (hAssembly Q).1
  have hUpP : (realRootCount P (Icc (Real.tanh a) (Real.tanh (a+(N : ℝ)))) : ℝ) ≤
      (∑ i : Fin B, (realRootCount P (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) : ℝ)+
        ∑ i ∈ F, (realRootCount P (Icc (Real.tanh (a+(i.val : ℝ))) (Real.tanh (a+(i.val : ℝ)+1))) : ℝ) := by exact_mod_cast (hAssembly P).2
  have hUpQ : (realRootCount Q (Icc (Real.tanh a) (Real.tanh (a+(N : ℝ)))) : ℝ) ≤
      (∑ i : Fin B, (realRootCount Q (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) : ℝ)+
        ∑ i ∈ F, (realRootCount Q (Icc (Real.tanh (a+(i.val : ℝ))) (Real.tanh (a+(i.val : ℝ)+1))) : ℝ) := by exact_mod_cast (hAssembly Q).2
  have hLower := reversedSignedRootCount_core_le_exterior hDegree hNonzero (a := A) (r := A+w*(B : ℝ)) hApos
  have hCoreUpper := (abs_le.mp hCoreError).2
  simp only [reversedSignedRootCount,sum_add_distrib] at hSum hMassF hLower hCoreUpper ⊢
  dsimp only [P,Q] at hLowP hLowQ hUpP hUpQ
  push_cast at hLowP hLowQ hUpP hUpQ
  apply abs_le.mpr
  constructor <;> linarith only [hSum.1,hSum.2,hMassF,hLower,hCoreUpper,hLowP,hLowQ,hUpP,hUpQ,hE]

end KacSecondMomentLimitSet
