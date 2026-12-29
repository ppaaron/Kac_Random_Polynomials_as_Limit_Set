import KacSecondMomentLimitSet.RegularSignedRootProfile
import KacSecondMomentLimitSet.PrefixProfilePattern

set_option autoImplicit false

open Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem regular_signed_profile_sum_bounds {c τ A w L : ℝ} {B m n : ℕ} {ξ : ℕ → ℝ}
    (hm : m ≤ B) (hProfile : RegularSignedRootProfile c τ A w L B (prefixProfilePattern B m) ξ n) :
    2*c*L*(m : ℝ)-2*τ*L*(B : ℝ) ≤
      (∑ i : Fin B, reversedSignedRootCount ξ n
        (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) ∧
    (∑ i : Fin B, reversedSignedRootCount ξ n
        (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L)))) ≤
      2*c*L*(m : ℝ)+2*τ*L*(B : ℝ) := by
  have h := prefix_profile_pattern_bounds B m hm c τ (2*L)
    (fun i => reversedSignedRootCount ξ n (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L))))
    (by intro i; constructor <;> nlinarith only [(hProfile i).1,(hProfile i).2])
  constructor <;> nlinarith only [h.1,h.2]

end KacSecondMomentLimitSet
