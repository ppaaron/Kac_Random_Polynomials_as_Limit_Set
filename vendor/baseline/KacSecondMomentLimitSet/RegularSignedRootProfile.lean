import KacSecondMomentLimitSet.SecondMomentExteriorPartition

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

def RegularSignedRootProfile (c τ A w L : ℝ) (B : ℕ) (p : Fin B → Bool) (ξ : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i : Fin B,
    2*((if p i then c else 0)-τ)*L ≤ reversedSignedRootCount ξ n
      (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L))) ∧
    reversedSignedRootCount ξ n
      (Icc (Real.tanh (A+w*(i.val : ℝ))) (Real.tanh (A+w*(i.val : ℝ)+L))) ≤
      2*((if p i then c else 0)+τ)*L

end KacSecondMomentLimitSet
