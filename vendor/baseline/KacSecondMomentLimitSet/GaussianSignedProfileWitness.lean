import KacSecondMomentLimitSet.GaussianPairedProfileWitness

set_option autoImplicit false

open KacLimitSet2611

namespace KacSecondMomentLimitSet

def GaussianSignedProfileWitness (β : Bool → ℝ) (b a L c τ κ c₀ ρ : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ s : Bool, ∃ g₀ : ℕ → ℝ, GaussianRobustProfile a L c τ κ c₀ ρ g₀ ∧
    ∀ u : ℝ, gaussianRegularProcess (β s*(u+b)) g = gaussianRegularProcess u g₀

theorem gaussian_signed_profile_of_paired {b a L c τ κ c₀ ρ : ℝ} {g : ℕ → ℝ}
    (h : GaussianPairedProfileWitness b a L c τ κ c₀ ρ g) :
    GaussianSignedProfileWitness (fun s => if s then -1 else 1) b a L c τ κ c₀ ρ g := by
  obtain ⟨g₁,g₂,h₁,h₂,hEq₁,hEq₂⟩ := h
  intro s
  cases s with
  | false => exact ⟨g₁,h₁,by simpa only [Bool.false_eq_true,ite_false,one_mul] using hEq₁⟩
  | true =>
    refine ⟨g₂,h₂,?_⟩
    intro u
    simpa only [ite_true,neg_one_mul,neg_add_rev] using hEq₂ u

end KacSecondMomentLimitSet
