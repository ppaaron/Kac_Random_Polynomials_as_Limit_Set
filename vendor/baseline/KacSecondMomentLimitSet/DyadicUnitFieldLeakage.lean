import KacSecondMomentLimitSet.DyadicUnitFieldBound
import KacSecondMomentLimitSet.FarLatticeExponentialTail
import KacSecondMomentLimitSet.ProfileBandParameters

set_option autoImplicit false

open Finset KacLimitSet2611 KacFiniteMomentLimitSet Filter
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem dyadic_unit_field_far_sum_bound (S : Finset ℕ) {ξ : ℕ → ℝ} {σ H g : ℝ}
    (hH : 0 ≤ H) {k l : ℕ} (hOutside : ∀ j ∈ S, j ≤ k ∨ l ≤ j)
    (hPrefix : ∀ j ∈ S, ∀ n ≤ 2^j,
      |∑ i ∈ range n, σ^(2^j+i)*ξ (2^j+i)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1/4)
    (hLeft : ((1/2)*Real.log 2)*(k : ℝ)+g ≤ z.re)
    (hRight : z.re ≤ ((1/2)*Real.log 2)*(l : ℝ)-g) :
    ‖∑ j ∈ S, lagBandComplexField (signedKacCoefficients σ ξ) (2^j) (2^j-1) z‖ ≤
      (72*Real.exp 2)*H*(1+2/((1/2)*Real.log 2))*Real.exp (-g) := by
  have hQ : 0 < (1/2)*Real.log 2 := by positivity
  calc
    _ ≤ ∑ j ∈ S, ‖lagBandComplexField (signedKacCoefficients σ ξ) (2^j) (2^j-1) z‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (36*Real.exp 2)*H*Real.exp (-|z.re-((1/2)*Real.log 2)*(j : ℝ)|) :=
      sum_le_sum (fun j hj => dyadic_unit_field_bound hH j (hPrefix j hj) hx hy)
    _ = ((36*Real.exp 2)*H)*(∑ j ∈ S, Real.exp (-|z.re-((1/2)*Real.log 2)*(j : ℝ)|)) := (mul_sum _ _ _).symm
    _ ≤ ((36*Real.exp 2)*H)*(2*(1+2/((1/2)*Real.log 2))*Real.exp (-g)) :=
      mul_le_mul_of_nonneg_left (far_lattice_exponential_tail S hQ hLeft hRight hOutside) (by positivity)
    _ = _ := by ring

theorem eventually_profile_band_leakage_small {κ : ℝ} (hκ : 0 < κ) (C ρ : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*L*Real.exp (-(profileBandGuard κ L-ρ)) ≤ profileBandNoise κ L := by
  have hLimit := (tendsto_linear_mul_exp_neg_rpow hκ (by norm_num : (0 : ℝ) < 1)).const_mul
    (4*C*Real.exp (ρ-1))
  have hSmall : ∀ᶠ L : ℝ in atTop, (4*C*Real.exp (ρ-1))*(L*Real.exp (-L^κ)) ≤ 1 := by
    simpa only [one_mul,neg_one_mul,mul_zero] using hLimit.eventually (eventually_le_nhds (by simp : (4*C*Real.exp (ρ-1))*0 < (1 : ℝ)))
  filter_upwards [hSmall] with L hL
  have h := mul_le_mul_of_nonneg_right hL (profile_band_noise_pos κ L).le
  have hIdentity : (4*C*Real.exp (ρ-1))*(L*Real.exp (-L^κ))*profileBandNoise κ L =
      C*L*Real.exp (-(profileBandGuard κ L-ρ)) := by
    dsimp only [profileBandNoise,profileBandGuard]
    calc
      _ = (C*L)*(Real.exp (ρ-1)*Real.exp (-L^κ)*Real.exp (-L^κ)) := by ring
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; congr 1; ring
  rwa [hIdentity,one_mul] at h

end KacSecondMomentLimitSet
