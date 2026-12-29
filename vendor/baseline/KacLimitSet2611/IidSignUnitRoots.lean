import KacLimitSet2611.SignUnitDoubleRootPatterns
import KacLimitSet2611.IidSignPatterns
import KacLimitSet2611.ChernoffUpper
import Mathlib.Analysis.PSeries

/-! Reflection of the variable preserves the uniform sign law. The
summable estimate therefore excludes repeated roots at both ±1. -/
open Finset Filter MeasureTheory Polynomial
open scoped Topology

namespace KacLimitSet2611

def alternatingSignBits {N : ℕ} (u : Fin N → Bool) (i : Fin N) : Bool :=
  if Even i.val then u i else !(u i)

theorem alternatingSignBits_involutive (N : ℕ) :
    Function.Involutive (alternatingSignBits (N:=N)) := by
  intro u
  funext i
  by_cases h : Even i.val <;> simp [alternatingSignBits,h]

theorem signPolynomialOfBool_alternatingSignBits {N : ℕ} (u : Fin N → Bool) :
    signPolynomialOfBool ℤ (alternatingSignBits u)=(signPolynomialOfBool ℤ u).comp (-X) := by
  simp only [signPolynomialOfBool,Polynomial.sum_comp,mul_comp,pow_comp,C_comp,X_comp]
  apply sum_congr rfl
  intro i _
  rw [neg_pow]
  by_cases h : Even i.val
  · rw [h.neg_one_pow]
    simp [alternatingSignBits,h]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    cases hU : u i <;> simp [alternatingSignBits,h,hU,signCoefficient]

theorem mem_signUnitDoubleRootPatterns_alternating_of_sq_dvd
    {N : ℕ} {u : Fin N → Bool} (h : (X+C (1:ℤ))^2∣signPolynomialOfBool ℤ u) :
    alternatingSignBits u∈signUnitDoubleRootPatterns N := by
  apply mem_signUnitDoubleRootPatterns_of_sq_dvd
  rw [signPolynomialOfBool_alternatingSignBits]
  have hh := map_dvd (compRingHom (-X)) h
  rw [map_pow] at hh
  change ((X+C (1:ℤ)).comp (-X))^2∣(signPolynomialOfBool ℤ u).comp (-X) at hh
  have he : (X+C (1:ℤ)).comp (-(X:ℤ[X]))= -(X-C (1:ℤ)) := by
    rw [add_comp,X_comp,C_comp]
    ring
  rw [he,neg_sq] at hh
  exact hh

theorem iidKac_symmetric_sign_ae_no_unit_square_divisor
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      ¬ (X-C (1:ℤ))^2∣signPolynomialOfBool ℤ (kacSignBits (n+1) ξ) ∧
      ¬ (X+C (1:ℤ))^2∣signPolynomialOfBool ℤ (kacSignBits (n+1) ξ) := by
  classical
  let μ := iidCoefficientMeasure ν
  let S (n : ℕ) := signUnitDoubleRootPatterns (n+1)
  let D (n : ℕ) := univ.filter (fun u : Fin (n+1) → Bool => alternatingSignBits u∈S n)
  have hD (n : ℕ) : (D n).card=(S n).card := by
    apply Finset.card_bijective alternatingSignBits (alternatingSignBits_involutive (n+1)).bijective
    intro u
    change u∈D n ↔ alternatingSignBits u∈S n
    simp [D]
  let E (n : ℕ) := kacSignBits (n+1) ⁻¹' (S n : Set (Fin (n+1) → Bool))
  let F (n : ℕ) := kacSignBits (n+1) ⁻¹' (D n : Set (Fin (n+1) → Bool))
  let b (N : ℕ) := 72*((N:ℝ)^(-3/2:ℝ))+Real.exp (-(N:ℝ)/16)
  have hsum : Summable b := by
    unfold b
    apply ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 72).add
    apply (summable_geometric_of_lt_one (r:=Real.exp (-(1:ℝ)/16))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).congr
    intro n
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have hE (n : ℕ) (h : 4≤n+1) : μ.real (E n)≤b (n+1) := by
    rw [show μ.real (E n)=((S n).card:ℝ)/(2:ℝ)^(n+1) from
      iidKac_measureReal_signBits_event hp hn (S n)]
    exact card_signUnitDoubleRootPatterns_fraction_le h
  have hF (n : ℕ) : μ.real (F n)=μ.real (E n) := by
    rw [show μ.real (F n)=((D n).card:ℝ)/(2:ℝ)^(n+1) from
      iidKac_measureReal_signBits_event hp hn (D n),
      show μ.real (E n)=((S n).card:ℝ)/(2:ℝ)^(n+1) from
      iidKac_measureReal_signBits_event hp hn (S n),hD]
  have hSE : Summable (fun n => μ.real (E n)) := by
    apply (summable_nat_add_iff 3).mp
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => hE _ (by omega))
      ((summable_nat_add_iff 4).mpr hsum)
  have hSF : Summable (fun n => μ.real (F n)) := hSE.congr (fun n => (hF n).symm)
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSE,
    ae_eventually_notMem_of_summable_measureReal hSF] with ξ h₁ h₂
  filter_upwards [h₁,h₂] with n h₁ h₂
  refine ⟨fun h => h₁ (mem_signUnitDoubleRootPatterns_of_sq_dvd h),fun h => h₂ ?_⟩
  change kacSignBits (n+1) ξ∈D n
  exact mem_filter.mpr ⟨mem_univ _,mem_signUnitDoubleRootPatterns_alternating_of_sq_dvd h⟩

end KacLimitSet2611
