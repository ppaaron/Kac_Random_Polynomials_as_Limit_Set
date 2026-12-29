import KacLimitSet2611.IidSignPatterns
import KacLimitSet2611.SignSquareFactorSummabilityBound
import KacLimitSet2611.ChernoffUpper

/-! The modular counting estimate and Borel--Cantelli exclude every
integer monic square factor of degree at least two eventually. -/
open Filter MeasureTheory Polynomial Finset

namespace KacLimitSet2611

private theorem monic_square_divisor_gives_modular_pattern {q N : ℕ} [Fact (1<q)]
    {F : ℤ[X]} (hF : F.Monic) (hC : IsUnit (F.coeff 0))
    {u : Fin N → Bool} (hD : F^2∣signPolynomialOfBool ℤ u) :
    u∈modularSquareFactorSignPatterns q F.natDegree N := by
  classical
  let f := Int.castRingHom (ZMod q)
  have hCoeff : ((F.map f).coeff 0=1 ∨ (F.map f).coeff 0=-1) := by
    rw [coeff_map]
    rcases Int.isUnit_iff.mp hC with h | h <;> simp [h]
  let G : MonicSignConstantFactor q F.natDegree :=
    ⟨F.map f,hF.map _,hF.natDegree_map _,hCoeff⟩
  have ht := map_dvd (Polynomial.mapRingHom f) hD
  change (F^2).map f ∣ (signPolynomialOfBool ℤ u).map f at ht
  rw [Polynomial.map_pow,signPolynomialOfBool_map] at ht
  exact mem_filter.mpr ⟨mem_univ _,⟨G,ht⟩⟩

theorem mem_signSquarePatterns_of_integer_square_factor
    {N : ℕ} (hN : 0<N) (hq : 1<signSquareFactorModulus N)
    {u : Fin N → Bool} {F : ℤ[X]} (hF : F.Monic) (hC : IsUnit (F.coeff 0))
    (hd : 2≤ F.natDegree) (hD : F^2∣signPolynomialOfBool ℤ u) :
    u∈signSquarePatterns N := by
  classical
  let d := F.natDegree
  have hn : signPolynomialOfBool ℤ u≠0 := by
    have he := signPolynomialOfBool_coeff (R:=ℤ) u ⟨0,hN⟩
    intro hp
    rw [hp,Polynomial.coeff_zero] at he
    change 0=signCoefficient ℤ _ at he
    cases h : u ⟨0,hN⟩ <;> norm_num [h,signCoefficient] at he
  have hDegree := natDegree_le_of_dvd hD hn
  rw [natDegree_pow,signPolynomialOfBool_natDegree hN] at hDegree
  unfold signSquarePatterns
  apply mem_union.mpr
  by_cases hCut : d≤ signSquareFactorCutoff N
  · left
    unfold signMediumSquarePatterns
    apply mem_biUnion.mpr
    refine ⟨d,mem_range.mpr (by omega),?_⟩
    rw [if_pos hd]
    letI : Fact (1<signSquareFactorModulus N) := ⟨hq⟩
    exact monic_square_divisor_gives_modular_pattern hF hC hD
  · right
    unfold signLargeSquarePatterns
    apply mem_biUnion.mpr
    refine ⟨d,mem_range.mpr (by dsimp [d] at *; omega),?_⟩
    rw [if_pos (show 2≤ d ∧ signSquareFactorCutoff N<d ∧ 2*d≤ N from
      ⟨hd,lt_of_not_ge hCut,by dsimp [d] at *; omega⟩)]
    letI : Fact (1<3) := ⟨by decide⟩
    exact monic_square_divisor_gives_modular_pattern hF hC hD

theorem iidKac_symmetric_sign_ae_no_large_square_part
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      ∀ F : ℤ[X], F.Monic → IsUnit (F.coeff 0) →
        F^2 ∣ signPolynomialOfBool ℤ (kacSignBits (n+1) ξ) → F.natDegree≤1 := by
  let μ := iidCoefficientMeasure ν
  let E (n : ℕ) := kacSignBits (n+1) ⁻¹' (signSquarePatterns (n+1):Set (Fin (n+1) → Bool))
  have hbound : ∀ᶠ n : ℕ in atTop, μ.real (E n)≤10*((n+1:ℕ):ℝ)^(-23/20:ℝ) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually eventually_card_signSquarePatterns_fraction_le]
      with n h
    rw [show μ.real (E n)=(signSquarePatterns (n+1)).card/(2:ℝ)^(n+1) from
      iidKac_measureReal_signBits_event hp hn (signSquarePatterns (n+1))]
    exact h
  have ht : Summable (fun n : ℕ => 10*((n+1:ℕ):ℝ)^(-23/20:ℝ)) :=
    (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left _)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hbound
  have hs : Summable (fun n => μ.real (E n)) := by
    apply (summable_nat_add_iff m).mp
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => hm _ (by omega))
      ((summable_nat_add_iff m).mpr ht)
  have hq : ∀ᶠ N : ℕ in atTop, 1<signSquareFactorModulus N := by
    filter_upwards [eventually_signSquareFactor_scales] with N h
    obtain ⟨hr,_,_,hq,_⟩ := h
    let r := (N:ℝ)^(1/20:ℝ)
    change 1728≤ r at hr
    have hr₁ : 1≤ r := by linarith only [hr]
    have hr8 : 1<r^8 := (show 1<r by linarith only [hr]).trans_le
      (by simpa only [pow_one] using pow_le_pow_right₀ hr₁ (by norm_num : (1:ℕ)≤8))
    exact_mod_cast hr8.trans_le hq
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with ξ hξ
  filter_upwards [hξ,(tendsto_add_atTop_nat 1).eventually hq] with n hnE hqn F hF hC hD
  by_contra! hd
  apply hnE
  exact mem_signSquarePatterns_of_integer_square_factor (Nat.succ_pos n) hqn hF hC (by omega) hD

end KacLimitSet2611
