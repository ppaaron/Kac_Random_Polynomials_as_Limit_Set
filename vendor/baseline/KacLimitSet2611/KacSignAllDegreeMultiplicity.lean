import KacLimitSet2611.IidSignSquareExclusion
import KacLimitSet2611.MultiplicityExcessSquarePart
import KacLimitSet2611.LimitIntervalVanishingError

/-! Corollary 1.3 on all degrees. The excess multiplicity is eventually
at most two before normalization, which suffices for every limit
assertion in the corollary. -/
open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

private theorem realRootCount_le_withMultiplicity (p : ℝ[X]) (A : Set ℝ) :
    realRootCount p A≤realRootCountWithMultiplicity p A := by
  classical
  have he : (p.roots.filter (fun x => x∈A)).toFinset = p.roots.toFinset.filter (fun x => x∈A) := by
    ext x
    simp only [Multiset.mem_toFinset,Multiset.mem_filter,Finset.mem_filter]
  unfold realRootCount realRootCountWithMultiplicity
  rw [←he]
  exact (Multiset.toFinset_card_le (m:=p.roots.filter (fun x : ℝ => x∈A)))

private theorem integerSignPolynomial_multiplicity_excess_le
    (ξ : ℕ → ℝ) (n : ℕ) (hξ : ∀ j, ξ j=1 ∨ ξ j=(-1:ℝ))
    (h : ∀ F : ℤ[X], F.Monic → IsUnit (F.coeff 0) →
      F^2∣signPolynomialOfBool ℤ (kacSignBits (n+1) ξ) → F.natDegree≤1)
    (A : Set ℝ) :
    realRootCountWithMultiplicity (kacPolynomial ξ n) A ≤ realRootCount (kacPolynomial ξ n) A+2 := by
  let u := kacSignBits (n+1) ξ
  let p := signPolynomialOfBool ℤ u
  let a := p.leadingCoeff
  let Q := C a*p
  have ha : a=1 ∨ a=-1 := by
    have hD : p.natDegree=n := by
      unfold p
      rw [signPolynomialOfBool_natDegree (Nat.succ_pos n),Nat.succ_sub_one]
    have he : a=signCoefficient ℤ (u (Fin.last n)) := by
      dsimp only [a]
      rw [←Polynomial.coeff_natDegree,hD]
      exact signPolynomialOfBool_coeff u (Fin.last n)
    rw [he]
    cases u (Fin.last n) <;> simp [signCoefficient]
  have hU : IsUnit a := Int.isUnit_iff.mpr ha
  have ha₂ : a^2=1 := by rcases ha with h | h <;> norm_num [h]
  have hQ : Q.Monic := by
    change (C a*p).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C]
    change a*a=1
    simpa only [pow_two] using ha₂
  have hQ₀ : IsUnit (Q.coeff 0) := by
    unfold Q
    rw [mul_coeff_zero,coeff_C_zero]
    apply hU.mul
    have he : p.coeff 0=signCoefficient ℤ (u 0) := signPolynomialOfBool_coeff u 0
    rw [he]
    cases u 0 <;> simp [signCoefficient]
  have hRecover : p=C a*Q := by
    unfold Q
    rw [←mul_assoc,←C_mul,←pow_two,ha₂,C_1,one_mul]
  have hS : ∀ F : ℤ[X], F.Monic → IsUnit (F.coeff 0) → F^2∣Q → F.natDegree≤1 := by
    intro F hF hF₀ hD
    apply h F hF hF₀
    change F^2∣p
    rw [hRecover]
    exact dvd_mul_of_dvd_right hD _
  have hRoot : (Q.map (algebraMap ℤ ℝ)).roots=(kacPolynomial ξ n).roots := by
    unfold Q
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.roots_C_mul]
    · unfold p u
      rw [signPolynomialOfBool_map,signPolynomialOfBool_real_eq_kacPolynomial n hξ]
    · exact Int.cast_ne_zero.mpr hU.ne_zero
  have hBound := realRootCountWithMultiplicity_sub_le_of_small_square_part hQ hQ₀ hS A
  simpa only [realRootCountWithMultiplicity,realRootCount,hRoot] using hBound

theorem iidKac_symmetric_sign_ae_multiplicity_excess_le_two
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop, ∀ A : Set ℝ,
      realRootCountWithMultiplicity (kacPolynomial ξ n) A≤realRootCount (kacPolynomial ξ n) A+2 := by
  have hSigns : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ j : ℕ, ξ j=1 ∨ ξ j=(-1:ℝ) := by
    apply ae_all_iff.mpr
    intro j
    have hM : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply j,(iidCoefficient_hasLaw ν j).map_eq⟩
    exact hM.quasiMeasurePreserving.ae (symmetric_sign_ae_signs_and_moments hp hn).1
  filter_upwards [iidKac_symmetric_sign_ae_no_large_square_part hp hn,hSigns] with ξ h hξ
  filter_upwards [h] with n hn' A
  exact integerSignPolynomial_multiplicity_excess_le ξ n hξ hn' A

theorem iidKac_symmetric_sign_ae_normalized_multiplicity_error_tendsto_zero
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ A : Set ℝ,
      Tendsto (fun n : ℕ => normalizedRootCountWithMultiplicity ξ A n-normalizedRootCount ξ A n)
        atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => 2/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  filter_upwards [iidKac_symmetric_sign_ae_multiplicity_excess_le_two hp hn] with ξ hξ A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards with n
    simp only [normalizedRootCountWithMultiplicity,normalizedRootCount]
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (by exact_mod_cast realRootCount_le_withMultiplicity _ _)
      (Real.log_natCast_nonneg n)
  · filter_upwards [hξ] with n h
    simp only [normalizedRootCountWithMultiplicity,normalizedRootCount,←sub_div]
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
    have hh : (realRootCountWithMultiplicity (kacPolynomial ξ n) A:ℝ)≤
        (realRootCount (kacPolynomial ξ n) A:ℝ)+2 := by exact_mod_cast h A
    linarith only [hh]

theorem iidKac_corollary_one_three
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      (HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel) ∧
        HasKacLimitInterval (normalizedRootCount ξ {x | 1 < |x|}) 0 kacCriticalLevel) ∧
      (HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ univ) (1/Real.pi)
          (1/Real.pi+kacCriticalLevel) ∧
        HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ {x | 1 < |x|}) 0
          kacCriticalLevel) := by
  filter_upwards [iidKac_symmetric_sign_limit_intervals hp hn,
    iidKac_symmetric_sign_ae_normalized_multiplicity_error_tendsto_zero hp hn] with ξ hL hE
  have hπ : 0<1/Real.pi := div_pos zero_lt_one Real.pi_pos
  have hC := hπ.trans kacCriticalLevel_gt
  have hN (A : Set ℝ) (n : ℕ) : 0≤normalizedRootCountWithMultiplicity ξ A n :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  exact ⟨hL,hasKacLimitInterval_of_sub_tendsto_zero (hN _) (normalizedRootCount_nonneg ξ _)
    (add_pos hπ hC).ne' hL.1 (hE _),
    hasKacLimitInterval_of_sub_tendsto_zero (hN _) (normalizedRootCount_nonneg ξ _)
      hC.ne' hL.2 (hE _)⟩

end KacLimitSet2611
