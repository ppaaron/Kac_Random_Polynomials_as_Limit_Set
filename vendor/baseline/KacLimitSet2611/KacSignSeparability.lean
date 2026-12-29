import KacLimitSet2611.IidSignUnitRoots
import KacLimitSet2611.KacSignAllDegreeMultiplicity
import KacLimitSet2611.KacAtomlessSimpleRoots

/-! Full degree and eventual simple complex roots for the symmetric sign
law. Every possible positive-degree square factor is excluded. -/
open Filter MeasureTheory Polynomial

namespace KacLimitSet2611

private theorem monic_int_natDegree_one_eq_X_add_C {F : ℤ[X]} (hF : F.Monic)
    (hd : F.natDegree=1) : F=X+C (F.coeff 0) := by
  have h₁ : F.coeff 1=1 := by simpa only [hd] using hF.coeff_natDegree
  conv_lhs => rw [F.as_sum_range,hd]
  rw [Finset.sum_range_succ,Finset.sum_range_one,h₁,monomial_zero_left,monomial_one_one_eq_X]
  exact add_comm _ _

private theorem signPolynomial_separable_of_square_divisor_exclusions
    {N : ℕ} (hN : 0<N) (u : Fin N → Bool)
    (hLarge : ∀ F : ℤ[X], F.Monic → IsUnit (F.coeff 0) →
      F^2 ∣ signPolynomialOfBool ℤ u → F.natDegree≤1)
    (h₁ : ¬ (X-C (1:ℤ))^2 ∣ signPolynomialOfBool ℤ u)
    (h₂ : ¬ (X+C (1:ℤ))^2 ∣ signPolynomialOfBool ℤ u) :
    ((signPolynomialOfBool ℤ u).map (algebraMap ℤ ℝ)).Separable := by
  let p := signPolynomialOfBool ℤ u
  let a := p.leadingCoeff
  let Q := C a*p
  have he : a=signCoefficient ℤ (u ⟨N-1,by omega⟩) := by
    dsimp only [a,p]
    rw [←coeff_natDegree,signPolynomialOfBool_natDegree hN]
    exact signPolynomialOfBool_coeff _ ⟨N-1,by omega⟩
  have ha : a=1 ∨ a=-1 := by
    rw [he]
    cases u ⟨N-1,by omega⟩ <;> simp [signCoefficient]
  have hunit : IsUnit a := Int.isUnit_iff.mpr ha
  have hsq : a^2=1 := by rcases ha with h | h <;> norm_num [h]
  have hQ : Q.Monic := by
    change (C a*p).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,←pow_two]
    exact hsq
  have hQ₀ : IsUnit (Q.coeff 0) := by
    unfold Q
    rw [mul_coeff_zero,coeff_C_zero]
    apply hunit.mul
    rw [show p.coeff 0=signCoefficient ℤ (u ⟨0,hN⟩) from signPolynomialOfBool_coeff u ⟨0,hN⟩]
    cases u ⟨0,hN⟩ <;> simp [signCoefficient]
  have hRecover : p=C a*Q := by
    unfold Q
    rw [←mul_assoc,←C_mul,←pow_two,hsq,C_1,one_mul]
  have hsep : (Q.map (algebraMap ℤ ℚ)).Separable := by
    by_contra hc
    obtain ⟨F,hF,hFpos,hFC,hFQ⟩ := exists_monic_integer_square_factor_of_not_separable hQ hQ₀ hc
    have hFp : F^2 ∣ p := by
      rw [hRecover]
      exact dvd_mul_of_dvd_right hFQ _
    have hD : F.natDegree=1 := by
      have hl := hLarge F hF hFC hFp
      omega
    have hLin := monic_int_natDegree_one_eq_X_add_C hF hD
    rcases Int.isUnit_iff.mp hFC with hP | hM
    · rw [hLin,hP] at hFp
      exact h₂ hFp
    · rw [hLin,hM,C_neg,←sub_eq_add_neg] at hFp
      exact h₁ hFp
  have hR : (Q.map (algebraMap ℤ ℝ)).Separable := by
    have h := hsep.map (f:=algebraMap ℚ ℝ)
    rwa [Polynomial.map_map,←IsScalarTower.algebraMap_eq ℤ ℚ ℝ] at h
  exact hR.of_dvd (map_dvd (Polynomial.mapRingHom (algebraMap ℤ ℝ)) (dvd_mul_left p (C a)))

theorem iidKac_symmetric_sign_ae_full_degree_and_eventually_separable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      (∀ n : ℕ, (kacPolynomial ξ n).natDegree=n) ∧
      (∀ᶠ n : ℕ in atTop, ((kacPolynomial ξ n).map Complex.ofRealHom).Separable) := by
  have hSigns : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ j : ℕ, ξ j=1 ∨ ξ j=(-1:ℝ) := by
    apply ae_all_iff.mpr
    intro j
    have hM : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply j,(iidCoefficient_hasLaw ν j).map_eq⟩
    exact hM.quasiMeasurePreserving.ae (symmetric_sign_ae_signs_and_moments hp hn).1
  filter_upwards [hSigns,iidKac_symmetric_sign_ae_no_large_square_part hp hn,
    iidKac_symmetric_sign_ae_no_unit_square_divisor hp hn] with ξ hξ hLarge hUnit
  refine ⟨fun n => kacPolynomial_natDegree_of_last_ne_zero (by rcases hξ n with h | h <;> simp [h]),?_⟩
  filter_upwards [hLarge,hUnit] with n h₀ h₁
  have h := signPolynomial_separable_of_square_divisor_exclusions (Nat.succ_pos n)
    (kacSignBits (n+1) ξ) h₀ h₁.1 h₁.2
  rw [signPolynomialOfBool_map,signPolynomialOfBool_real_eq_kacPolynomial n hξ] at h
  exact h.map

end KacLimitSet2611
