import Mathlib

/-! A repeated factor in characteristic zero lifts to a monic integer
square factor. A unit constant coefficient forces the factor's
constant coefficient to be a unit as well. -/
open Polynomial

namespace KacLimitSet2611

theorem exists_monic_integer_square_factor_of_not_separable
    {p : ℤ[X]} (hp : p.Monic) (hc : IsUnit (p.coeff 0))
    (hs : ¬ (p.map (algebraMap ℤ ℚ)).Separable) :
    ∃ F : ℤ[X], F.Monic ∧ 0<F.natDegree ∧ IsUnit (F.coeff 0) ∧ F^2 ∣ p := by
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hb : ¬ Squarefree (p.map (algebraMap ℤ ℚ)) :=
    fun h => hs (PerfectField.separable_iff_squarefree.mpr h)
  change ¬ ∀ g : ℚ[X], g*g ∣ p.map (algebraMap ℤ ℚ) → IsUnit g at hb
  obtain ⟨g,hbad⟩ := not_forall.mp hb
  have hg : g*g ∣ p.map (algebraMap ℤ ℚ) := by
    by_contra h
    exact hbad (fun hd => False.elim (h hd))
  have hgu : ¬ IsUnit g := fun hh => hbad (fun _ => hh)
  have hgP : g ∣ p.map (algebraMap ℤ ℚ) := (dvd_mul_right g g).trans hg
  have hg₀ : g≠0 := ne_zero_of_dvd_ne_zero (hp.map _).ne_zero hgP
  let f := g*C g.leadingCoeff⁻¹
  have hf : f.Monic := monic_mul_leadingCoeff_inv hg₀
  have hfg : g=f*C g.leadingCoeff := by
    unfold f
    rw [mul_assoc,←C_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg₀),C_1,mul_one]
  have hfgdvd : f ∣ g := ⟨C g.leadingCoeff,hfg⟩
  have hb' : f^2 ∣ p.map (algebraMap ℤ ℚ) := by
    rw [pow_two]
    exact (mul_dvd_mul hfgdvd hfgdvd).trans hg
  obtain ⟨F,hF⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp (hfgdvd.trans hgP)
  rw [hf.leadingCoeff,C_1,mul_one] at hF
  have hFm : F.Monic := by
    unfold Monic
    apply IsFractionRing.injective ℤ ℚ
    rw [←leadingCoeff_map_of_injective (IsFractionRing.injective ℤ ℚ),hF,hf.leadingCoeff,map_one]
  have hFn : 0<F.natDegree := by
    by_contra! h
    have hD : F.natDegree=0 := Nat.eq_zero_of_le_zero h
    have hOne : F=1 := by
      have hc₀ : F.coeff 0=1 := by simpa only [hD] using hFm.coeff_natDegree
      rw [eq_C_of_natDegree_eq_zero hD,hc₀,C_1]
    have hfone : f=1 := by rw [←hF,hOne,Polynomial.map_one]
    apply hgu
    rw [hfg,hfone,one_mul,isUnit_C]
    exact (leadingCoeff_ne_zero.mpr hg₀).isUnit
  have hMap : (F^2).map (algebraMap ℤ ℚ) ∣ p.map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_pow,hF]
    exact hb'
  have hdvd : F^2 ∣ p := hp.dvd_of_fraction_map_dvd_fraction_map (hFm.pow 2) hMap
  have hu : IsUnit ((F.coeff 0)^2) := by
    have h := map_dvd (constantCoeff : ℤ[X] →+* ℤ) hdvd
    rw [map_pow] at h
    exact isUnit_of_dvd_unit h hc
  exact ⟨F,hFm,hFn,isUnit_of_mul_isUnit_left (by simpa only [pow_two] using hu),hdvd⟩

end KacLimitSet2611
