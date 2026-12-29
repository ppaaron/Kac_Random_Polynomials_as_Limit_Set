import KacChapterSeven.RaceWinner

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def ratioTerm (D : ℕ) (z y : ℝ) := (z/y)^(D+1)

theorem ratio_integral {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : 0 < r) (z' : ℝ) :
    IntegrableOn (ratioTerm D z') (Ioi r) ∧
    (∫ y in Ioi r, ratioTerm D z' y) = z'/D*(z'/r)^D := by
  have h : -((D:ℝ)+1) < -1 := by linarith only [Nat.cast_pos (α:=ℝ) |>.mpr hD]
  have he : ratioTerm D z' =ᵐ[volume.restrict (Ioi r)]
      (fun y => z'^(D+1) * y^(-((D:ℝ)+1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hr.trans hy
    rw [ratioTerm,div_pow,Real.rpow_neg hp.le,
      show (D:ℝ)+1 = ((D+1:ℕ):ℝ) by simp,Real.rpow_natCast,div_eq_mul_inv]
  constructor
  · exact ((integrableOn_Ioi_rpow_of_lt h hr).const_mul _).congr he.symm
  · rw [integral_congr_ae he,integral_const_mul,integral_Ioi_rpow_of_lt h hr,
      show -((D:ℝ)+1)+1 = -(D:ℝ) by ring,Real.rpow_neg hr.le,Real.rpow_natCast,div_pow,pow_succ]
    ring

theorem ratio_region {D : ℕ} (hD : 0 < D) {z L : ℝ} (hz : 0 < z) (hl : 0 ≤ L) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Ioi z ∧
      (∀ y > z, 1-L ≤ ratioTerm D z y → y ∈ A) ∧
      (∫ y in A, ratioTerm D z y) ≤ z/D*L := by
  have h := ratio_integral hD hz z
  by_cases h₁ : 1 ≤ L
  · refine ⟨Ioi z,measurableSet_Ioi,Subset.refl _,fun _ hy _ => hy,?_⟩
    rw [h.2,div_self hz.ne',one_pow,mul_one]
    exact le_mul_of_one_le_right (by positivity) h₁
  have hp : 0 < 1-L := by linarith
  let b := (1-L)^((D:ℝ)⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := Real.rpow_le_one hp.le (sub_le_self _ hl) (by positivity)
  have he : b^D = 1-L := Real.rpow_inv_natCast_pow hp.le hD.ne'
  have hzr : z ≤ z/b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hz.le hb')
  refine ⟨Ioc z (z/b),measurableSet_Ioc,Ioc_subset_Ioi_self,?_,?_⟩
  · intro y hy hv
    have hy' := hz.trans hy
    have hu : b^D ≤ (z/y)^D := by
      rw [he]
      exact hv.trans (pow_le_pow_of_le_one (by positivity) ((div_le_one hy').mpr hy.le)
        (Nat.le_succ _))
    have ht := (pow_le_pow_iff_left₀ hb.le (by positivity) hD.ne').mp hu
    exact ⟨hy,(le_div_iff₀ hb).mpr (by rw [mul_comm]; exact (le_div_iff₀ hy').mp ht)⟩
  · have hu := ratio_integral hD (div_pos hz hb) z
    have hv := setIntegral_union (Ioc_disjoint_Ioi (le_refl (z/b))) measurableSet_Ioi
      (h.1.mono_set (show Ioc z (z/b) ⊆ Ioi z from Ioc_subset_Ioi_self)) hu.1
    rw [Ioc_union_Ioi_eq_Ioi hzr,h.2,hu.2,div_self hz.ne',one_pow,mul_one,
      show z/(z/b)=b by field_simp,he] at hv
    linarith only [hv]

end KacChapterSeven
