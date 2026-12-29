import KacLimitSet2611.KacSupportSampling
import KacLimitSet2611.KacSmallNonzeroMass
import KacLimitSet2611.GaussianEndpointParameters

/-! Rare small nonzero initial coefficients along all reversed rows.
The sum of the row probabilities is finite without independence between rows. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace KacLimitSet2611

def reverseInitialKacIndex (n j : ℕ) : ℕ := if j≤n then n-j else j

theorem reverseInitialKacIndex_injective (n : ℕ) : Function.Injective (reverseInitialKacIndex n) := by
  intro i j h
  unfold reverseInitialKacIndex at h
  split_ifs at h <;> omega

theorem measurePreserving_reverseInitialKacCoefficients (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun ξ : ℕ → ℝ => fun j => ξ (reverseInitialKacIndex n j))
      (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) :=
  measurePreserving_iidCoefficientReindex ν _ (reverseInitialKacIndex_injective n)

theorem kacFirstSmallNonzeroEvent_congr_abs {ξ η : ℕ → ℝ} {n k : ℕ} {b : ℝ}
    (h : ∀ j < n, |ξ j| = |η j|) :
    ξ ∈ kacFirstSmallNonzeroEvent n k b ↔ η ∈ kacFirstSmallNonzeroEvent n k b := by
  classical
  have he : kacActiveIndices n ξ = kacActiveIndices n η := by
    unfold kacActiveIndices
    apply Finset.filter_congr
    intro j hj
    calc
      ξ j ≠ 0 ↔ |ξ j| ≠ 0 := abs_ne_zero.symm
      _ ↔ |η j| ≠ 0 := by rw [h j (Finset.mem_range.mp hj)]
      _ ↔ η j ≠ 0 := abs_ne_zero
  change (k ≤ (kacActiveIndices n ξ).card ∧
    ∀ j ∈ firstKacSupportIndices k (kacActiveIndices n ξ), |ξ j|<b) ↔ _
  rw [he]
  have hb (j : ℕ) (hj : j ∈ firstKacSupportIndices k (kacActiveIndices n η)) :
      |ξ j| = |η j| := by
    apply h j
    have hmem := firstKacSupportIndices_subset _ _ hj
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  constructor
  · rintro ⟨hk,hk'⟩
    exact ⟨hk,fun j hj => (hb j hj).symm.trans_lt (hk' j hj)⟩
  · rintro ⟨hk,hk'⟩
    exact ⟨hk,fun j hj => (hb j hj).trans_lt (hk' j hj)⟩

theorem exists_ae_avoid_first_small_nonzero_reverse (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν ({0}ᶜ : Set ℝ) ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ b > (0:ℝ), ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      (fun j => ξ (reverseInitialKacIndex n j)) ∉
        kacFirstSmallNonzeroEvent (n+1) ⌊a*Real.log ((n:ℝ)+1)⌋₊ b := by
  let q := Real.exp (-3/a)
  obtain ⟨b,hb,hq⟩ := exists_small_nonzero_mass_ratio_le ν hν
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (-3/a)))
  refine ⟨b,hb,?_⟩
  let μ := iidCoefficientMeasure ν
  let K (n : ℕ) := ⌊a*Real.log ((n:ℝ)+1)⌋₊
  let E (n : ℕ) := (fun ξ : ℕ → ℝ => fun j => ξ (reverseInitialKacIndex n j)) ⁻¹'
    kacFirstSmallNonzeroEvent (n+1) (K n) b
  have hs : Summable (fun n : ℕ => (((n:ℝ)+1)^3)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-3:ℝ)< -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-3:ℝ) = (((n:ℝ)+1)^3)⁻¹ := by
      rw [show (-3:ℝ) = -(3:ℝ) by rfl,Real.rpow_neg (by positivity),←Real.rpow_natCast]
      norm_num
    simpa only [Nat.cast_add,Nat.cast_one,he] using h
  change ∀ᵐ ξ ∂μ, ∀ᶠ n : ℕ in atTop, ξ ∉ E n
  apply ae_eventually_notMem_of_summable_measureReal
  refine (hs.mul_left (Real.exp (3/a))).of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
  intro n
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have hpre : μ.real (E n) = μ.real (kacFirstSmallNonzeroEvent (n+1) (K n) b) :=
    (measurePreserving_reverseInitialKacCoefficients ν n).measureReal_preimage
      (measurableSet_kacFirstSmallNonzeroEvent _ _ _).nullMeasurableSet
  have hbound := (iidCoefficientMeasure_first_small_nonzero_le ν hν (n+1) (K n) b).trans
    (pow_le_pow_left' (show _ ≤ ENNReal.ofReal q from hq) (K n))
  rw [hpre,measureReal_def]
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hbound
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  change _ ≤ Real.exp (3/a)*(N^3)⁻¹
  refine hreal.trans ?_
  rw [←Real.exp_nat_mul]
  have hfloor : a*Real.log N < (K n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (K n:ℝ)*(-3/a) ≤ 3/a - 3*Real.log N := by
    have hh := mul_le_mul_of_nonneg_left hfloor.le (show 0≤3/a by positivity)
    have hh' : (3/a)*(a*Real.log N)=3*Real.log N := by field_simp
    rw [hh'] at hh
    calc
      _ = 3/a - (3/a)*((K n:ℝ)+1) := by ring
      _ ≤ _ := sub_le_sub_left hh _
  have hle := Real.exp_le_exp.mpr he
  rw [Real.exp_sub, show 3*Real.log N = (3:ℕ)*Real.log N by norm_num,
    Real.exp_nat_mul (n := 3),Real.exp_log hN,div_eq_mul_inv] at hle
  exact hle

end KacLimitSet2611

