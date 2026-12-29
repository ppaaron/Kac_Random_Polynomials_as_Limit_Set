import KacSecondMomentLimitSet.GuardedGaussianTubeTail
import KacSecondMomentLimitSet.GaussianLagBandDecomposition
import KacLimitSet2611.GaussianForwardSignedLaw
import KacFiniteMomentLimitSet.MeasurableAeException

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_signed_lag_band_tube_approximation (β : Bool → ℝ) (hβ : ∀ s, |β s| = 1)
    {m N : ℕ} (hm : 0 < m) {a b R ρ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hR : 0 ≤ R) (hρ : ρ ≤ 1/16)
    (hLeft : (1/2)*Real.log (m : ℝ)+R+1/4 ≤ a)
    (hRight : b ≤ (1/2)*Real.log ((m+N+1 : ℕ) : ℝ)-R-1/4) (h : ℝ) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ ((⌈(b-a)/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*
        (8*Real.exp (1/2 : ℝ))*Real.exp (-h/(32*Real.exp (-R))) ∧
      ∀ g ∉ E, ∀ s : Bool, ∀ z ∈ closedRealTube a b ρ,
        ‖gaussianComplexSechSeries (signedKacCoefficients (β s) g) z-
          lagBandComplexField (signedKacCoefficients (β s) g) m N z‖ ≤ h := by
  obtain ⟨E₁,hE₁,hProb₁,hBound⟩ := guarded_gaussian_tube_tail hm (by omega : m ≤ m+N+1)
    ha hab hR hρ hLeft hRight h
  have hPres (s : Bool) := signedKacCoefficients_measurePreserving (hβ s)
  have hPath : ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ s : Bool, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1/4 →
      gaussianComplexSechSeries (signedKacCoefficients (β s) g) z =
        lagBandComplexField (signedKacCoefficients (β s) g) m N z+
          maskedGaussianKacField {i | i < m ∨ m+N+1 ≤ i} (signedKacCoefficients (β s) g) z := by
    apply ae_all_iff.mpr
    intro s
    filter_upwards [(hPres s).quasiMeasurePreserving.ae gaussian_lag_band_decomposition_ae] with g hg
    exact hg m N
  obtain ⟨E₀,hE₀,hNull,hGood⟩ := measurable_exception_of_ae hPath
  let E₂ (s : Bool) := signedKacCoefficients (β s) ⁻¹' E₁
  have hE₂ (s : Bool) : MeasurableSet (E₂ s) := (hPres s).measurable hE₁
  have hProb₂ (s : Bool) : gaussianCoefficientMeasure.real (E₂ s) = gaussianCoefficientMeasure.real E₁ :=
    (hPres s).measureReal_preimage hE₁.nullMeasurableSet
  refine ⟨E₀ ∪ ⋃ s : Bool, E₂ s,hE₀.union (MeasurableSet.iUnion hE₂),?_,?_⟩
  · have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by simp only [Measure.real,hNull,ENNReal.toReal_zero]
    calc
      _ ≤ gaussianCoefficientMeasure.real E₀+gaussianCoefficientMeasure.real (⋃ s : Bool, E₂ s) := measureReal_union_le _ _
      _ ≤ 0+∑ s : Bool, gaussianCoefficientMeasure.real (E₂ s) :=
        add_le_add hNullReal.le (measureReal_iUnion_fintype_le E₂)
      _ = 2*gaussianCoefficientMeasure.real E₁ := by
        simp only [hProb₂,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,zero_add,Nat.cast_ofNat]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hProb₁ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  · intro g hg s z hz
    have hNo₀ : g ∉ E₀ := fun h => hg (Or.inl h)
    have hNo₂ : signedKacCoefficients (β s) g ∉ E₁ := fun h => hg (Or.inr (Set.mem_iUnion.mpr ⟨s,h⟩))
    obtain ⟨u,hu,hzu⟩ := hz
    have hGeom := complex_disk_real_geometry (ha.trans hu.1) (hzu.trans (hρ.trans (by norm_num)))
    rw [hGood g hNo₀ s z hGeom.1 hGeom.2.1,add_sub_cancel_left]
    exact hBound _ hNo₂ z ⟨u,hu,hzu⟩

end KacSecondMomentLimitSet
