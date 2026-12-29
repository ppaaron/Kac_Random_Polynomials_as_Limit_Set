import KacLimitSet2611.GaussianSquareRootPrefix
import KacLimitSet2611.GaussianForwardCoordinates

/-! The Gaussian square-root prefix envelope transfers to the coupled
finite reciprocal rows, simultaneously for both signs. -/
open Filter MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem ae_reversedKac_signed_squareRoot_prefix_bound_of_logarithmic_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω))) :
    ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1, ∀ σ : ℝ, |σ|=1 →
      |∑ j ∈ Finset.range k, signedKacCoefficients σ (reverseKacCoefficients n (ξ ω)) j| ≤
        A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
  let B (n : ℕ) (ω : Ω) := gaussianBackwardCoefficients (n:ℤ) (g ω)
  have hB (n : ℕ) : MeasurePreserving (B n) μ gaussianCoefficientMeasure :=
    (show MeasurePreserving (gaussianBackwardCoefficients (n:ℤ)) gaussianBilateralMeasure
      gaussianCoefficientMeasure from ⟨measurable_gaussianBackwardCoefficients _,gaussianBackwardCoefficients_map _⟩).comp hg
  have hp := ae_gaussian_row_squareRoot_prefix_bound B hB
  have hn := ae_gaussian_row_squareRoot_prefix_bound (fun n => alternatingKacCoefficients ∘ B n)
    (fun n => alternatingKacCoefficients_preserving.comp (hB n))
  filter_upwards [hp,hn,hc] with ω h₁ h₂ ⟨C,hC,hξ⟩
  refine ⟨6+4*C,by linarith only [hC],?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℕ)] with n hp hn hn₀ k hk σ hσ
  let G := reverseKacCoefficients n (gaussianForwardCoefficients (g ω))
  let X := reverseKacCoefficients n (ξ ω)
  let L := Real.log ((n:ℝ)+1)
  let W := Real.sqrt ((k:ℝ)+1)
  have he (j : ℕ) (hj : j ∈ Finset.range k) : G j=B n ω j := by
    have hkn : j≤n := Nat.le_of_lt_succ ((Finset.mem_range.mp hj).trans_le hk)
    simp only [G,B,reverseKacCoefficients,gaussianForwardCoefficients,gaussianBackwardCoefficients,Nat.cast_sub hkn]
  have hg' : |∑ j ∈ Finset.range k, signedKacCoefficients σ G j|≤6*L*W := by
    rw [show (∑ j ∈ Finset.range k, signedKacCoefficients σ G j) =
      (∑ j ∈ Finset.range k, signedKacCoefficients σ (B n ω) j) from
        Finset.sum_congr rfl (fun j hj => by rw [signedKacCoefficients,signedKacCoefficients,he j hj])]
    have hσ' : σ=1 ∨ σ=(-1:ℝ) := (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ
    rcases hσ' with rfl | rfl
    · simpa only [signedKacCoefficients,one_pow,one_mul] using hp k hk
    · exact hn k hk
  have hlog : Real.log ((n:ℝ)+3)≤2*L := by
    have h₃ : (1:ℝ)≤n := by exact_mod_cast hn₀
    have hN : (n:ℝ)+3≤((n:ℝ)+1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₃) (show 0≤(n:ℝ)+2 by positivity)]
    simpa only [L,Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hN
  have hL : 0≤L := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hW : 1≤W := by
    unfold W
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hd := abs_kacSignedPrefixDifference_reverse_le hC hξ hσ hk
  have hD : |kacSignedPrefixDifference X G σ k|≤(4*C)*L*W := by
    calc
      _ ≤ 2*C*Real.log ((n:ℝ)+3) := hd
      _ ≤ (2*C)*(2*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (4*C)*L := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hW
  have hsum : (∑ j ∈ Finset.range k, signedKacCoefficients σ X j) =
      kacSignedPrefixDifference X G σ k+(∑ j ∈ Finset.range k, signedKacCoefficients σ G j) := by
    simp only [signedKacCoefficients,kacSignedPrefixDifference,mul_sub,Finset.sum_sub_distrib,
      sub_add_cancel]
  rw [hsum]
  exact (abs_add_le _ _).trans ((add_le_add hD hg').trans_eq (by ring))

end KacLimitSet2611

