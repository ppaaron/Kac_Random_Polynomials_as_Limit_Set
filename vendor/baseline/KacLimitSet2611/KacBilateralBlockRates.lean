import KacLimitSet2611.KacGrowingBlockCoupling
import KacLimitSet2611.KacPowerBlockRate
import KacLimitSet2611.KacSubpowerBlockRate
import KacLimitSet2611.KacIntervalParity

/-! The two growing-block rates survive independent parity interleaving
and extension to a bilateral Gaussian sequence. -/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators MeasureTheory

namespace KacLimitSet2611

abbrev KacBlockPairPath (d : ℕ → ℕ) :=
  (k : ℕ) → (Fin (d k) → ℝ) × (Fin (d k) → ℝ)

abbrev KacBilateralBlockSpace (d : ℕ → ℕ) :=
  (KacBlockPairPath d × KacBlockPairPath d) × (ℕ → ℝ)

def KacPowerIntervalApproximation (x g : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, a≤b → b≤n → ∀ σ : ℝ, |σ|=1 →
    |kacSignedIntervalDifference x g σ a b| ≤ 2*(n:ℝ)^(1/2-1/65536:ℝ)

noncomputable def kacSlowReverseAdditive (n : ℕ) : ℝ :=
  2*Real.exp (2*(kacCouplingLog (n+1))^(7/8:ℝ))

noncomputable def kacSlowReverseRelative (n : ℕ) : ℝ :=
  2*Real.exp (-(kacCouplingLog ((n+1)/2))^(7/8:ℝ)/16384)

def KacSlowReversePrefixApproximation (x g : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k≤n+1, ∀ σ : ℝ, |σ|=1 →
    |kacSignedPrefixDifference (reverseKacCoefficients n x) (reverseKacCoefficients n g) σ k| ≤
      kacSlowReverseAdditive n+kacSlowReverseRelative n*Real.sqrt ((k:ℝ)+1)

theorem kacSignedIntervalDifference_one (x g : ℕ → ℝ) (a b : ℕ) :
    kacSignedIntervalDifference x g 1 a b=kacIntervalDifference x g a b := by
  simp only [kacSignedIntervalDifference,kacIntervalDifference,one_pow,one_mul]

theorem exists_kacPowerIntervalApproximation
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ μ : Measure (KacBilateralBlockSpace kacPowerBlockLength), IsProbabilityMeasure μ ∧
      ∃ X G, MeasurePreserving X μ (iidCoefficientMeasure ν) ∧
        MeasurePreserving G μ gaussianBilateralMeasure ∧
        ∀ᵐ ω ∂ μ, KacPowerIntervalApproximation (X ω) (gaussianForwardCoefficients (G ω)) := by
  obtain ⟨m,hm,x,g,hx,hg,C,hC,h⟩ :=
    exists_iid_gaussian_growingBlock_coupling hExp hmean hsq kacPowerBlockLength_pos
      monotone_kacPowerBlockLength kacCouplingCutoff
  letI : IsProbabilityMeasure m := hm
  have he : ∀ᵐ ω ∂ m, ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, a≤b → b≤n →
      |kacIntervalDifference (x ω) (g ω) a b| ≤ (n:ℝ)^(1/2-1/65536:ℝ) := by
    filter_upwards [h] with ω hω
    filter_upwards [hω,eventually_powerBlock_interval_error_le hC] with n hn hrate a b hab hbn
    exact (hn a b hab hbn).trans (hrate a b hbn)
  have hi (x y g h : ℕ → ℝ)
      (hx : ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, a≤b → b≤n →
        |kacIntervalDifference x g a b| ≤ (n:ℝ)^(1/2-1/65536:ℝ))
      (hy : ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, a≤b → b≤n →
        |kacIntervalDifference y h a b| ≤ (n:ℝ)^(1/2-1/65536:ℝ)) :
      KacPowerIntervalApproximation (interleaveKacCoefficients x y) (interleaveKacCoefficients g h) := by
    unfold KacPowerIntervalApproximation
    filter_upwards [hx,hy] with n hxn hyn a b hab hbn σ hσ
    rw [kacSignedIntervalDifference_interleave _ _ _ _ hσ hab]
    apply (abs_add_le _ _).trans
    rw [abs_mul,hσ,one_mul,kacSignedIntervalDifference_one,kacSignedIntervalDifference_one]
    exact (add_le_add (hxn _ _ (by omega) (by omega)) (hyn _ _ (by omega) (by omega))).trans_eq (by ring)
  obtain ⟨X,G,hX,hG,hA⟩ :=
    exists_bilateralKacGaussianCoupling_of_interleave_property x g hx hg he hi
  exact ⟨_,inferInstance,X,G,hX,hG,hA⟩

theorem monotone_kacCouplingLog_rpow : Monotone (fun n => (kacCouplingLog n)^(7/8:ℝ)) := by
  intro n m hnm
  apply Real.rpow_le_rpow (kacCouplingLog_pos n).le _ (by norm_num)
  apply Real.log_le_log (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr hnm) 2

theorem kacSlowReversePrefixApproximation_of_interleave_terminal_error (x y g h : ℕ → ℝ)
    (hx : ∀ᶠ n : ℕ in atTop, ∀ a≤n, |kacIntervalDifference x g a n| ≤
      Real.exp (2*(kacCouplingLog n)^(7/8:ℝ))+
        Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/16384)*Real.sqrt ((n-a:ℕ):ℝ))
    (hy : ∀ᶠ n : ℕ in atTop, ∀ a≤n, |kacIntervalDifference y h a n| ≤
      Real.exp (2*(kacCouplingLog n)^(7/8:ℝ))+
        Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/16384)*Real.sqrt ((n-a:ℕ):ℝ)) :
    KacSlowReversePrefixApproximation (interleaveKacCoefficients x y) (interleaveKacCoefficients g h) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp hx
  obtain ⟨V,hV⟩ := eventually_atTop.mp hy
  unfold KacSlowReversePrefixApproximation
  filter_upwards [eventually_ge_atTop (2*(U+V))] with n hn k hk σ hσ
  let a := n+1-k
  let b := n+1
  let W := Real.sqrt ((k:ℝ)+1)
  let M := Real.exp (2*(kacCouplingLog (n+1))^(7/8:ℝ))
  let E := Real.exp (-(kacCouplingLog ((n+1)/2))^(7/8:ℝ)/16384)
  have hab : a≤b := Nat.sub_le _ _
  have h₀ (i j : ℕ) (_hij : i≤j) (hj : j≤n+1) (hj' : (n+1)/2≤j) (hL : j-i≤k) :
      Real.exp (2*(kacCouplingLog j)^(7/8:ℝ))+
        Real.exp (-(kacCouplingLog j)^(7/8:ℝ)/16384)*Real.sqrt ((j-i:ℕ):ℝ)≤M+E*W := by
    apply add_le_add
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (monotone_kacCouplingLog_rpow hj) (by norm_num))
    · have he : Real.exp (-(kacCouplingLog j)^(7/8:ℝ)/16384)≤E := by
        apply Real.exp_le_exp.mpr
        have h' := monotone_kacCouplingLog_rpow hj'
        linarith only [h']
      have hS : Real.sqrt ((j-i:ℕ):ℝ)≤W := by
        apply Real.sqrt_le_sqrt
        exact (Nat.cast_le.mpr hL).trans (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul he hS (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hfirst := (hU ((b+1)/2) (by unfold b; omega) ((a+1)/2) (by omega)).trans
    (h₀ ((a+1)/2) ((b+1)/2) (by omega) (by unfold b; omega)
      (by unfold b; omega) (by unfold a b; omega))
  have hsecond := (hV (b/2) (by unfold b; omega) (a/2) (by omega)).trans
    (h₀ (a/2) (b/2) (by omega) (by unfold b; omega)
      (by unfold b; omega) (by unfold a b; omega))
  rw [abs_kacSignedPrefixDifference_reverse_eq_interval _ _ hσ hk]
  change |kacSignedIntervalDifference (interleaveKacCoefficients x y) (interleaveKacCoefficients g h) σ a b|≤_
  rw [kacSignedIntervalDifference_interleave _ _ _ _ hσ hab]
  apply (abs_add_le _ _).trans
  rw [abs_mul,hσ,one_mul,kacSignedIntervalDifference_one,kacSignedIntervalDifference_one]
  exact (add_le_add hfirst hsecond).trans_eq (by
    change (M+E*W)+(M+E*W)=2*M+(2*E)*W
    ring)

theorem exists_kacSlowReversePrefixApproximation
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ μ : Measure (KacBilateralBlockSpace kacSubpowerBlockLength), IsProbabilityMeasure μ ∧
      ∃ X G, MeasurePreserving X μ (iidCoefficientMeasure ν) ∧
        MeasurePreserving G μ gaussianBilateralMeasure ∧
        ∀ᵐ ω ∂ μ, KacSlowReversePrefixApproximation (X ω) (gaussianForwardCoefficients (G ω)) := by
  obtain ⟨m,hm,x,g,hx,hg,C,hC,h⟩ :=
    exists_iid_gaussian_growingBlock_coupling hExp hmean hsq kacSubpowerBlockLength_pos
      monotone_kacSubpowerBlockLength kacCouplingCutoff
  letI : IsProbabilityMeasure m := hm
  have he : ∀ᵐ ω ∂ m, ∀ᶠ n : ℕ in atTop, ∀ a≤n, |kacIntervalDifference (x ω) (g ω) a n| ≤
      Real.exp (2*(kacCouplingLog n)^(7/8:ℝ))+
        Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/16384)*Real.sqrt ((n-a:ℕ):ℝ) := by
    filter_upwards [h] with ω hω
    filter_upwards [hω,eventually_subpowerBlock_terminal_error_le hC] with n hn hrate a ha
    exact (hn a n ha le_rfl).trans (hrate a ha)
  obtain ⟨X,G,hX,hG,hA⟩ :=
    exists_bilateralKacGaussianCoupling_of_interleave_property x g hx hg he
      kacSlowReversePrefixApproximation_of_interleave_terminal_error
  exact ⟨_,inferInstance,X,G,hX,hG,hA⟩

end KacLimitSet2611

