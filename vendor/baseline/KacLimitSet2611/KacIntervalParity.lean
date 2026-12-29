import KacLimitSet2611.KacBilateralCoupling

/-! Interleaving two independent couplings controls signed interval sums. -/
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory

namespace KacLimitSet2611

theorem kacSignedPrefixDifference_interleave
    (x y g h : ℕ → ℝ) {σ : ℝ} (hσ : |σ|=1) (n : ℕ) :
    kacSignedPrefixDifference (interleaveKacCoefficients x y) (interleaveKacCoefficients g h) σ n =
      kacSignedPrefixDifference x g 1 ((n+1)/2)+σ*kacSignedPrefixDifference y h 1 (n/2) := by
  let m := n/2
  have hsplit : n=2*m ∨ n=2*m+1 := by unfold m; omega
  rcases hsplit with he | he
  · have h₁ : (n+1)/2=m := by omega
    have h₂ : n/2=m := rfl
    rw [h₁,h₂]
    exact he ▸ kacSignedPrefixDifference_interleave_even x y g h hσ m
  · have h₁ : (n+1)/2=m+1 := by omega
    have h₂ : n/2=m := rfl
    rw [h₁,h₂]
    exact he ▸ kacSignedPrefixDifference_interleave_odd x y g h hσ m

def kacSignedIntervalDifference (x g : ℕ → ℝ) (σ : ℝ) (a b : ℕ) : ℝ :=
  ∑ i∈Finset.Ico a b,σ^i*(x i-g i)

theorem kacSignedIntervalDifference_eq_prefix_sub (x g : ℕ → ℝ) (σ : ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    kacSignedIntervalDifference x g σ a b =
      kacSignedPrefixDifference x g σ b-kacSignedPrefixDifference x g σ a := by
  exact Finset.sum_Ico_eq_sub _ hab

theorem kacSignedIntervalDifference_interleave
    (x y g h : ℕ → ℝ) {σ : ℝ} (hσ : |σ|=1) {a b : ℕ} (hab : a≤b) :
    kacSignedIntervalDifference (interleaveKacCoefficients x y) (interleaveKacCoefficients g h) σ a b =
      kacSignedIntervalDifference x g 1 ((a+1)/2) ((b+1)/2) +
        σ*kacSignedIntervalDifference y h 1 (a/2) (b/2) := by
  rw [kacSignedIntervalDifference_eq_prefix_sub _ _ _ hab,
    kacSignedPrefixDifference_interleave _ _ _ _ hσ,
    kacSignedPrefixDifference_interleave _ _ _ _ hσ,
    kacSignedIntervalDifference_eq_prefix_sub _ _ _ (by omega : (a+1)/2≤(b+1)/2),
    kacSignedIntervalDifference_eq_prefix_sub _ _ _ (by omega : a/2≤b/2)]
  ring

theorem abs_kacSignedPrefixDifference_reverse_eq_interval
    (x g : ℕ → ℝ) {σ : ℝ} (hσ : |σ|=1) {n k : ℕ} (hk : k≤n+1) :
    |kacSignedPrefixDifference (reverseKacCoefficients n x) (reverseKacCoefficients n g) σ k| =
      |kacSignedIntervalDifference x g σ (n+1-k) (n+1)| := by
  rw [kacSignedPrefixDifference_reverse_eq _ _ hσ hk,abs_mul,abs_pow,hσ,one_pow,one_mul,
    kacSignedIntervalDifference_eq_prefix_sub _ _ _ (Nat.sub_le _ _)]

theorem exists_bilateralKacGaussianCoupling_of_interleave_property
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ g : Ω → ℕ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν))
    (hg : MeasurePreserving g μ gaussianCoefficientMeasure)
    {R S : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (hR : ∀ᵐ ω ∂μ, R (ξ ω) (g ω))
    (hS : ∀ x y gx gy, R x gx → R y gy →
      S (interleaveKacCoefficients x y) (interleaveKacCoefficients gx gy)) :
    ∃ (X : (Ω × Ω) × (ℕ → ℝ) → ℕ → ℝ) (G : (Ω × Ω) × (ℕ → ℝ) → ℤ → ℝ),
      MeasurePreserving X ((μ.prod μ).prod gaussianCoefficientMeasure) (iidCoefficientMeasure ν) ∧
      MeasurePreserving G ((μ.prod μ).prod gaussianCoefficientMeasure) gaussianBilateralMeasure ∧
      ∀ᵐ ω ∂((μ.prod μ).prod gaussianCoefficientMeasure),
        S (X ω) (gaussianForwardCoefficients (G ω)) := by
  let P := μ.prod μ
  let Q := P.prod gaussianCoefficientMeasure
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  let Xi (p : Ω × Ω) := interleaveKacCoefficients (ξ p.1) (ξ p.2)
  let Gi (p : Ω × Ω) := interleaveKacCoefficients (g p.1) (g p.2)
  let X (p : (Ω × Ω) × (ℕ → ℝ)) := Xi p.1
  let G (p : (Ω × Ω) × (ℕ → ℝ)) := e.symm (Gi p.1,p.2)
  have hXi : MeasurePreserving Xi P (iidCoefficientMeasure ν) :=
    (measurePreserving_interleaveKacCoefficients ν).comp (hξ.prod hξ)
  have hIG : MeasurePreserving
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) => interleaveKacCoefficients p.1 p.2)
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) gaussianCoefficientMeasure := by
    simpa only [iidCoefficientMeasure_gaussian] using
      measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  have hGi : MeasurePreserving Gi P gaussianCoefficientMeasure := hIG.comp (hg.prod hg)
  have hB : MeasurePreserving e gaussianBilateralMeasure
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) := by
    simpa only [iidCoefficientMeasure_gaussian] using
      measurePreserving_iidCoefficientSplit Equiv.intEquivNatSumNat.symm (gaussianReal 0 1)
  have hf (p : (Ω × Ω) × (ℕ → ℝ)) : gaussianForwardCoefficients (G p)=Gi p.1 := by
    funext j
    exact congrArg (fun x : (ℕ → ℝ) × (ℕ → ℝ) => x.1 j) (e.apply_symm_apply (Gi p.1,p.2))
  refine ⟨X,G,hXi.comp measurePreserving_fst, (MeasurePreserving.symm e hB).comp
    (hGi.prod (MeasurePreserving.id gaussianCoefficientMeasure)),?_⟩
  have h₀ : ∀ᵐ p ∂ P, R (ξ p.1) (g p.1) :=
    measurePreserving_fst.quasiMeasurePreserving.ae hR
  have h₁ : ∀ᵐ p ∂ P, R (ξ p.2) (g p.2) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hR
  have h : ∀ᵐ p ∂ P, S (Xi p) (Gi p) := by
    filter_upwards [h₀,h₁] with p hp hq
    exact hS _ _ _ _ hp hq
  have h' : ∀ᵐ p ∂ Q, S (Xi p.1) (Gi p.1) := measurePreserving_fst.quasiMeasurePreserving.ae h
  filter_upwards [h'] with p hp
  rw [hf p]
  exact hp

end KacLimitSet2611

