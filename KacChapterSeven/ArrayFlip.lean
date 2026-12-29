import KacChapterSeven.FeatureTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def flipZone (S : Finset ℕ) (u v a : ℝ) :=
  {w : ℕ → ℝ | margin a (sampled S w u) (sampled S w v)}

theorem flipZone_eq (S : Finset ℕ) (u v a : ℝ) :
    flipZone S u v a = vectorSum (features u v) S ⁻¹' pairOpen a := by
  ext w
  rw [Set.mem_preimage,vectorSum_pair]
  rfl

theorem flipZone_meas (S : Finset ℕ) (u v a : ℝ) :
    MeasurableSet (flipZone S u v a) := by
  rw [flipZone_eq]
  exact (isOpen_pairOpen _).measurableSet.preimage (vectorSum_meas _ _)

def ArrayReady (ν : Measure ℝ) (M N : ℕ) (p q δ : ℝ) : Prop :=
  (∫ x, x ∂ν) = 0 ∧ (∫ x, x ^ 2 ∂ν) = 1 ∧ Integrable (fun x => |x|^3) ν ∧
  (third ν + third (gaussianReal 0 1)) * (4 * Real.exp (-p)) ≤ δ ∧
  ∃ C : ℝ, C ≤ N*Real.exp (-2*q) ∧
    2*(M * (2*Real.exp (-p))^2 + Real.exp (-C)^2) ≤ δ

theorem array_flips {c : ℝ} (hc : 0 < c) (hc' : c < 1/π) :
    ∃ h > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (M N : ℕ) (p q : ℝ),
        ArrayReady ν M N p q δ →
        ∀ u : ℝ, |u| ∈ Icc p q → |u+h| ∈ Icc p q →
          c*h < (iidCoefficientMeasure ν).real (flipZone (Finset.Ico M N) u (u+h) a) := by
  obtain ⟨h,hh,a,ha,δ,hδ,H⟩ := mesh_transfer hc hc'
  refine ⟨h,hh,a,ha,δ,hδ,?_⟩
  intro ν _ M N p q hr u hu hv
  obtain ⟨hm,hs,hi,hb,C,hC,he⟩ := hr
  let S := Finset.Ico M N
  let V := vectorSum (features u (u+h)) S
  have hV : Measurable V := vectorSum_meas _ _
  have hp : IsProbabilityMeasure ((iidCoefficientMeasure ν).map V) :=
    Measure.isProbabilityMeasure_map hV.aemeasurable
  have hz : (iidCoefficientMeasure ν).real (flipZone S u (u+h) a) =
      ((iidCoefficientMeasure ν).map V).real (pairOpen a) := by
    rw [Measure.real,Measure.real, Measure.map_apply hV (isOpen_pairOpen a).measurableSet,
      flipZone_eq]
  rw [hz]
  apply H _ hp
  rw [← pair_translate u]
  apply charClose_of_array hm hs hi (gaussianPair_meas _ _) (gaussianPair_sum _ _) _ hb
    (features_energy _ _ _)
  · intro n
    simp_rw [features,vec₂_sq,Finset.sum_add_distrib]
    rw [two_mul] at he
    exact (add_le_add (sech_missing hu.1 hu.2 hC M n) (sech_missing hv.1 hv.2 hC M n)).trans he
  · intro i
    apply le_of_sq_le_sq _ (by positivity)
    rw [features,vec₂_sq, ← sq_abs,← sq_abs (sechFeature i (u+h))]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (sech_envelope hu.1 i) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (sech_envelope hv.1 i) 2
    nlinarith [sq_nonneg (Real.exp (-p))]

end KacChapterSeven
