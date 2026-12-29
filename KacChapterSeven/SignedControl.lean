import KacChapterSeven.TriangularControl
import KacLimitSet2611.KacIntervalParity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def SignedIntervals (n : ℕ) (U E : ℝ) (x g : Path) :=
  ∀ σ : ℝ, |σ| = 1 → ∀ i j : ℕ, i ≤ j → j ≤ n →
    |kacSignedIntervalDifference x g σ i j| ≤ U + E * Real.sqrt (j-i:ℕ)

def signedMiss (n : ℕ) (U E : ℝ) :=
  {z : Path × Path | SignedIntervals n U E z.1 z.2}ᶜ

theorem signedMiss_meas (n : ℕ) (U E : ℝ) : MeasurableSet (signedMiss n U E) := by
  let G (σ : ℝ) := {z : Path × Path | ∀ i j : ℕ, i ≤ j → j ≤ n →
    |kacSignedIntervalDifference z.1 z.2 σ i j| ≤ U + E * Real.sqrt (j-i:ℕ)}
  have hm (σ : ℝ) : MeasurableSet (G σ) := by
    simp only [G,setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by unfold kacSignedIntervalDifference; fun_prop) measurable_const
  have he : signedMiss n U E = (G 1 ∩ G (-1))ᶜ := by
    unfold signedMiss
    congr 1
    ext z
    constructor
    · intro h
      exact ⟨h 1 (by norm_num),h (-1) (by norm_num)⟩
    · intro hz σ hσ
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
      · exact hz.1
      · exact hz.2
  rw [he]
  exact ((hm _).inter (hm _)).compl

theorem signed_interleave {n : ℕ} {U E : ℝ} {x y g h : Path}
    (he : 0 ≤ E) (hx : IntervalControl n U E x g) (hy : IntervalControl n U E y h) :
    SignedIntervals n (2*U) (2*E) (interleaveKacCoefficients x y)
      (interleaveKacCoefficients g h) := by
  intro σ hσ i j hij hj
  rw [kacSignedIntervalDifference_interleave _ _ _ _ hσ hij]
  apply (abs_add_le _ _).trans
  rw [abs_mul,hσ,one_mul]
  simp only [kacSignedIntervalDifference,one_pow,one_mul]
  rw [mul_assoc,← mul_add,two_mul]
  refine add_le_add ((hx _ _ (by omega) (by omega)).trans ?_)
    ((hy _ _ (by omega) (by omega)).trans ?_) <;>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) he)

theorem signed_triangular_control (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      BoundedUnit (logHorizon n) ν →
      ∃ Q, CoupledToGaussian ν Q ∧
        Q.real (signedMiss n (2*logHorizon n ^ basePower P) (2*((logHorizon n ^ P)⁻¹))) ≤
          2*pathLoss n := by
  filter_upwards [triangular_control P] with n hn
  intro ν _ hν
  obtain ⟨R,hR,hc⟩ := hn _ hν
  letI := hR.1
  let Ω := Path × Path
  let μ := R.prod R
  have hx : MeasurePreserving Prod.fst R (iidCoefficientMeasure ν) := ⟨measurable_fst,hR.2.1⟩
  have hg : MeasurePreserving Prod.snd R gaussianCoefficientMeasure := ⟨measurable_snd,hR.2.2⟩
  let X (p : Ω × Ω) := interleaveKacCoefficients p.1.1 p.2.1
  let G (p : Ω × Ω) := interleaveKacCoefficients p.1.2 p.2.2
  have hX : MeasurePreserving X μ (iidCoefficientMeasure ν) :=
    (measurePreserving_interleaveKacCoefficients ν).comp (hx.prod hx)
  have hG' := measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  rw [iidCoefficientMeasure_gaussian] at hG'
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := hG'.comp (hg.prod hg)
  let J := fun p => (X p,G p)
  have hJ : Measurable J := hX.measurable.prodMk hG.measurable
  have hQ : CoupledToGaussian ν (μ.map J) := by
    refine ⟨Measure.isProbabilityMeasure_map hJ.aemeasurable,?_,?_⟩
    · rw [Measure.map_map measurable_fst hJ]; exact hX.map_eq
    · rw [Measure.map_map measurable_snd hJ]; exact hG.map_eq
  refine ⟨μ.map J,hQ,?_⟩
  let U := logHorizon n ^ basePower P
  let E := (logHorizon n ^ P)⁻¹
  let F := controlFailure n U E
  have hm := (controlFailure_meas n U E).nullMeasurableSet (μ := R)
  have h₁ : MeasurePreserving Prod.fst μ R := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ R := measurePreserving_snd
  rw [Measure.real,Measure.map_apply hJ (signedMiss_meas _ _ _),two_mul (pathLoss n)]
  have hs : J ⁻¹' signedMiss n (2*U) (2*E) ⊆ Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' F := by
    intro p hp
    by_contra h
    have hv := not_or.mp h
    exact hp (signed_interleave (show 0 ≤ E by unfold E; have := horizon_pos n; positivity)
      (not_not.mp hv.1) (not_not.mp hv.2))
  exact (measureReal_mono (μ := μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ((h₁.measureReal_preimage hm).trans_le hc)
      ((h₂.measureReal_preimage hm).trans_le hc)))

end KacChapterSeven
