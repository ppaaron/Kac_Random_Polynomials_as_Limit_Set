import KacLimitSet2611.GaussianDegreeProcess
import KacLimitSet2611.GaussianProductCoordinates
import KacLimitSet2611.ReciprocalCoreRootCounts

/-! Forward coefficient restriction, reflection of the variable, and
transfer of almost sure statements back to one-sided Gaussian samples. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace KacLimitSet2611

def gaussianForwardCoefficients (ω : ℤ → ℝ) (j : ℕ) : ℝ := ω (j:ℤ)

theorem gaussianForwardCoefficients_preserving :
    MeasurePreserving gaussianForwardCoefficients gaussianBilateralMeasure gaussianCoefficientMeasure :=
  ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
    (fun _ _ h => Int.ofNat_inj.mp h)⟩

def alternatingKacCoefficients (ξ : ℕ → ℝ) (j : ℕ) : ℝ := (-1:ℝ)^j*ξ j

theorem kacEval_alternating (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    kacEval (alternatingKacCoefficients ξ) n x=kacEval ξ n (-x) := by
  unfold kacEval
  apply Finset.sum_congr rfl
  intro j _
  rw [show -x=(-1:ℝ)*x by ring,mul_pow]
  unfold alternatingKacCoefficients
  ring

theorem alternatingKacCoefficients_preserving :
    MeasurePreserving alternatingKacCoefficients gaussianCoefficientMeasure gaussianCoefficientMeasure := by
  let X (j : ℕ) := fun ξ : ℕ → ℝ => (-1:ℝ)^j*gaussianCoefficient j ξ
  have hm (j : ℕ) : Measurable (X j) := (measurable_gaussianCoefficient j).const_mul _
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  have hi : iIndepFun X gaussianCoefficientMeasure :=
    gaussianCoefficient_independent.comp _ (fun _ => measurable_const.mul measurable_id)
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi
  have hd (j : ℕ) : gaussianCoefficientMeasure.map (X j) = gaussianReal 0 1 := by
    change gaussianCoefficientMeasure.map ((fun x : ℝ => (-1:ℝ)^j*x) ∘ gaussianCoefficient j) = _
    have hf : Measurable (fun x : ℝ => (-1:ℝ)^j*x) := by fun_prop
    rw [←Measure.map_map hf (measurable_gaussianCoefficient j),
      (gaussianCoefficient_hasLaw j).map_eq,gaussianReal_map_const_mul]
    have hs : ((-1:ℝ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    have hs' : (⟨((-1:ℝ)^j)^2,sq_nonneg _⟩ : ℝ≥0)=1 := NNReal.eq hs
    simpa only [mul_zero,mul_one] using congrArg (gaussianReal 0) hs'
  change gaussianCoefficientMeasure.map alternatingKacCoefficients=
    Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  simpa only [hd] using h

private def gaussianBilateralSplit :
    (ℤ → ℝ) ≃ᵐ (ℕ → ℝ) × (ℕ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℝ) Equiv.intEquivNatSumNat.symm).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ℕ ⊕ ℕ => ℝ))

private theorem gaussianBilateralSplit_map :
    gaussianBilateralMeasure.map gaussianBilateralSplit =
      gaussianCoefficientMeasure.prod gaussianCoefficientMeasure := by
  let f : ℕ → ℤ := fun j => j
  let g : ℕ → ℤ := Int.negSucc
  have hd : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    have hp : (0:ℤ)≤f i := Int.natCast_nonneg i
    have hn : g j < 0 := Int.negSucc_lt_zero j
    exact (not_lt_of_ge hp) (hj ▸ hn)
  have hi := indepFun_gaussianProduct_reindex_of_disjoint f g hd
  have h := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_reindexCoefficients f).aemeasurable (measurable_reindexCoefficients g).aemeasurable).mp hi
  change gaussianBilateralMeasure.map gaussianBilateralSplit =
    (gaussianBilateralMeasure.map (reindexCoefficients f)).prod
      (gaussianBilateralMeasure.map (reindexCoefficients g)) at h
  rw [show gaussianBilateralMeasure.map (reindexCoefficients f)=gaussianCoefficientMeasure from
    gaussianForwardCoefficients_preserving.map_eq,
    show gaussianBilateralMeasure.map (reindexCoefficients g)=gaussianCoefficientMeasure from
      gaussianProductMeasure_map_reindex _ (fun _ _ he => Int.negSucc.inj he)] at h
  exact h

theorem ae_gaussianCoefficient_of_ae_gaussianForward {p : (ℕ → ℝ) → Prop}
    (h : ∀ᵐ ω ∂gaussianBilateralMeasure, p (gaussianForwardCoefficients ω)) :
    ∀ᵐ ξ ∂gaussianCoefficientMeasure, p ξ := by
  let S := {ξ | ¬p ξ}
  rw [ae_iff] at h ⊢
  change gaussianCoefficientMeasure S=0
  have he : gaussianBilateralSplit ⁻¹' (S ×ˢ (univ : Set (ℕ → ℝ))) =
      {ω | ¬p (gaussianForwardCoefficients ω)} := by
    ext ω
    change (¬p (gaussianForwardCoefficients ω) ∧ (gaussianBilateralSplit ω).2 ∈ univ) ↔ _
    exact ⟨And.left,fun h' => ⟨h',mem_univ _⟩⟩
  calc
    _ = (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) (S ×ˢ univ) := by
      rw [Measure.prod_prod,measure_univ,mul_one]
    _ = (gaussianBilateralMeasure.map gaussianBilateralSplit) (S ×ˢ univ) := by rw [gaussianBilateralSplit_map]
    _ = _ := by rw [gaussianBilateralSplit.map_apply,he,h]

end KacLimitSet2611
