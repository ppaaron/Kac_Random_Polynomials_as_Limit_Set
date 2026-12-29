import KacLimitSet2611.GaussianDistinctCellCount
import KacLimitSet2611.GaussianHalfOpenRectangleMoment

/-! Exact factorial moments of the stationary Gaussian zero count from all-order
joint sign-change intensities. -/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace KacLimitSet2611

def gaussianOffDiagonalWindow (L : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  halfOpenRectangle (fun _ => 0) (fun _ => L) ∩ {u | Function.Injective u}

noncomputable def gaussianDistinctGridRegion (L : ℝ) (k m : ℕ) : Set (Fin k → ℝ) :=
  ⋃ j : Fin k ↪ Fin (m+1), gaussianGridRectangle (fun _ => 0) (fun _ => L) m j

theorem measurableSet_gaussianOffDiagonalWindow (L : ℝ) (k : ℕ) :
    MeasurableSet (gaussianOffDiagonalWindow L k) :=
  (measurableSet_halfOpenRectangle _ _).inter measurableSet_injective_real_tuple

theorem measurableSet_gaussianDistinctGridRegion (L : ℝ) (k m : ℕ) :
    MeasurableSet (gaussianDistinctGridRegion L k m) :=
  MeasurableSet.iUnion (fun j => measurableSet_gaussianGridRectangle _ _ m j)

theorem gaussianDistinctGridRegion_subset {L : ℝ} (hL : 0 ≤ L) (k m : ℕ) :
    gaussianDistinctGridRegion L k m ⊆ gaussianOffDiagonalWindow L k := by
  intro u hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hu
  refine ⟨gaussianGridRectangle_subset (fun _ => hL) m j hj, ?_⟩
  intro i l he
  by_contra hne
  have hi := mem_univ_pi.mp hj i
  have hl := mem_univ_pi.mp hj l
  exact Set.disjoint_left.mp (pairwise_disjoint_gaussianGridCell hL m (fun h => hne (j.injective h)))
    hi (he.symm ▸ hl)

theorem eventually_mem_gaussianDistinctGridRegion {L : ℝ} {k : ℕ} {u : Fin k → ℝ}
    (hu : u ∈ gaussianOffDiagonalWindow L k) :
    ∀ᶠ m in atTop, u ∈ gaussianDistinctGridRegion L k m := by
  let v (i : Fin k) : Ico (0 : ℝ) L := ⟨u i, mem_univ_pi.mp hu.1 i⟩
  have hv : Function.Injective v := fun _ _ h =>
    hu.2 (congrArg (fun x : Ico (0 : ℝ) L => (x : ℝ)) h)
  filter_upwards [gaussianGridCellIndex_eventually_injective v hv] with m hm
  let j : Fin k ↪ Fin (m+1) := ⟨gaussianGridCellIndex m ∘ v, hm⟩
  exact mem_iUnion.mpr ⟨j, mem_univ_pi.mpr (fun i => mem_gaussianGridCell_index m (v i))⟩

theorem setLIntegral_gaussianDistinctGridRegion_eq_count {L : ℝ} (hL : 0 < L) (k m : ℕ) :
    (∫⁻ u in gaussianDistinctGridRegion L k m, ENNReal.ofReal (gaussianSignChangeIntensity u)) =
      ∫⁻ ω, (gaussianDistinctCellCount L k m ω : ℝ≥0∞) ∂gaussianCoefficientMeasure := by
  have hsep : Pairwise (fun j j' : Fin k ↪ Fin (m+1) =>
      Disjoint (gaussianGridRectangle (fun _ => 0) (fun _ => L) m j)
        (gaussianGridRectangle (fun _ => 0) (fun _ => L) m j')) := by
    intro j j' h
    exact pairwise_disjoint_gaussianGridRectangle (fun _ => hL.le) m
      (fun he : (j : Fin k → Fin (m+1)) = j' => h (DFunLike.coe_injective he))
  rw [gaussianDistinctGridRegion, lintegral_iUnion
    (s := fun j : Fin k ↪ Fin (m+1) => gaussianGridRectangle (fun _ => 0) (fun _ => L) m j)
    (fun j => measurableSet_gaussianGridRectangle (fun _ => 0) (fun _ => L) m j) hsep, tsum_fintype]
  have he (j : Fin k ↪ Fin (m+1)) :
      (∫⁻ u in gaussianGridRectangle (fun _ => 0) (fun _ => L) m j,
          ENNReal.ofReal (gaussianSignChangeIntensity u)) =
        ∫⁻ ω, ∏ i, (gaussianIntervalZeroCount (gaussianGridPoint 0 L m (j i).val)
          (gaussianGridPoint 0 L m ((j i).val+1)) ω : ℝ≥0∞) ∂gaussianCoefficientMeasure := by
    let a (i : Fin k) := gaussianGridPoint 0 L m (j i).val
    let b (i : Fin k) := gaussianGridPoint 0 L m ((j i).val+1)
    have ha (i : Fin k) : 0 ≤ a i := by
      simpa only [a, gaussianGridPoint_zero] using
        gaussianGridPoint_mono hL.le m (Nat.zero_le (j i).val)
    have hb (i : Fin k) : b i ≤ L := by
      simpa only [b, gaussianGridPoint_last] using
        gaussianGridPoint_mono hL.le m (Nat.succ_le_of_lt (j i).isLt)
    have hab (i : Fin k) : a i < b i := by
      apply sub_pos.mp
      dsimp only [a, b]
      rw [gaussianGridPoint_succ_sub]
      exact div_pos (sub_pos.mpr hL) (by positivity)
    have hdisj : Pairwise (fun i l => Disjoint (Ico (a i) (b i)) (Ico (a l) (b l))) :=
      fun _ _ hne => pairwise_disjoint_gaussianGridCell hL.le m (fun hh => hne (j.injective hh))
    exact (gaussian_count_product_lintegral_eq_intensity_halfOpen a b L ha hab hb hdisj).symm
  simp_rw [he]
  rw [← lintegral_finset_sum _ (fun j _ =>
    measurable_gaussianIntervalZeroCount_ennreal_product (fun i => gaussianGridPoint 0 L m (j i).val)
      (fun i => gaussianGridPoint 0 L m ((j i).val+1)))]
  apply lintegral_congr
  intro ω
  simp only [gaussianDistinctCellCount, Nat.cast_sum, Nat.cast_prod]

theorem gaussian_factorialMoment_lintegral_eq_intensity {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫⁻ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ≥0∞) ∂gaussianCoefficientMeasure) =
      ∫⁻ u in gaussianOffDiagonalWindow L k, ENNReal.ofReal (gaussianSignChangeIntensity u) := by
  have h := tendsto_lintegral_gaussianDistinctCellCount hL.le k
  simp_rw [← setLIntegral_gaussianDistinctGridRegion_eq_count hL k] at h
  exact (setLIntegral_eq_of_eventual_cover measurable_gaussianSignChangeIntensity.ennreal_ofReal
    (measurableSet_gaussianDistinctGridRegion L k) (measurableSet_gaussianOffDiagonalWindow L k)
    (gaussianDistinctGridRegion_subset hL.le k) (fun _ hu => eventually_mem_gaussianDistinctGridRegion hu) h).symm

theorem integrableOn_gaussianSignChangeIntensity_offDiagonalWindow {L : ℝ} (hL : 0 < L) (k : ℕ) :
    IntegrableOn gaussianSignChangeIntensity (gaussianOffDiagonalWindow L k) volume := by
  refine ⟨measurable_gaussianSignChangeIntensity.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall gaussianSignChangeIntensity_nonneg)).mpr ?_⟩
  rw [← gaussian_factorialMoment_lintegral_eq_intensity hL]
  exact lintegral_gaussianZeroCount_descFactorial_lt_top L k

theorem gaussian_factorialMoment_eq_intensity {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ ω, ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ) ∂gaussianCoefficientMeasure) =
      ∫ u in gaussianOffDiagonalWindow L k, gaussianSignChangeIntensity u := by
  have hn : 0 ≤ᵐ[gaussianCoefficientMeasure]
      (fun ω => ((gaussianIntervalZeroCount 0 L ω).descFactorial k : ℝ)) :=
    Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  have hN := ofReal_integral_eq_lintegral_ofReal (integrable_gaussianZeroCount_descFactorial L k) hn
  have hI := ofReal_integral_eq_lintegral_ofReal (integrableOn_gaussianSignChangeIntensity_offDiagonalWindow hL k)
    (Eventually.of_forall gaussianSignChangeIntensity_nonneg)
  simp only [ENNReal.ofReal_natCast, gaussian_factorialMoment_lintegral_eq_intensity hL k, ← hI] at hN
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn)
    (integral_nonneg gaussianSignChangeIntensity_nonneg) |>.mp hN

theorem gaussian_binomialMoment_eq_intensity {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (∫ ω, ((gaussianIntervalZeroCount 0 L ω).choose k : ℝ) ∂gaussianCoefficientMeasure) =
      (∫ u in gaussianOffDiagonalWindow L k, gaussianSignChangeIntensity u) / (k.factorial : ℝ) := by
  have h := gaussian_factorialMoment_eq_intensity hL k
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, integral_const_mul] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr ((mul_comm _ _).trans h)

theorem gaussianZeroCount_mgf_hasSum_intensity {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    HasSum (fun k : ℕ => (Real.exp θ-1)^k *
      ((∫ u in gaussianOffDiagonalWindow L k, gaussianSignChangeIntensity u) / (k.factorial : ℝ)))
      (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ) := by
  simpa only [gaussian_binomialMoment_eq_intensity hL] using gaussianZeroCount_mgf_hasSum_binomial L θ

end KacLimitSet2611
