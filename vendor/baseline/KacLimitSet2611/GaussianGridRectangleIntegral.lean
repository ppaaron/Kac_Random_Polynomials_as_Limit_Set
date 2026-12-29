import KacLimitSet2611.GaussianHalfOpenGrid
import KacLimitSet2611.GaussianGridIntensity

/-! Uniform-grid Riemann sums are Lebesgue integrals on half-open rectangles. -/

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tendsto_gaussianGrid_riemann_sum_setIntegral {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {g : (ι → ℝ) → ℝ} (hg : ContinuousOn g (univ.pi (fun i => Icc (a i) (b i)))) :
    Tendsto (fun m => ∑ j : ι → Fin (m+1), (∏ i, gaussianGridStep (a i) (b i) m) *
      g (gaussianGridTag a b m j)) atTop (𝓝 (∫ x in halfOpenRectangle a b, g x)) := by
  let B := halfOpenRectangle a b
  let K := univ.pi (fun i => Icc (a i) (b i))
  let μ : Measure (ι → ℝ) := volume.restrict B
  have hab' : a ≤ b := fun i => (hab i).le
  have hKB : B ⊆ K := fun x hx => mem_univ_pi.mpr (fun i => Ico_subset_Icc_self ((mem_univ_pi.mp hx) i))
  have hKm : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨C,hC⟩ := hKm.exists_bound_of_continuousOn hg
  have hB : MeasurableSet B := measurableSet_halfOpenRectangle a b
  haveI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (halfOpenRectangle a b)) univ < ∞
    rw [Measure.restrict_apply_univ, volume_halfOpenRectangle hab']
    exact ENNReal.ofReal_lt_top⟩
  let F (m : ℕ) (x : ι → ℝ) :=
    ∑ j : ι → Fin (m+1), (gaussianGridRectangle a b m j).indicator
      (fun _ => g (gaussianGridTag a b m j)) x
  have hF (m : ℕ) : Measurable (F m) := Finset.measurable_sum _ (fun j _ =>
    measurable_const.indicator (measurableSet_gaussianGridRectangle a b m j))
  have hweight (m : ℕ) : 0 ≤ ∏ i, gaussianGridStep (a i) (b i) m :=
    Finset.prod_nonneg (fun i _ => div_nonneg (sub_nonneg.mpr (hab' i)) (by positivity))
  have hInt (m : ℕ) : (∫ x, F m x ∂μ) =
      ∑ j : ι → Fin (m+1), (∏ i, gaussianGridStep (a i) (b i) m) * g (gaussianGridTag a b m j) := by
    dsimp only [F]
    rw [integral_finset_sum _ (fun j _ => (integrable_const _).indicator
      (measurableSet_gaussianGridRectangle a b m j))]
    apply Finset.sum_congr rfl
    intro j _
    have hJ := measurableSet_gaussianGridRectangle a b m j
    rw [integral_indicator hJ, setIntegral_const, smul_eq_mul, measureReal_def]
    dsimp only [μ]
    rw [Measure.restrict_apply hJ, Set.inter_eq_left.mpr (gaussianGridRectangle_subset hab' m j),
      volume_gaussianGridRectangle hab' m j, ENNReal.toReal_ofReal (hweight m)]
  let J (m : ℕ) (x : B) : ι → Fin (m+1) := fun i =>
    gaussianGridCellIndex m ⟨x.val i, (mem_univ_pi.mp x.property) i⟩
  have hJ (m : ℕ) (x : B) : x.val ∈ gaussianGridRectangle a b m (J m x) :=
    mem_univ_pi.mpr (fun i => mem_gaussianGridCell_index m ⟨x.val i, (mem_univ_pi.mp x.property) i⟩)
  have heval (m : ℕ) (x : B) : F m x.val = g (gaussianGridTag a b m (J m x)) := by
    classical
    dsimp only [F]
    rw [Finset.sum_eq_single (J m x)]
    · exact indicator_of_mem (hJ m x) _
    · intro j _ hne
      exact indicator_of_notMem (fun hx =>
        Set.disjoint_left.mp (pairwise_disjoint_gaussianGridRectangle hab' m hne) hx (hJ m x)) _
    · simp
  have hlim (x : B) : Tendsto (fun m => F m x.val) atTop (𝓝 (g x.val)) := by
    let t m := gaussianGridTag a b m (J m x)
    have ht : Tendsto t atTop (𝓝 x.val) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero (fun _ => abs_nonneg _) (fun m => ?_) (tendsto_gaussianGridStep (a i) (b i))
      have hx := (mem_univ_pi.mp (hJ m x)) i
      have hstep : 0 < gaussianGridStep (a i) (b i) m :=
        div_pos (sub_pos.mpr (hab i)) (by positivity)
      have htag : t m i ∈ gaussianGridCell (a i) (b i) m (J m x i) := by
        refine ⟨le_rfl, sub_pos.mp ?_⟩
        dsimp only [t, gaussianGridTag]
        rwa [gaussianGridPoint_succ_sub]
      exact abs_sub_le_gaussianGridStep_of_mem_cell htag hx
    have ht' : Tendsto t atTop (𝓝[K] x.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall (fun m =>
        gaussianGridTag_mem_closedRectangle hab' m (J m x))⟩
    have ht'' : Tendsto (g ∘ t) atTop (𝓝 (g x.val)) := (hg x.val (hKB x.property)).tendsto.comp ht'
    exact ht''.congr' (Eventually.of_forall (fun m => (heval m x).symm))
  have hAE : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem hB
  have h := tendsto_integral_of_dominated_convergence (fun _ : ι → ℝ => C)
    (fun m => (hF m).aestronglyMeasurable) (integrable_const C)
    (fun m => hAE.mono (fun x hx => by
      rw [heval m ⟨x,hx⟩]
      exact hC _ (gaussianGridTag_mem_closedRectangle hab' m (J m ⟨x,hx⟩))))
    (hAE.mono (fun x hx => hlim ⟨x,hx⟩))
  simpa only [hInt, μ, B] using h

theorem continuousOn_gaussianSignChangeIntensity_of_disjoint_Icc (a b : ι → ℝ)
    (hsep : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    ContinuousOn gaussianSignChangeIntensity (univ.pi (fun i => Icc (a i) (b i))) := by
  intro x hx
  apply (continuousAt_gaussianSignChangeIntensity x ?_).continuousWithinAt
  intro i j he
  by_contra hne
  have hi := mem_univ_pi.mp hx i
  have hj := mem_univ_pi.mp hx j
  exact Set.disjoint_left.mp (hsep hne) hi (he.symm ▸ hj)

theorem gaussian_count_product_eq_intensity_rectangle (a b : ι → ℝ) (L : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L)
    (hsep : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    (∫ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ) ∂gaussianCoefficientMeasure) =
      ∫ x in halfOpenRectangle a b, gaussianSignChangeIntensity x := by
  have hr := tendsto_gaussianGrid_riemann_sum_setIntegral hab
    (continuousOn_gaussianSignChangeIntensity_of_disjoint_Icc a b hsep)
  have hp := tendsto_gaussianGrid_intensity_riemann_sum a b L ha hab hb hsep
  exact tendsto_nhds_unique hp hr

end KacLimitSet2611
