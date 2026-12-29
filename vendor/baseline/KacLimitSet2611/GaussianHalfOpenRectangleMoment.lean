import KacLimitSet2611.GaussianCountMomentBounds
import KacLimitSet2611.GaussianGridRectangleIntegral
import KacLimitSet2611.GaussianIntensityMeasurable
import KacLimitSet2611.LIntegralEventualCover

/-! Count products over disjoint half-open intervals, including adjacent intervals. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι]

theorem measurable_gaussianIntervalZeroCount_ennreal_product (a b : ι → ℝ) :
    Measurable (fun ω => ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞)) :=
  Finset.measurable_prod _ (fun i _ => Measurable.comp (g := fun n : ℕ => (n : ℝ≥0∞))
    Measurable.of_discrete (measurable_gaussianIntervalZeroCount (a i) (b i)))

variable [DecidableEq ι]

theorem gaussian_count_product_lintegral_eq_intensity_rectangle (a b : ι → ℝ) (L : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L)
    (hsep : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    (∫⁻ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞) ∂gaussianCoefficientMeasure) =
      ∫⁻ x in halfOpenRectangle a b, ENNReal.ofReal (gaussianSignChangeIntensity x) := by
  have hK : IsCompact (univ.pi (fun i => Icc (a i) (b i))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hB : IntegrableOn gaussianSignChangeIntensity (halfOpenRectangle a b) volume :=
    ((continuousOn_gaussianSignChangeIntensity_of_disjoint_Icc a b hsep).integrableOn_compact hK).mono_set
      (fun x hx => mem_univ_pi.mpr (fun i => Ico_subset_Icc_self ((mem_univ_pi.mp hx) i)))
  have hprod := ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianIntervalZeroCount_product a b L ha hb)
    (Eventually.of_forall (fun _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
  have hInt := gaussian_count_product_eq_intensity_rectangle a b L ha hab hb hsep
  rw [hInt, ofReal_integral_eq_lintegral_ofReal hB
    (Eventually.of_forall gaussianSignChangeIntensity_nonneg)] at hprod
  simpa only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using hprod.symm

theorem gaussianIntervalZeroCount_eventually_eq_of_tendsto_right {a b : ℝ} {ω : ℕ → ℝ}
    (hb : gaussianRegularProcess b ω ≠ 0) {c : ℕ → ℝ}
    (hc : ∀ m, c m < b) (hlim : Tendsto c atTop (𝓝 b)) :
    ∀ᶠ m in atTop, gaussianIntervalZeroCount a (c m) ω = gaussianIntervalZeroCount a b ω := by
  classical
  let S := {x | x ∈ Ico a b ∧ gaussianRegularProcess x ω = 0}
  letI : Fintype S := (gaussianHalfOpenZeroSet_finite a b ω).fintype
  have he : ∀ᶠ m in atTop, ∀ x ∈ (Finset.univ : Finset S), (x : ℝ) < c m :=
    (Finset.eventually_all _).mpr (fun x _ => (tendsto_order.mp hlim).1 _ x.property.1.2)
  filter_upwards [he] with m hm
  rw [gaussianIntervalZeroCount_eq_halfOpen_of_ne_zero hb]
  apply congrArg Set.ncard
  ext x
  constructor
  · exact fun hx => ⟨⟨hx.1.1, hx.1.2.trans_lt (hc m)⟩, hx.2⟩
  · intro hx
    let hx' : S := ⟨x, hx⟩
    exact ⟨⟨hx.1.1, (hm hx' (Finset.mem_univ hx')).le⟩, hx.2⟩

theorem gaussian_count_product_lintegral_eq_intensity_halfOpen (a b : ι → ℝ) (L : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L)
    (hsep : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))) :
    (∫⁻ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞) ∂gaussianCoefficientMeasure) =
      ∫⁻ x in halfOpenRectangle a b, ENNReal.ofReal (gaussianSignChangeIntensity x) := by
  let c (m : ℕ) (i : ι) := b i - gaussianGridStep 0 (b i - a i) (m+1)
  have hlt (m : ℕ) (i : ι) : c m i < b i := by
    apply sub_lt_self
    exact div_pos (by simpa using sub_pos.mpr (hab i)) (by positivity)
  have hgt (m : ℕ) (i : ι) : a i < c m i := by
    have hp : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
    have hd : (1 : ℝ) < ((m+1 : ℕ) : ℝ) + 1 := by linarith
    have hh := (div_lt_iff₀ (lt_trans zero_lt_one hd)).mpr
      (lt_mul_of_one_lt_right (sub_pos.mpr (hab i)) hd)
    have hstep : gaussianGridStep 0 (b i - a i) (m+1) < b i - a i := by
      simpa only [gaussianGridStep, sub_zero] using hh
    exact lt_sub_iff_add_lt.mpr (by linarith)
  have hlim (i : ι) : Tendsto (fun m => c m i) atTop (𝓝 (b i)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      ((tendsto_gaussianGridStep 0 (b i - a i)).comp (tendsto_add_atTop_nat 1))
  have hsub (m : ℕ) (i : ι) : Icc (a i) (c m i) ⊆ Ico (a i) (b i) :=
    fun _ hx => ⟨hx.1, hx.2.trans_lt (hlt m i)⟩
  have he (m : ℕ) :
      (∫⁻ ω, ∏ i, (gaussianIntervalZeroCount (a i) (c m i) ω : ℝ≥0∞) ∂gaussianCoefficientMeasure) =
        ∫⁻ x in halfOpenRectangle a (c m), ENNReal.ofReal (gaussianSignChangeIntensity x) :=
    gaussian_count_product_lintegral_eq_intensity_rectangle a (c m) L ha (hgt m)
      (fun i => (hlt m i).le.trans (hb i))
      (fun i j hn => (hsep hn).mono (hsub m i) (hsub m j))
  have hlimit : ∀ᵐ ω ∂gaussianCoefficientMeasure,
      Tendsto (fun m => ∏ i, (gaussianIntervalZeroCount (a i) (c m i) ω : ℝ≥0∞)) atTop
        (𝓝 (∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞))) := by
    have hnonzero : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ i, gaussianRegularProcess (b i) ω ≠ 0 :=
      ae_all_iff.mpr (fun i => gaussianRegularProcess_ne_zero_ae (b i))
    filter_upwards [hnonzero] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [(Finset.eventually_all (Finset.univ : Finset ι)).mpr (fun i _ =>
      gaussianIntervalZeroCount_eventually_eq_of_tendsto_right (hω i) (fun m => hlt m i) (hlim i))]
      with m hm
    exact Finset.prod_congr rfl (fun i hi => by rw [hm i hi])
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := gaussianCoefficientMeasure)
    (F := fun m ω => ∏ i, (gaussianIntervalZeroCount (a i) (c m i) ω : ℝ≥0∞))
    (f := fun ω => ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ≥0∞))
    (fun ω => (gaussianIntervalZeroCount 0 L ω : ℝ≥0∞)^(Fintype.card ι))
    (fun m => measurable_gaussianIntervalZeroCount_ennreal_product a (c m))
    (fun m => Eventually.of_forall (fun ω => by
      have h (i : ι) : (gaussianIntervalZeroCount (a i) (c m i) ω : ℝ≥0∞) ≤
          (gaussianIntervalZeroCount 0 L ω : ℝ≥0∞) := by
        exact_mod_cast gaussianIntervalZeroCount_mono (ha i) ((hlt m i).le.trans (hb i)) ω
      simpa only [Finset.prod_const, Finset.card_univ] using
        Finset.prod_le_prod' (s := (Finset.univ : Finset ι)) (fun i _ => h i)))
    (lintegral_gaussianNatCount_pow_lt_top L _).ne hlimit
  simp_rw [he] at hconv
  apply Eq.symm
  refine setLIntegral_eq_of_eventual_cover measurable_gaussianSignChangeIntensity.ennreal_ofReal
    (fun m => measurableSet_halfOpenRectangle a (c m)) (measurableSet_halfOpenRectangle a b)
    (fun m x hx => mem_univ_pi.mpr (fun i =>
      ⟨(mem_univ_pi.mp hx i).1, (mem_univ_pi.mp hx i).2.trans (hlt m i)⟩)) ?_ hconv
  intro x hx
  have hcoord := mem_univ_pi.mp hx
  have hevent : ∀ᶠ m in atTop, ∀ i ∈ (Finset.univ : Finset ι), x i < c m i :=
    (Finset.eventually_all _).mpr (fun i _ => (tendsto_order.mp (hlim i)).1 _ (hcoord i).2)
  exact hevent.mono (fun m hm => mem_univ_pi.mpr (fun i =>
    ⟨(hcoord i).1, hm i (Finset.mem_univ i)⟩))

end KacLimitSet2611
