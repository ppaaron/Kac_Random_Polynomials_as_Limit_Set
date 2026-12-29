import KacChapterSeven.SparseMoments
import KacChapterSeven.SeriesProjection
import KacChapterSeven.Symmetrization

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- A convenient product formula that also handles an a.e. measurable series. -/
theorem law_gaussian_plus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hs : AEMeasurable S P) :
    ((gaussianReal 0 1).prod P).map (fun w => w.1 + S w.2) =
      Measure.conv (gaussianReal 0 1) (P.map S) := by
  let G := gaussianReal 0 1
  have h := (measurePreserving_snd (μ := G)).quasiMeasurePreserving.ae_eq hs.ae_eq_mk
  have h' : (fun w : ℝ × Ω => w.1 + S w.2) =ᶠ[ae (G.prod P)]
      (fun w => w.1 + hs.mk S w.2) :=
    (EventuallyEq.refl _ _).add h
  rw [Measure.map_congr h', Measure.map_congr hs.ae_eq_mk, Measure.conv]
  have hp := Measure.map_prod_map G P (measurable_id (α := ℝ)) hs.measurable_mk
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) (measurable_id.prodMap hs.measurable_mk)]
  rfl

theorem neg_symmetric_convolution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.map (fun x => -x) = μ) (hν : ν.map (fun x => -x) = ν) :
    (Measure.conv μ ν).map (fun x => -x) = Measure.conv μ ν := by
  have he := Measure.map_prod_map μ ν measurable_neg measurable_neg
  rw [hμ, hν] at he
  rw [Measure.conv, Measure.map_map measurable_neg (by fun_prop)]
  conv_rhs => rw [he, Measure.map_map (by fun_prop) (measurable_neg.prodMap measurable_neg)]
  congr 1
  funext x
  simp [neg_add_rev, add_comm]

variable {h L : ℕ → ℝ} (hp : SparseParameters h L)
include hp

theorem sparse_sum_infinite :
    ¬ Integrable (fun x => sparseSum x ^ 2) (sparseProduct h L) := by
  intro hi
  letI := step_probability hp
  have hi' := iIndepFun_infinitePi (P := fun i => layerLaw (h i) (L i))
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hm := (memLp_two_iff_integrable_sq (sparse_sum_meas hp).aestronglyMeasurable).mpr hi
  obtain ⟨n, hn⟩ := (hp.2.eventually
    (eventually_gt_atTop (∫ x, sparseSum x ^ 2 ∂sparseProduct h L))).exists
  have hb := series_square_lower (X := fun i (x : ℕ → ℝ) => x i) (P := sparseProduct h L)
    hi' (fun i => sparse_coord_memLp hp i (by norm_num) (by norm_num))
    (sparse_coord_norm_summable hp) hm (Finset.range n) (fun i _ => sparse_mean_coord hp i)
  simp_rw [sparse_second_coord hp] at hb
  exact hn.not_ge hb

theorem sparse_sum_symm :
    ((sparseProduct h L).map sparseSum).map (fun x => -x) = (sparseProduct h L).map sparseSum := by
  letI := step_probability hp
  let negAll := fun x : ℕ → ℝ => fun i => -x i
  have hm : Measurable negAll := measurable_pi_lambda _ fun i => (measurable_pi_apply i).neg
  have he : (sparseProduct h L).map negAll = sparseProduct h L := by
    unfold sparseProduct negAll
    rw [Measure.infinitePi_map_pi _ (f := fun _ x => -x) (fun _ => measurable_neg)]
    simp_rw [layer_symm]
  have h' : AEMeasurable sparseSum ((sparseProduct h L).map negAll) := he.symm ▸ sparse_sum_meas hp
  rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (sparse_sum_meas hp)]
  conv_rhs => rw [← he, AEMeasurable.map_map_of_aemeasurable h' hm.aemeasurable]
  congr 1
  funext x
  exact (tsum_neg (f := x)).symm

theorem sparse_as_convolution :
    sparseLaw h L = Measure.conv (gaussianReal 0 1) ((sparseProduct h L).map sparseSum) := by
  letI := product_probability hp
  exact law_gaussian_plus (sparse_sum_meas hp)

theorem sparse_probability : IsProbabilityMeasure (sparseLaw h L) := by
  letI := product_probability hp
  letI := Measure.isProbabilityMeasure_map (sparse_sum_meas hp)
  rw [sparse_as_convolution hp]
  infer_instance

theorem sparse_symm : (sparseLaw h L).map (fun x => -x) = sparseLaw h L := by
  letI := product_probability hp
  letI := Measure.isProbabilityMeasure_map (sparse_sum_meas hp)
  rw [sparse_as_convolution hp]
  exact neg_symmetric_convolution _ _ (by rw [gaussianReal_map_neg, neg_zero]) (sparse_sum_symm hp)

theorem sparse_absolute_moments {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    Integrable (fun x : ℝ => |x|^p) (sparseLaw h L) := by
  letI := product_probability hp
  let P := (gaussianReal 0 1).prod (sparseProduct h L)
  have hg : MemLp (fun w : LayerSpace => w.1) (ENNReal.ofReal p) P :=
    (IsGaussian.memLp_id (gaussianReal 0 1) _ ENNReal.ofReal_ne_top).comp_measurePreserving
      measurePreserving_fst
  have ht : MemLp (fun w : LayerSpace => sparseSum w.2) (ENNReal.ofReal p) P :=
    ((sparse_sum_memLp hp (le_max_left 1 p) (max_lt (by norm_num) hp2)).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))).comp_measurePreserving measurePreserving_snd
  have ha := hg.add ht
  apply (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) ha.1.aemeasurable).mpr
  simpa only [Function.comp_def, Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    ha.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top

theorem sparse_heavy : HeavyLaw (sparseLaw h L) := by
  letI := product_probability hp
  letI := Measure.isProbabilityMeasure_map (sparse_sum_meas hp)
  refine ⟨sparse_probability hp, ?_, ?_, ?_, ?_⟩
  · rw [sparse_as_convolution hp, Measure.conv_comm]
    exact Measure.conv_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  · apply (integrable_norm_iff (by fun_prop)).mp
    simpa using sparse_absolute_moments hp zero_lt_one (by norm_num)
  · have he := integral_map (φ := fun x : ℝ => -x) (μ := sparseLaw h L)
      (f := fun x : ℝ => x) measurable_neg.aemeasurable (by fun_prop)
    rw [sparse_symm hp, integral_neg] at he
    linarith
  · rw [sparse_as_convolution hp, Measure.conv_comm]
    apply infinite_square_convolution
    rw [integrable_map_measure (by fun_prop) (sparse_sum_meas hp)]
    exact sparse_sum_infinite hp

end KacChapterSeven
