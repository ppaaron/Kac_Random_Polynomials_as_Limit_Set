import KacChapterSeven.ArrayFlip
import KacChapterSeven.GapReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapStart (L : ℝ) (k : ℕ) := clusterTime L k + 4.1 * width k

theorem gap_length (L : ℝ) (k : ℕ) :
    clusterTime L (k+1) = gapStart L k + 4*L*width k := by
  rw [cluster_time_next,gapStart]
  ring

theorem gap_scale {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (k : ℕ) :
    m (firstLayer k + (k+1)) = Real.exp (gapStart L k) := by
  rw [(hp.2 k).1 _ le_rfl,cluster_time_eq hp,← Real.exp_add]
  simp [gapStart,width]

def gapVar (m b : Path) (k : ℕ) (w : MarkSpace) :=
  clusterPrefix b (k+1) w / sd m b (k+1)

def gapLaw (m b : Path) (k : ℕ) := (markSpaceLaw m).map (gapVar m b k)

theorem gapVar_meas (m b : Path) (k : ℕ) : Measurable (gapVar m b k) :=
  (measurable_clusterPrefix b _).div_const _

theorem gapLaw_prob {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (k : ℕ) :
    IsProbabilityMeasure (gapLaw m b k) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact Measure.isProbabilityMeasure_map (gapVar_meas _ _ _).aemeasurable

theorem mark_support {m : Path} (hm : ∀ i, 2 ≤ m i) :
    ∀ᵐ z ∂marks m, ∀ i, ((z i).1 = 0 ∨ (z i).1 = 1) ∧ (z i).2 ∈ Icc (1:ℝ) 2 := by
  apply ae_all_iff.mpr
  intro i
  apply (marks_eval hm i).quasiMeasurePreserving.ae
    (p := fun z => (z.1 = 0 ∨ z.1 = 1) ∧ z.2 ∈ Icc (1:ℝ) 2)
  letI := mark_prob (hm i)
  letI := uniform_prob
  letI := activation_prob (hm i)
  have h : activation (m i) ({0,1} : Set ℝ) = 1 := by
    have hu := measure_univ (μ := activation (m i))
    simpa [activation] using hu
  have hu : intervalUniform (Icc 1 2) = 1 := by norm_num [intervalUniform,Real.volume_Icc]
  let S := ({0,1} : Set ℝ) ×ˢ Icc (1:ℝ) 2
  have hs : MeasurableSet S := (Set.toFinite _).measurableSet.prod measurableSet_Icc
  have he : markLaw (m i) S = 1 := by
    change (activation (m i) |>.prod intervalUniform) (_ ×ˢ _) = _
    rw [Measure.prod_prod,h,hu,one_mul]
  have hh : ∀ᵐ z ∂markLaw (m i), z ∈ S := by
    rw [ae_iff]
    change markLaw (m i) Sᶜ = 0
    rw [prob_compl_eq_one_sub hs,he,tsub_self]
  exact hh

theorem prefix_size {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k : ℕ) {i : ℕ} (hi : i < firstLayer (k+1)) :
    |b i| ≤ sd m b (k+1) * Real.exp (gapStart L k / 2) := by
  have hm := all_scales hp (by linarith)
  have hm' : 0 < m i := by linarith [hm i]
  have hv := prefix_variance hm b (firstLayer (k+1))
  change sd m b (k+1) ^ 2 = _ at hv
  have hu : b i ^ 2 / m i ≤ sd m b (k+1)^2 := by
    rw [hv]
    exact (V_bounds hm b i).1.trans ((Finset.single_le_sum
      (f := V m b) (fun _ _ => variance_nonneg _ _) (Finset.mem_range.mpr hi)).trans
        (le_add_of_nonneg_left zero_le_one))
  have ht : m i ≤ Real.exp (gapStart L k) := by
    rw [← gap_scale hp]
    apply sixty_mono hp hL
    rw [firstLayer] at hi
    omega
  apply le_of_sq_le_sq _ (mul_nonneg (sd_nn _ _ _) (Real.exp_pos _).le)
  rw [sq_abs,mul_pow,← Real.exp_nat_mul,show ((↑(2:ℕ)):ℝ)*(gapStart L k/2) =
    gapStart L k by push_cast; ring]
  exact ((div_le_iff₀ hm').mp hu).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))

end KacChapterSeven
