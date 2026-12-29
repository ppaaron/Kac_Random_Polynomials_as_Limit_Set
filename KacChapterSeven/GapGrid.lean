import KacChapterSeven.GapTests
import KacChapterSeven.RotatedCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapCells (L : ℝ) (k : ℕ) := ⌊2*L*width k⌋₊

def cellStart (L : ℝ) (k j : ℕ) := gapStart L k/2+j

def gapRef (i : GapLabels) (z : GapWorld) := gapReferences z.1 i

def gapFailed (L : ℝ) (m : ℕ) (δ : ℝ) (i : GapLabels) (z : GapWorld) : ℝ :=
  testCount (gapCells L i.1) m (gapStart L i.1/2) δ (gapRef i z)

theorem gapCells_budget {L : ℝ} (hL : 30 ≤ L) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ gapLabels L n, (2*(gapCells L i.1:ℝ)+128)) ≤ 4*Real.log n := by
  have hl : 0 < L := by linarith
  have hr : 8*L*rho L < 4 := by
    rw [rho,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  have hx := ((gapHorizon_sum hL).const_mul (8*L)).add ((gapHorizon_negligible hL).const_mul 256)
  rw [mul_zero,add_zero] at hx
  filter_upwards [hx.eventually (ge_mem_nhds hr),eventually_gt_atTop 1] with n hn hp
  simp only [←mul_div_assoc,←add_div] at hn
  have hh := (div_le_iff₀ (Real.log_pos (show (1:ℝ)<n by exact_mod_cast hp))).mp hn
  apply le_trans _ hh
  rw [gapLabels,Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_smul]
  calc
    _ ≤ ∑ k ∈ Finset.range (gapHorizon L n), (8*L*width k+256) := by
      apply Finset.sum_le_sum
      intro k _
      have hw := width_pos k
      have hf : (gapCells L k:ℝ) ≤ 2*L*width k := Nat.floor_le (by positivity)
      linarith
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

variable {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}

theorem GapEnvironment.refLaw (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) (i : GapLabels) :
    MeasurePreserving (gapRef i) (gapExperiment m R) gaussianCoefficientMeasure := by
  letI := h.prob
  letI := table_probability hm
  exact (measurePreserving_eval_infinitePi (fun _ => gaussianCoefficientMeasure) i).comp
    (h.rotated.comp (measurePreserving_fst (ν:=tableLaw m)))

theorem GapEnvironment.refIndep (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) :
    iIndepFun gapRef (gapExperiment m R) := by
  letI := h.prob
  letI := table_probability hm
  letI := h.world hm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X:=gapRef) (fun i => (h.refLaw hm i).measurable)]
  simp_rw [(fun i => (h.refLaw hm i).map_eq)]
  exact (h.rotated.comp (measurePreserving_fst (ν:=tableLaw m))).map_eq

theorem GapEnvironment.gridTail (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i)
    {u : ℕ} {δ t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ) (he : 2 * (4*δ) ≤ Real.exp (-(128*t)))
    (hg : ((u:ℝ)+2)*(8*(2*δ)^2) ≤ Real.exp (-(128*t))) (r : ℝ) :
    (gapExperiment m R).real {z | r ≤ gapTotal L n (gapFailed L u δ) z} ≤
      Real.exp (-t*r + ∑ i ∈ gapLabels L n, (2*(gapCells L i.1:ℝ)+128)) := by
  letI := h.world hm
  let J := fun (i : GapLabels) (x : Path) => (testCount (gapCells L i.1) u (gapStart L i.1/2) δ x:ℝ)
  have hJ (i : GapLabels) : Measurable (J i) := (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (measurable_testCount _ _ _ _)
  have hi : iIndepFun (gapFailed L u δ) (gapExperiment m R) := (h.refIndep hm).comp J hJ
  have hf (i : GapLabels) : Measurable (gapFailed L u δ i) := (hJ i).comp (h.refLaw hm i).measurable
  have hs (i : GapLabels) := testCount_moment (gapCells L i.1) u (gapStart L i.1/2) ht hd he hg
  have hx (i : GapLabels) (_ : i ∈ gapLabels L n) :
      Integrable (fun z => Real.exp (t*gapFailed L u δ i z)) (gapExperiment m R) :=
    (h.refLaw hm i).integrable_comp_of_integrable (hs i).1
  refine (measure_ge_le_exp_cgf r ht (hi.integrable_exp_mul_sum hf hx)).trans ?_
  rw [hi.cgf_sum hf hx, Real.exp_le_exp]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  have hh := (hs i).1.aestronglyMeasurable
  rw [←(h.refLaw hm i).map_eq] at hh
  have heq := integral_map (h.refLaw hm i).measurable.aemeasurable hh
  rw [(h.refLaw hm i).map_eq] at heq
  exact (congrArg Real.log heq.symm).trans_le (hs i).2

end KacChapterSeven
