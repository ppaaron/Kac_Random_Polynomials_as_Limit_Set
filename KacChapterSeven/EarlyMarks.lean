import KacChapterSeven.EarlyDistance
import KacChapterSeven.ColumnSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def markRectangle (N n : ℕ) := Finset.range N ×ˢ Finset.range (n+1)

def leadSum (m : Path) (D : ℝ) (N n : ℕ) (w : MarkTable) :=
  ∑ i ∈ markRectangle N n, leadWeight m D i * flagAt i w

theorem harmonic_bound (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), 1/((i:ℝ)+1) ≤ 1+Real.log ((n:ℝ)+1) := by
  have h := harmonic_le_one_add_log (n+1)
  unfold harmonic at h
  push_cast at h
  simpa only [one_div] using h

theorem leadPrice_total {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (D : ℝ) (n N : ℕ) :
    ∑ i ∈ markRectangle N n, leadPrice m D i ≤ 6*Real.exp (-D/2)*(1+Real.log ((n:ℝ)+1)) := by
  rw [markRectangle,Finset.sum_product,Finset.sum_comm]
  apply (Finset.sum_le_sum (fun j _ => leadPrice_sum hp hL D j N)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_bound n) (by positivity)

theorem leadSum_mono {m : Path} {D : ℝ} (hd : 0 ≤ D) {w : MarkTable}
    (hw : validMarks (byLayer w)) (n : ℕ) : Monotone (fun N => leadSum m D N n w) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product
    (Finset.range_mono hab) (Finset.Subset.refl _))
  intro i _ _
  have h : flagAt i w = 0 ∨ flagAt i w = 1 := (hw i.1 i.2).1
  apply mul_nonneg _ (h.elim (fun h => h.ge) (fun h => zero_le_one.trans h.ge))
  unfold leadWeight
  split_ifs with h
  · exact add_nonneg zero_le_one (hd.trans h)
  · exact le_rfl

theorem leadSum_bound {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {D : ℝ} (hd : 0 ≤ D) (n : ℕ) (u : ℝ) :
    (tableLaw m).real {w | ∃ N : ℕ, u ≤ leadSum m D N n w} ≤
      Real.exp (-(1/2)*u+6*Real.exp (-D/2)*(1+Real.log ((n:ℝ)+1))) := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  let F (N : ℕ) := {w | u ≤ leadSum m D N n w}
  have hh : {w | ∃ N : ℕ, u ≤ leadSum m D N n w} = ⋃ N, F N := by
    ext w
    simp [F]
  rw [hh,measureReal_def,←ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le,
    measure_iUnion_eq_iSup_accumulate]
  apply iSup_le
  intro N
  have h : tableLaw m (accumulate F N) ≤ tableLaw m (F N) := by
    apply measure_mono_ae
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)]
      with w hw h
    obtain ⟨k,hk,hu⟩ := mem_accumulate.mp h
    exact le_trans hu (leadSum_mono hd hw n hk)
  apply h.trans
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
  apply (weighted_marks hm (markRectangle N n) (leadWeight m D) (by norm_num : (0:ℝ)≤1/2) u).trans
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (leadPrice_total hp hL D n N))

end KacChapterSeven
