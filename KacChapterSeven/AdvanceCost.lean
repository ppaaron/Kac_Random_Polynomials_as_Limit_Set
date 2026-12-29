import KacChapterSeven.LeadLayer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def removalCost (m : Path) (M N n : ℕ) (w : MarkTable) :=
  max (leadSum m (Real.log M) N n w / 768) 0

theorem removal_cost_bound {m : Path} (hm : ∀ i, 2 ≤ m i) (M N n : ℕ) :
    ExponentialCost (tableLaw m) (removalCost m M N n) 384
      (N*(6*Real.exp (-(Real.log M)/2))) := by
  letI := table_probability hm
  let D := Real.log M
  have hd : 0 ≤ D := Real.log_natCast_nonneg _
  have h := flag_exponential hm (flag_independent hm) (flag_law hm)
    (markRectangle N n) (leadWeight m D) (1/2)
  have he : (fun w => Real.exp (384*removalCost m M N n w)) =ᵐ[tableLaw m]
      (fun w => Real.exp (1/2*leadSum m D N n w)) := by
    filter_upwards [(byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with w hw
    have ht := (leadSum_mono (m:=m) hd hw n) (Nat.zero_le N)
    have h0 : 0 ≤ leadSum m D N n w := by simpa [leadSum,markRectangle] using ht
    change Real.exp (384*max (leadSum m D N n w / 768) 0) = _
    rw [max_eq_left (by positivity : 0 ≤ leadSum m D N n w / 768)]
    congr 1
    ring
  refine ⟨?_,fun _ => le_max_right _ _,(integrable_congr he).mpr h.1,?_⟩
  · exact Measurable.max ((Finset.measurable_fun_sum _ (fun i _ =>
      measurable_const.mul (tableEntry_meas i).fst)).div_const _) measurable_const
  unfold mgf
  rw [integral_congr_ae he]
  refine h.2.trans (Real.exp_le_exp.mpr ?_)
  rw [markRectangle,Finset.sum_product]
  exact (Finset.sum_le_sum (fun i _ => leadPrice_layer hm D i (n+1))).trans_eq (by simp [D])

end KacChapterSeven
