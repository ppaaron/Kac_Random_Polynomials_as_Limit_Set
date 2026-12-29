import KacChapterSeven.RemovalMask

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem earlyPairs_total {m : Path} {M N n : ℕ} {G : Finset ℕ} (hm : 10^16 ≤ M)
    (hl : 2000 ≤ Real.log M) (hs : SeparatedIndices G id M) {w : MarkTable}
    (hw : validMarks (byLayer w)) :
    (∑ i ∈ G, ((earlyPairs m M N n i w).card:ℝ)) ≤ removalCost m M N n w := by
  classical
  let f (i : ℕ) (p : MarkIndex) : ℝ := if earlyMask m M i p ∧ flagAt p w = 1 then 1 else 0
  have he (i : ℕ) : ((earlyPairs m M N n i w).card:ℝ) =
      ∑ p ∈ markRectangle N n, f i p := by
    simp only [earlyPairs,f,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans ?_ (le_max_left _ _)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 768),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rcases (hw p.1 p.2).1 with h|h
  · change flagAt p w = 0 at h
    simp [f,h]
  change flagAt p w = 1 at h
  simp only [f,h,and_true,mul_one,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact earlyMask_count hm hs hl (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2)

theorem earlyPairs_mem {m : Path} {M N n i : ℕ} {w : MarkTable}
    {p : MarkIndex} :
    p ∈ earlyPairs m M N n i w ↔ p.1 < N ∧ p.2 ≤ n ∧ earlyMask m M i p ∧ flagAt p w = 1 := by
  simp only [earlyPairs,Finset.mem_filter,markRectangle,Finset.mem_product,
    Finset.mem_range,Nat.lt_succ_iff,and_assoc]

def groupCutoff (L : ℝ) (n : ℕ) := firstLayer (10*gapHorizon L n)

theorem groupCutoff_upper {L : ℝ} (hL : 30 ≤ L) :
    ∀ᶠ n : ℕ in atTop, (groupCutoff L n:ℝ) ≤ 1000 * rho L * Real.log n := by
  have hh := (gapHorizon_limit hL).eventually (ge_mem_nhds
    (show 2*rho L < 3*rho L by linarith [(rho_bounds hL).1]))
  filter_upwards [hh,eventually_gt_atTop 1] with n hn ht
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast ht : (1:ℝ) < n))] at hn
  have hp := gapHorizon_positive L n
  obtain ⟨j,hj⟩ : ∃ j, 10*gapHorizon L n = j+1 := ⟨10*gapHorizon L n-1,by omega⟩
  have ha := firstLayer_size j
  have he : width j = (10:ℝ)*gapHorizon L n := by
    unfold width; exact_mod_cast hj.symm
  rw [he] at ha
  rw [groupCutoff,hj]
  linarith only [ha,hn,sq_nonneg (gapHorizon L n:ℝ)]

end KacChapterSeven
