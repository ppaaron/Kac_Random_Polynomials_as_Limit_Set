import KacChapterSeven.GapBarrier

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def bandFailure (m b : Path) (L γ : ℝ) (k : ℕ) :=
  let H := barrier L γ m b k
  laterMark k (bandRight L γ k) ∪
    (earlyCross b (k+1) (bandLeft L k) H 1 ∪ earlyCross b (k+1) (bandLeft L k) H (-1))

theorem band_success {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, w ∉ bandFailure m b L γ k := by
  letI := table_probability (all_scales hp (by linarith))
  apply ae_eventually_notMem_of_summable_measureReal
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _
    ((Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hγ) (f := width)
      (fun k => by simp [width])).mul_left 8)
  intro k
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (late_barrier hp hL hg k)
    ((measureReal_union_le _ _).trans (add_le_add (early_barrier hp hL γ k (by norm_num : |(1:ℝ)|=1))
      (early_barrier hp hL γ k (by norm_num : |(-1:ℝ)|=1))))).trans
  rw [neg_mul]
  exact le_of_eq (by ring)

def bandValue (b : Path) (L γ : ℝ) (k : ℕ) (w : MarkTable) (x : ℝ) :=
  ∑ j ∈ band L γ k, clusterPrefix b (k+1) (w j) * x ^ j

theorem band_cut {m b : Path} {L γ : ℝ} (hL : 30 ≤ L) (hg : γ < L)
    {k : ℕ} {w : MarkTable} (hw : w ∉ bandFailure m b L γ k) {x : ℝ} (hx : |x| ≤ 1) :
    |(∑ j ∈ Finset.range (bandRight L γ k), byDegree b w j * x^j) -
      bandValue b L γ k w x| ≤ barrier L γ m b k := by
  have he : (∑ j ∈ Finset.range (bandRight L γ k), byDegree b w j * x^j) =
      ∑ j ∈ Finset.range (bandRight L γ k), clusterPrefix b (k+1) (w j) * x^j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hu : ∀ i ≥ firstLayer (k+1), ((w j).2 i).1 = 0 :=
      fun i hi => by_contra fun h => hw (Or.inl ⟨j,Finset.mem_range.mp hj,i,hi,h⟩)
    rw [byDegree,completeMarks_agree b (k+1) hu]
  rw [he,bandValue,band,Finset.sum_Ico_eq_sub _ (band_order hL hg k),sub_sub_cancel]
  exact abel_before_cut (fun h => hw (Or.inr h)) hx

theorem sampled_eq_bandValue (m b : Path) (L γ : ℝ) (k : ℕ) (w : MarkTable) (u : ℝ) :
    sampled (band L γ k) (gapPath m b k w) u =
      (Real.cosh u)⁻¹ * (bandValue b L γ k w (Real.tanh u) / sd m b (k+1)) := by
  rw [sampled,bandValue,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sechFeature,gapPath,gapVar]
  ring

end KacChapterSeven
