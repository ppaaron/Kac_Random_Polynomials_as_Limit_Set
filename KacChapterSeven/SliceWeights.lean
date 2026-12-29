import KacChapterSeven.PrefixPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem filters_as_poly (w : ℝ) (D : Finset MarkIndex) (p : MarkIndex → ℝ)
    (U : Finset ℝ) (q : ℝ → ℝ) (x : Path) :
    filterPath w U q (filterPath w D p x) =
      polyPath w (filterPoly D p*filterPoly U q) x := by
  ext j
  rw [filterPath,filterPath,polyPath,eval_mul,eval_filterPoly,eval_filterPoly]
  ring

theorem position_eval (w L s : ℝ) (P : ℝ[X]) (b : Path) (σ : ℝ)
    (v : MarkTable) (V : Finset MarkIndex) (x : ℝ) :
    (∑ p ∈ positionGroup w V x, siteEval w L s P b σ v p) =
      (∑ p ∈ positionGroup w V x, signedTerm b σ v p)*kernelVal P L s x := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [siteEval,(Finset.mem_filter.mp hp).2]

theorem grouped_weights {w L s A : ℝ} {b : Path} {i : ℕ} {V : Finset MarkIndex}
    {f : ℝ → MarkIndex} (σ : ℝ) (v : MarkTable)
    (D : Finset MarkIndex) (p : MarkIndex → ℝ) (U : Finset ℝ) (q : ℝ → ℝ)
    (ha : 0 < A) (ht : ∀ x ∈ V.image (sitePosition w),
      |b (f x).1| = A*Real.exp (L*siteLabel i f x)) :
    (∑ x ∈ V.image (sitePosition w), weightedMark D p U q L s
      (siteAmp w V f b σ v) (siteLabel i f) x) =
      (∑ j ∈ V, siteEval w L s (filterPoly D p*filterPoly U q) b σ v j)/A := by
  have hm (j) (hj : j ∈ V) := Finset.mem_image_of_mem (sitePosition w) hj
  rw [←Finset.sum_fiberwise_of_maps_to hm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [←show positionGroup w V x = V.filter (fun j => sitePosition w j = x) from rfl,
    position_eval,weightedMark,markValue,siteAmp,ht x hx,kernelVal,eval_mul,eval_filterPoly,
    eval_filterPoly,mul_sub,Real.exp_sub,Real.exp_neg,←mul_assoc L s x]
  field_simp

end KacChapterSeven
