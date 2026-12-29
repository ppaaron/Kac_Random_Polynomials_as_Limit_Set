import KacChapterSeven.EndpointFilter

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

structure EndpointParameters (L A B t : ℝ) (n h : ℕ) : Prop where
  degree : 3 ≤ n
  pos : 0 < t
  small : t ≤ 1/8
  edge : t*n = h/4
  floor : (10:ℝ)^9 ≤ h
  slow : 2048*(L+1)^2 ≤ h
  early : 64*Real.log (256*B) ≤ h
  depth : 32*Real.log (Real.log n) ≤ h
  price : 8*Real.log (8*rowConstant L A) ≤ h
  loss : 8*(B*Real.log n)*Real.log (Real.exp 1+h) ≤ removalFraction*h*h

variable {m b a c : Path} {L A B σ : ℝ} {w : MarkTable} {n h q : ℕ}
  {t : ℝ} {F : Finset ℕ}

theorem EndpointParameters.afford (he : EndpointParameters L A B t n h)
    (ho : RowOffsets m b a c B n) : filterAffordable (endpointFilter n c h) h := by
  have hh : 0 < (h:ℝ) := by linarith [he.floor]
  have hl : 0 ≤ Real.log (Real.exp 1+h) := Real.log_nonneg (by
    linarith only [Nat.cast_nonneg (α:=ℝ) h,Real.add_one_le_exp 1])
  apply le_of_mul_le_mul_right _ hh
  linarith only [he.loss,mul_le_mul_of_nonneg_right (ho.filter_cost h) hl]

theorem LayerRow.translated_rolle (hr : LayerRow m b L A σ w n h)
    (he : EndpointParameters L A B t n h) (ho : RowOffsets m b a c B n)
    (hk : LayerKernel (endpointFilter n c h) F t h q)
    (hz : rowRoots (translateRow t (restoredRow m b σ w a)) n h t) :
    |∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight (endpointFilter n c h) F t q i *
      translateRow t (restoredRow m b σ w a) i| ≤
      Real.exp (-(h:ℝ)/256)*scaleSD m b t⁻¹ := by
  have hs := scaleSD_pos (all_scales hr.params (by linarith [hr.large])) b t⁻¹
  obtain ⟨z,hz,hi,hzero⟩ := hz
  obtain ⟨u,hu,hui,huz⟩ := exists_finite_filtered_log_root_witness_of_capacity
    (q:=h) (endpointFilter n c h) _ n hz hi hzero (by have := hk.card; omega)
  apply filtered_log_jet_le_high_kernel_of_ordered_roots _ _ F _ h _ hk.pos
    (by have := hk.room; omega) hk.scale hu hui huz (by positivity)
  intro x hx
  have ha := ho.translated_remainder hr.params hr.large hr.sign hr.degree he.slow
    he.early he.depth he.edge.le hk x hx
  have hb := hr.translated_high hk hx.1 he.edge.le
  simp only [translateRow] at ha hb
  simp only [translateRow,restoredRow,mul_add,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  apply ((norm_add_le _ _).trans (add_le_add hb ha)).trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hs.le
  linarith only [high_jet_remainder_tolerance (show 512 ≤ (h:ℝ) by linarith [he.floor]),
    Real.exp_le_exp.mpr (show -(h:ℝ)/8 ≤ -(h:ℝ)/128 by linarith [hr.size]),
    Real.exp_pos (-(h:ℝ)/32)]

end KacChapterSeven
