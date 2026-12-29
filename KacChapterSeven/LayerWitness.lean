import KacChapterSeven.JetConstants
import KacFiniteMomentLimitSet.ShallowLogRootCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def offsetJet (m b a : Path) (σ t : ℝ) (n h : ℕ) (E : Finset ℕ) (j : Fin ⌊jetFraction*h⌋₊) :=
  -(∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E (jetSupport t h) t
    (jetOrder h j) i * (σ^i*a i)) / scaleSD m b t⁻¹

theorem row_jet_normalize {m b a : Path} {σ t : ℝ} {w : MarkTable} {n h k : ℕ}
    {E : Finset ℕ} (hm : ∀ i, 2 ≤ m i)
    (hu : ∀ j : Fin ⌊jetFraction*h⌋₊,
      |(∑ i ∈ jetPrefix k h, filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        rowTerm m b σ w i) +
      (∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        (σ^i*a i))| ≤ Real.exp (-(h:ℝ)/256)*scaleSD m b t⁻¹) :
    w ∈ layerJetEvent m b (fun i => σ^i) jetFraction (1/256) t h E
      (jetPrefix k h) (offsetJet m b a σ t n h E) := by
  have hs := scaleSD_pos hm b t⁻¹
  rw [layerJet_linear]
  intro j
  have he : linearCoefficientJet (layerJetWeight m b (fun i => σ^i) jetFraction t h E)
      (jetPrefix k h) (fun i => localVariable m b i w) j =
      (∑ i ∈ jetPrefix k h, filteredNormalizedDerivativeWeight E (jetSupport t h) t (jetOrder h j) i *
        rowTerm m b σ w i)/scaleSD m b t⁻¹ := by
    rw [linearCoefficientJet,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold layerJetWeight filteredNormalizedDerivativeWeight rowTerm jetSupport jetOrder
    ring
  rw [he,offsetJet,neg_div,sub_neg_eq_add,←add_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,
    show -(1/256:ℝ)*h = -(h:ℝ)/256 by ring]
  exact hu j

theorem LayerRow.witness {m b a c : Path} {σ t A L B : ℝ} {w : MarkTable} {n h k : ℕ}
    (hr : LayerRow m b L A σ w n h) (ho : RowOffsets m b a c B n)
    (ht : 0 < t) (ht' : t ≤ 1/8) (hh : (10:ℝ)^9 ≤ h)
    (hh' : 2048*(L+1)^2 ≤ h) (hc : 64*Real.log (256*B) ≤ h)
    (hl : 32*Real.log (Real.log n) ≤ h) (hd : 1 ≤ t*2^k)
    (he : filterAffordable (rowFilter n c t h) h)
    (hun : ⌈(16:ℝ)*2^k*h⌉₊ ≤ n+1)
    (hz : 2*h ≤ shallowLogRootCount (restoredRow m b σ w a) n t) :
    w ∈ layerJetEvent m b (fun i => σ^i) jetFraction (1/256) t h (rowFilter n c t h)
      (jetPrefix k h) (offsetJet m b a σ t n h (rowFilter n c t h)) := by
  have hz' : rowRoots (restoredRow m b σ w a) n h t :=
    exists_ordered_log_root_witness_of_count _ _ _ _ (by
      have : 0 < h := Nat.cast_pos.mp (by linarith : (0:ℝ) < h)
      omega) hz
  apply row_jet_normalize (all_scales hr.params (by linarith [hr.large]))
  intro j
  have hk := jet_kernel ht ht' hh he j
  have ha := ho.remainder hr.params hr.large hr.sign hr.degree hh' hc hl hk
  have hu : 8*(h:ℝ) ≤ t*⌈(16:ℝ)*2^k*h⌉₊ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht.le)
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) h),hh]
  exact hr.prefix hk ha (by linarith) hz' hu hun

end KacChapterSeven
