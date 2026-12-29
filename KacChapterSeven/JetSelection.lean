import KacChapterSeven.JetWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem selected_layer_jets {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path)
    (S : Finset RowIndex) (h t : RowIndex → ℝ) (hh : ∀ r, 0 < h r)
    (α : Bool → Path) (E : RowIndex → Finset ℕ) {η γ A : ℝ} (hA : 0 < A)
    (hf : ∀ r ∈ S, ∀ z : Fin ⌊η*h r⌋₊ → ℝ,
      (tableLaw m).real (layerJetEvent m b (α r.1) η γ (t r) (h r) (E r)
        (jetWindow r.2 (h r)) z) ≤ Real.exp (-(46*A*h r)))
    (z : ∀ r, Fin ⌊η*h r⌋₊ → ℝ) :
    (tableLaw m).real (⋂ r ∈ S, layerJetEvent m b (α r.1) η γ (t r) (h r) (E r)
      (jetPrefix r.2 (h r)) (z r)) ≤ Real.exp (-(A * ∑ r ∈ S, h r)) := by
  letI := table_probability hm
  obtain ⟨U,hU,hdis,hMass⟩ := exists_signed_dyadic_disjoint_windows S h hh
  let d (r : RowIndex) := ⌊η*h r⌋₊
  let B (r : RowIndex) := layerJetWeight m b (α r.1) η (t r) (h r) (E r)
  let e (r : RowIndex) := Real.exp (-γ*h r)
  have hf' (r : RowIndex) (hr : r ∈ U) (a : Fin (d r) → ℝ) :
      (tableLaw m).real {w | ∀ j, |linearCoefficientJet (B r) (jetWindow r.2 (h r))
        (fun i => localVariable m b i w) j - a j| ≤ e r} ≤ Real.exp (-(46*A*h r)) := by
    have h' := hf r (hU hr) a
    rw [layerJet_linear] at h'
    exact h'
  have hb := measureReal_signed_window_prefix_subfamily_le_exp
    (localVariable_independent hm b) (localVariable_meas m b) U
    (by norm_num : (1/64:ℝ)<16) h hh hdis d B z e (L:=46*A) hf' Finset.univ
  apply le_trans _ (hb.trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    refine mem_iInter₂.mpr ?_
    intro r _
    have h' := mem_iInter₂.mp hw r.val (hU r.property)
    rw [layerJet_linear] at h'
    exact h'
  · rw [Finset.sum_coe_sort U h,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hMass hA.le]

end KacChapterSeven
