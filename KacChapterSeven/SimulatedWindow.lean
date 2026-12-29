import KacChapterSeven.CylinderMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def BackgroundLaw (K : ℕ) (m : ℝ) (ν : Measure ℝ) :=
  (∀ᵐ y ∂ν, |y| ≤ padScale K^4) ∧
  ∃ a b : ℝ, 1 ≤ a ∧ a ≤ padScale K^4 ∧ |b-m| ≤ (K:ℝ)^(-(3/4):ℝ) ∧
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ BoundedUnit (logHorizon (padIndex K)) η ∧
      MeasurePreserving (fun x => a*x+b) η ν

theorem simulated_window {c ε δ : ℝ} (hc : d < c) (hcost : fraction*kacRate c < 1)
    (he : 0 < ε) (hd : 0 < δ) (m : ℝ) (S : Finset ℕ) (B : Set (S → ℝ)) (hB : MeasurableSet B) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → S.card*w ≤ 0.00000001 →
    ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν], BackgroundLaw K m ν →
      let P := iidCoefficientMeasure (simulated w m ν)
      (P.real (cylinder S B) - S.card*w - δ)*0.00000007 ≤
        P.real (cylinder S B ∩ upWindow K c ε) := by
  filter_upwards [conditional_window hc hcost he hd m,eventually_gt_atTop 0]
    with K h hk w hw hs ν _ hν
  intro P
  obtain ⟨hsupp,a,b,ha,ha',hb,η,hη,hunit,hY⟩ := hν
  obtain ⟨μ,hμ,hx,F,hF,hp,hsel⟩ := h w hw η hunit
  let Y (x : BackSample) := rawBackground a b (backPath x)
  have hy : MeasurePreserving Y μ (iidCoefficientMeasure ν) := (iid_preserving hY).comp hx
  let R := fun p : BackSample × (Path × Path) => restored w m (Y p.1) p.2
  have hr : MeasurePreserving R (μ.prod restorations) P :=
    (simulated_paths _ _ _).comp (hy.prod (MeasurePreserving.id _))
  have hh : ∀ᵐ x ∂μ, x ∉ F →
      0.00000008 ≤ restorations.real {z | restored w m (Y x) z ∈ upWindow K c ε} := by
    have ht : ∀ᵐ x ∂μ, ∀ i, |Y x i| ≤ padScale K^4 :=
      ae_all_iff.mpr fun i => ((measurePreserving_eval_infinitePi (fun _ => ν) i).comp
        hy).quasiMeasurePreserving.ae hsupp
    filter_upwards [ht] with x hxx hx'
    exact hsel x hx' a b ⟨ha,ha',hb,fun i _ => hxx i⟩
  rw [← hr.measureReal_preimage (hB.cylinder S).nullMeasurableSet,
    ← hr.measureReal_preimage ((hB.cylinder S).inter (upWindow_meas _ _ _)).nullMeasurableSet]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hp) (by norm_num)).trans
    (cylinder_marks_bound hy.measurable (hw.pos hk) hB hF hs (upWindow_meas _ _ _) hh)

end KacChapterSeven
