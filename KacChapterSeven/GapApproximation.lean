import KacChapterSeven.GapTolerance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapFunction (m b : Path) (k n : ℕ) (s : Bool) (w : MarkTable) :=
  kacSechEval (signedFull m b k s w) n

def InsideGap (L H : ℝ) (n k j : ℕ) :=
  ∀ u ∈ clockWindow (cellStart L k j), gapInterior L H n k u

def GapApprox (m b : Path) (L H η : ℝ) (Q n : ℕ) (z : GapWorld) :=
  let w := gapSplice L H n z
  GapRegular L η Q n z ∧ w ∉ advanceFailure m n 5 ∧
  ∀ k < gapHorizon L n, ∀ j < gapCells L k, InsideGap L H n k j →
    ∀ s : Bool, ∀ u ∈ clockWindow (cellStart L k j),
    JetClose (clockProcess (gapRef (k,s) z) + gapResidual m b L H n k s w)
      (gapFunction m b k n s w) u (fineError Q (Real.log n)/16)

theorem gap_approximation {m b : Path} {L η : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hη : 0 < η) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ n : ℕ in atTop, ∀ {R : ℕ → Measure GapSample},
    GapEnvironment m b L (Q+1) n R → ∀ H : ℝ, 2 ≤ H →
    trimRate Q * Real.log (Real.log n) ≤ H →
    (gapExperiment m R).real {z | ¬GapApprox m b L H η Q n z} ≤ (n:ℝ)^(-4:ℝ) := by
  obtain ⟨Q,hQ,ht⟩ := gap_ready_tail hp hL hη
  have hm := all_scales hp (by linarith)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [ht,gapHorizon_bound hL,eventually_ge_atTop 11,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 100000),
    tendsto_log_natCast_atTop.eventually
      (eventually_ge_atTop (1+9*third (gaussianReal 0 1)))] with n hn hh hn' hl he R h H hH htrim
  letI := h.world hm
  apply le_trans _ (hn h H (by linarith))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.regular hm] with z hz
  intro ha hc
  apply ha
  refine ⟨hc.1,hc.2.2.2.2,?_⟩
  intro k hk j hj hi s u hu
  have hkn := hk.trans_le hh.2
  have hw : width k ≤ Real.log n := by
    apply le_trans _ hh.1
    unfold width
    exact_mod_cast hk
  have hd := (trim_depth (by linarith : 22 ≤ Real.log n) htrim).1
  have hx := gap_jet hL hm hn' hH hd hk hkn hj s hz hc.1.1 hc.2.1 hc.2.2.2.1
    (hc.2.2.1 k hkn s) (hi u hu) hu
  exact hx.mono (gap_jet_small hL hH (by omega) hl he hw htrim (hi u hu))

end KacChapterSeven
