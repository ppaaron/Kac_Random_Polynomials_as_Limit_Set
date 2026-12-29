import KacChapterSeven.ParityJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def rawGap (i : GapLabels) (z : GapWorld) :=
  signedKacCoefficients (gapSign i.2) (z.1 i.1).1

theorem GapEnvironment.rawLaw {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) (i : GapLabels) :
    MeasurePreserving (rawGap i) (gapExperiment m R) gaussianCoefficientMeasure := by
  letI := h.prob
  letI := table_probability hm
  exact (signedKacCoefficients_measurePreserving (gapSign_abs i.2)).comp
    ((h.gaussian _).comp ((measurePreserving_eval_infinitePi R i.1).comp
      (measurePreserving_fst (ν:=tableLaw m))))

def RegularGaps (z : GapWorld) :=
  ∀ i, AccuratePath (gapRef i z) ∧ AccuratePath (rawGap i z)

theorem GapEnvironment.regular {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) :
    ∀ᵐ z ∂gapExperiment m R, RegularGaps z := by
  apply ae_all_iff.mpr
  intro i
  exact ((h.refLaw hm i).quasiMeasurePreserving.ae accurate_path).and
    ((h.rawLaw hm i).quasiMeasurePreserving.ae accurate_path)

theorem gap_parity {L : ℝ} {n k j : ℕ} {z : GapWorld} (s : Bool) (hz : RegularGaps z)
    (hn : z ∉ gapNormFails L n) (hk : k < gapHorizon L n) (hj : j < gapCells L k)
    {u : ℝ} (hu : 1 ≤ u) (hv : gapClock u ∈ Icc (cellStart L k j) (cellStart L k j+1)) :
    JetClose (clockProcess (gapRef (k,s) z)) (fun v => gaussianRegularProcess v (rawGap (k,s) z))
      u (10 * Real.exp (-u) * (Real.log n)^2) := by
  have ha (b : Bool) : gapRef (k,b) z ∉ gapNormBad (cellStart L k j) ((Real.log n)^2) := by
    intro h
    exact hn (mem_iUnion₂.mpr ⟨(k,b),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hk, Finset.mem_univ b⟩,mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,h⟩⟩)
  have he : (fun v => gaussianRegularProcess v (rawGap (k,s) z)) =
      (fun v => wMain v * clockProcess (gapRef (k,s) z) v +
        wCross v * clockProcess (gapRef (k,!s) z) v) :=
    funext fun u => parity_series_value (g:=(z.1 k).1) (s:=s) u
      (hz (k,s)).2 (hz (k,s)).1 (hz (k,!s)).1
  rw [he]
  exact parity_jet_basic hu (sq_nonneg _)
    (clockProcess_deriv _ _).differentiableAt (clockProcess_deriv _ _).differentiableAt
    (clockProcess_size hv (ha s)) (clockProcess_size hv (ha (!s)))

end KacChapterSeven
