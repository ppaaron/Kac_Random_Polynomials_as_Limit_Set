import KacChapterSeven.GapPressure

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev GapLabels := ℕ × Bool

def gapLabels (L : ℝ) (n : ℕ) := Finset.range (gapHorizon L n) ×ˢ (Finset.univ : Finset Bool)

def GaussianGaps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ)
    (X : GapLabels → Ω → ℝ) :=
  iIndepFun X P ∧ ∀ i, Measurable (X i) ∧
    IdentDistrib (X i) (gaussianZeroCount (2*L*width i.1)) P gaussianCoefficientMeasure

def gapTotal {Ω : Type*} (L : ℝ) (n : ℕ) (X : GapLabels → Ω → ℝ) :=
  ∑ i ∈ gapLabels L n, X i

theorem gap_exponential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ} {X : GapLabels → Ω → ℝ} (h : GaussianGaps P L X) (n : ℕ) (θ : ℝ) :
    Measurable (gapTotal L n X) ∧
    Integrable (fun x => Real.exp (θ*gapTotal L n X x)) P ∧
    cgf (gapTotal L n X) P θ = ∑ k ∈ Finset.range (gapHorizon L n), 2*sectionPressure L θ k := by
  have hm (i : GapLabels) := (h.2 i).1
  have he (i : GapLabels) := (h.2 i).2.comp
    (show Measurable (fun x : ℝ => Real.exp (θ*x)) by fun_prop)
  have hi (i : GapLabels) (_ : i ∈ gapLabels L n) :
      Integrable (fun x => Real.exp (θ*X i x)) P :=
    (he i).integrable_iff.mpr (integrable_exp_gaussianZeroCount _ θ)
  have hc (i : GapLabels) : cgf (X i) P θ = sectionPressure L θ i.1 :=
    congrArg Real.log (he i).integral_eq
  refine ⟨by rw [show gapTotal L n X = (fun x => ∑ i ∈ gapLabels L n, X i x) from
    funext (fun x => Finset.sum_apply x _ _)]; exact Finset.measurable_fun_sum _ (fun i _ => hm i),h.1.integrable_exp_mul_sum hm hi,?_⟩
  rw [gapTotal,h.1.cgf_sum hm hi,gapLabels,Finset.sum_product]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_bool,two_smul,two_mul]

theorem gap_exponential_upper {L θ ε : ℝ} (hL : 30 ≤ L) (ht : 0 ≤ θ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : GapLabels → Ω → ℝ), GaussianGaps P L X →
      mgf (gapTotal L n X) P θ ≤ Real.exp ((gapShare L*kacPressure θ + ε)*Real.log n) := by
  filter_upwards [(gap_pressure_limit hL ht).eventually (ge_mem_nhds
    (lt_add_of_pos_right _ he)),eventually_gt_atTop 1] with n h hn Ω _ P _ X hX
  obtain ⟨_,hi,hc⟩ := gap_exponential hX n θ
  apply (Real.log_le_iff_le_exp (mgf_pos' (NeZero.ne _) hi)).mp
  exact hc.trans_le ((div_le_iff₀ (Real.log_pos (by exact_mod_cast hn))).mp h)

end KacChapterSeven
