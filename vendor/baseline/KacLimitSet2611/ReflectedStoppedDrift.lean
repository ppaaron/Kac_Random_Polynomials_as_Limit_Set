import KacLimitSet2611.StoppedReflectedWalk
import KacLimitSet2611.ReflectedPotentialMoments

/-! Expectation of the potential cannot increase while the iid walk is
allowed to step only in the region with nonpositive drift. -/
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace KacLimitSet2611

theorem memLp_reflectedWalk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ} (hZ : ∀ n, MemLp (Z n) 2 μ) (n : ℕ) :
    MemLp (fun ω => reflectedWalk (fun j => Z j ω) n) 2 μ := by
  induction n with
  | zero => exact memLp_const (0,0)
  | succ n ih =>
    simpa only [reflectedWalk_step] using memLp_reflectedNoiseStep ih (hZ n)

private theorem memLp_select {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {A B : Ω → E} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    MemLp (fun ω => if ω ∈ s then A ω else B ω) 2 μ := by
  convert (hA.indicator hs).add (hB.indicator hs.compl) using 1
  funext ω
  by_cases h : ω ∈ s <;> simp [h]

open Classical in
private theorem integral_potential_ite_step_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W Z : Ω → ℝ × ℝ}
    (hW : Measurable W) (hZ : Measurable Z)
    (hW2 : MemLp W 2 μ) (hZ2 : MemLp Z 2 μ) (hInd : IndepFun W Z μ)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {a : ℝ} (ha : 0 ≤ a)
    (hDrift : ∀ w ∈ D, (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z ω)) ∂μ) ≤
      lindleyPotential a w) :
    (∫ ω, lindleyPotential a (if W ω ∈ D then reflectedNoiseStep (W ω) (Z ω) else W ω) ∂μ)
      ≤ ∫ ω, lindleyPotential a (W ω) ∂μ := by
  classical
  let F := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lindleyPotential a (if p.1 ∈ D then reflectedNoiseStep p.1 p.2 else p.1)
  have hF : Measurable F := (measurable_lindleyPotential _).comp
    (Measurable.ite (hD.preimage measurable_fst) measurable_reflectedNoiseStep measurable_fst)
  have hWZ : Measurable (fun ω => (W ω,Z ω)) := hW.prodMk hZ
  have hMap := (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).mp hInd
  let ν := μ.map W
  let η := μ.map Z
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hW.aemeasurable
  haveI : IsProbabilityMeasure η := isProbabilityMeasure_map hZ.aemeasurable
  have hiF : Integrable F (ν.prod η) := by
    change Integrable F ((μ.map W).prod (μ.map Z))
    rw [← hMap,integrable_map_measure hF.aestronglyMeasurable hWZ.aemeasurable]
    exact integrable_lindleyPotential (memLp_select (hD.preimage hW)
      (memLp_reflectedNoiseStep hW2 hZ2) hW2) ha
  have hiV : Integrable (lindleyPotential a) ν := by
    change Integrable (lindleyPotential a) (μ.map W)
    rw [integrable_map_measure (measurable_lindleyPotential _).aestronglyMeasurable hW.aemeasurable]
    exact integrable_lindleyPotential hW2 ha
  have hp (w : ℝ × ℝ) : (∫ z, F (w,z) ∂η) ≤ lindleyPotential a w := by
    by_cases hw : w ∈ D
    · simp only [F,hw,if_true]
      have hm : Measurable (fun z => lindleyPotential a (reflectedNoiseStep w z)) :=
        (measurable_lindleyPotential _).comp
          (measurable_reflectedNoiseStep.comp (measurable_const.prodMk measurable_id))
      rw [show η=μ.map Z from rfl,integral_map hZ.aemeasurable hm.aestronglyMeasurable]
      exact hDrift w hw
    · simp [F,hw]
  calc
    _ = ∫ p, F p ∂(ν.prod η) := by
      change _ = ∫ p, F p ∂((μ.map W).prod (μ.map Z))
      rw [← hMap,integral_map hWZ.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ w, ∫ z, F (w,z) ∂η ∂ν := integral_prod F hiF
    _ ≤ ∫ w, lindleyPotential a w ∂ν := integral_mono hiF.integral_prod_left hiV hp
    _ = _ := integral_map hW.aemeasurable (measurable_lindleyPotential _).aestronglyMeasurable

theorem memLp_stoppedReflectedWalk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ} (hm : ∀ n, Measurable (Z n))
    (hZ : ∀ n, MemLp (Z n) 2 μ) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (N t : ℕ) :
    MemLp (fun ω => stoppedReflectedWalk D (fun j => Z j ω) N t) 2 μ := by
  classical
  induction t with
  | zero => exact memLp_reflectedWalk hZ N
  | succ t ih =>
    have h := memLp_select (hD.preimage (measurable_stoppedReflectedWalk hm hD N t))
      (memLp_reflectedNoiseStep ih (hZ (N+t))) ih
    simpa only [stoppedReflectedWalk] using h

theorem integral_stoppedPotential_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ} (hm : ∀ n, Measurable (Z n))
    (hZ : ∀ n, MemLp (Z n) 2 μ) (hi : iIndepFun Z μ)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {a : ℝ} (ha : 0 ≤ a)
    (hDrift : ∀ n w, w ∈ D → (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z n ω)) ∂μ) ≤
      lindleyPotential a w) (N t : ℕ) :
    (∫ ω, lindleyPotential a (stoppedReflectedWalk D (fun j => Z j ω) N t) ∂μ) ≤
      ∫ ω, lindleyPotential a (reflectedWalk (fun j => Z j ω) N) ∂μ := by
  classical
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have h := integral_potential_ite_step_le (measurable_stoppedReflectedWalk hm hD N t)
      (hm (N+t)) (memLp_stoppedReflectedWalk hm hZ hD N t) (hZ (N+t))
      (indep_stoppedReflectedWalk_next hm hi hD N t) hD ha (hDrift (N+t))
    exact (show _ ≤ _ from h).trans ih

end KacLimitSet2611

