import KacChapterSeven.IntervalBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

set_option maxHeartbeats 700000 in
theorem fixed_interval_coupling {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 < A)
    (hc : ∃ P : Measure ((Fin D → ℝ) × (Fin D → ℝ)), IsProbabilityMeasure P ∧
      P.map Prod.fst = Measure.infinitePi (fun _ : Fin D => ν) ∧
      P.map Prod.snd = standardGaussianFinProduct D ∧
      ∀ t : ℝ, |t| ≤ (1 / 16 : ℝ) / Real.sqrt (D : ℝ) →
        Integrable (fun z => Real.exp (t * finiteBlockTotalError z)) P ∧
        mgf finiteBlockTotalError P t ≤ Real.exp (t ^ 2 * (A * (D:ℝ)))) :
    ∃ Q, CoupledToGaussian ν Q ∧ ∀ M ≥ 0, ∀ n : ℕ,
      Q.real (failedInterval M n (blockOffset A M D n) (blockSlope A n)) ≤
        2*((n:ℝ)+2)^(-6:ℝ) := by
  let d := fun _ : ℕ => D
  let a : ℝ := 1/16
  have ha : 0 < a := by norm_num [a]
  have hd : ∀ i, 0 < d i := fun _ => hD
  have hmono : Monotone d := monotone_const
  choose P hP using fun _k : ℕ => hc
  letI : ∀ k,IsProbabilityMeasure (P k) := fun k => (hP k).1
  let Ω := (k : ℕ) → (Fin (d k) → ℝ) × (Fin (d k) → ℝ)
  let μ := Measure.infinitePi P
  let X (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).1)
  let G (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).2)
  let Z (ω : Ω) (k : ℕ) (i : Fin (d k)) := (ω k).1 i-(ω k).2 i
  let D (k : ℕ) (ω : Ω) := finiteBlockTotalError (ω k)
  let r : ℝ := 1
  have hr : r≤1 := le_rfl
  have hX : MeasurePreserving X μ (iidCoefficientMeasure ν) :=
    measurePreserving_concatenateGrowingBlocks hd P (fun _ => Prod.fst)
      (fun k => ⟨measurable_fst,(hP k).2.1⟩)
  have hG : MeasurePreserving G μ gaussianCoefficientMeasure := by
    rw [←iidCoefficientMeasure_gaussian]
    exact measurePreserving_concatenateGrowingBlocks hd P (fun _ => Prod.snd)
      (fun k => ⟨measurable_snd,(hP k).2.2.1⟩)
  have hD (k : ℕ) : Measurable (D k) :=
    (measurable_finiteBlockTotalError _).comp (measurable_pi_apply _)
  have hInd : iIndepFun D μ :=
    iIndepFun_infinitePi (P:=P) (X:=fun k => @finiteBlockTotalError (d k))
      (fun k => measurable_finiteBlockTotalError _)
  have hmgf (k : ℕ) (t : ℝ) (ht : |t|≤a/Real.sqrt (d k:ℝ)) :
      Integrable (fun ω => Real.exp (t*D k ω)) μ ∧
      mgf (D k) μ t ≤ Real.exp (t^2*(A*(d k:ℝ)^r)) := by
    let F (p : (Fin (d k) → ℝ) × (Fin (d k) → ℝ)) := Real.exp (t*finiteBlockTotalError p)
    let E (ω : Ω) := ω k
    have hE : MeasurePreserving E μ (P k) := measurePreserving_evaluate_coupling_block P k
    have hFm : Measurable F := ((measurable_finiteBlockTotalError _).const_mul t).exp
    obtain ⟨hI,hB⟩ := (hP k).2.2.2 t ht
    rw [show r = 1 from rfl,Real.rpow_one]
    refine ⟨?_,?_⟩
    · change Integrable (F ∘ E) μ
      rw [←integrable_map_measure hFm.aestronglyMeasurable hE.measurable.aemeasurable,hE.map_eq]
      exact hI
    · have hEq := integral_map (μ:=μ) hE.measurable.aemeasurable hFm.aestronglyMeasurable
      rw [hE.map_eq] at hEq
      exact hEq.symm.trans_le hB

  let J := fun w => (X w,G w)
  have hJ : Measurable J := hX.measurable.prodMk hG.measurable
  have hQ : CoupledToGaussian ν (μ.map J) := by
    refine ⟨Measure.isProbabilityMeasure_map hJ.aemeasurable,?_,?_⟩
    · rw [Measure.map_map measurable_fst hJ]; exact hX.map_eq
    · rw [Measure.map_map measurable_snd hJ]; exact hG.map_eq
  refine ⟨μ.map J,hQ,?_⟩
  intro M hM n
  obtain ⟨F,_,hf,hw⟩ := interval_deviation hD hInd hd hmono hA.le ha hmgf n
  rw [Measure.real,Measure.map_apply hJ (failedInterval_meas _ _ _ _)]
  apply le_trans _ hf
  apply measureReal_mono _ (measure_ne_top μ F)
  intro ω hω
  by_contra he'
  have hwn := hw ω he'
  apply hω.2
  intro x y hxy hyn
  have he (i : ℕ) : concatenateGrowingBlocks hd (Z ω) i = X ω i-G ω i := rfl
  have hcap (i : ℕ) (hi : i<n) : |concatenateGrowingBlocks hd (Z ω) i|≤M*Real.log ((n:ℝ)+2) :=
    hω.1 _ hi
  have hk : (growingBlockCoordinate hd x).1≤n :=
    (growingBlockCoordinate_le_self hd x).trans (hxy.trans hyn)
  have hl : (growingBlockCoordinate hd y).1≤n :=
    (growingBlockCoordinate_le_self hd y).trans hyn
  have hb := hwn _ hk _ hl
  change |∑ k∈Finset.Ico (growingBlockCoordinate hd x).1 (growingBlockCoordinate hd y).1,
    ∑ j : Fin (d k), Z ω k j| ≤ _ at hb
  have hBound := abs_interval_le_of_growingBlockDeviation hd hmono hA.le ha hr hM (Z ω)
    (u:=0) hxy hyn hcap hb
  simp only [he] at hBound
  exact hBound.trans (constant_block_bound (d := d 0) (n := n) (i := x) (j := y) A M)

end KacChapterSeven
