import KacLimitSet2611.FiniteBlockLocalMGFCoupling
import KacLimitSet2611.GrowingBlockProductLaw
import KacLimitSet2611.GrowingBlockIntervalCertificate

/-! Independent finite block couplings yield an exact whole-path coupling
and a deviation bound on every coefficient interval. -/
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory

namespace KacLimitSet2611

def kacIntervalDifference (X G : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i∈Finset.Ico a b,(X i-G i)

theorem exists_iid_gaussian_growingBlock_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    {d : ℕ → ℕ} (hd : ∀ k,0 < d k) (hmono : Monotone d)
    (u : ℕ → ℕ) :
    let Ω := (k : ℕ) → (Fin (d k) → ℝ) × (Fin (d k) → ℝ)
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ X G : Ω → ℕ → ℝ, MeasurePreserving X μ (iidCoefficientMeasure ν) ∧
        MeasurePreserving G μ gaussianCoefficientMeasure ∧
        ∃ C > (0:ℝ), ∀ᵐ ω ∂ μ, ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, x≤y → y≤n →
          |kacIntervalDifference (X ω) (G ω) x y|≤
            C*((d n:ℝ)*Real.log ((n:ℝ)+2)) +
              C*Real.sqrt (Real.log ((n:ℝ)+2)*
                growingBlockIntervalVariance d (1-1/256) n (u n) x y) := by
  obtain ⟨A,hA,a,ha,h⟩ := exists_iid_gaussian_block_mgf_coupling hExp hmean hsq
  choose P hP using (fun k : ℕ => h (d k) (hd k))
  letI : ∀ k,IsProbabilityMeasure (P k) := fun k => (hP k).1
  let Ω := (k : ℕ) → (Fin (d k) → ℝ) × (Fin (d k) → ℝ)
  let μ := Measure.infinitePi P
  let X (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).1)
  let G (ω : Ω) := concatenateGrowingBlocks hd (fun k => (ω k).2)
  let Z (ω : Ω) (k : ℕ) (i : Fin (d k)) := (ω k).1 i-(ω k).2 i
  let D (k : ℕ) (ω : Ω) := finiteBlockTotalError (ω k)
  let r : ℝ := 1-1/256
  have hr : r≤1 := by norm_num [r]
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
    refine ⟨?_,?_⟩
    · change Integrable (F ∘ E) μ
      rw [←integrable_map_measure hFm.aestronglyMeasurable hE.measurable.aemeasurable,hE.map_eq]
      exact hI
    · have hEq := integral_map (μ:=μ) hE.measurable.aemeasurable hFm.aestronglyMeasurable
      rw [hE.map_eq] at hEq
      exact hEq.symm.trans_le hB
  have hs := ae_growingBlockInterval_deviation hD hInd hd hmono hA.le ha hmgf
  obtain ⟨Mx,hMx,hx⟩ := ae_iidCoefficient_log_envelope hExp
  obtain ⟨Mg,hMg,hg⟩ := ae_iidCoefficient_log_envelope hasAbsoluteExponentialMoment_standardGaussian
  let M := Mx+Mg
  let C := max (2*M+16/a) (2*Real.sqrt (8*A))
  have hM : 0≤M := add_nonneg hMx.le hMg.le
  have hC : 0<C := (add_pos_of_nonneg_of_pos (by positivity) (div_pos (by norm_num) ha)).trans_le
    (le_max_left _ _)
  refine ⟨μ,inferInstance,X,G,hX,hG,C,hC,?_⟩
  have hG' : MeasurePreserving G μ (iidCoefficientMeasure (gaussianReal 0 1)) :=
    iidCoefficientMeasure_gaussian ▸ hG
  filter_upwards [hs,hX.quasiMeasurePreserving.ae hx,hG'.quasiMeasurePreserving.ae hg] with ω hw hxω hgω
  filter_upwards [hw,hxω,hgω] with n hwn hxn hgn x y hxy hyn
  have he (i : ℕ) : concatenateGrowingBlocks hd (Z ω) i = X ω i-G ω i := rfl
  have hcap (i : ℕ) (hi : i<n) : |concatenateGrowingBlocks hd (Z ω) i|≤M*Real.log ((n:ℝ)+2) := by
    rw [he]
    apply (abs_sub _ _).trans
    have hlog : Real.log ((n:ℝ)+1)≤Real.log ((n:ℝ)+2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hh := add_le_add ((hxn i hi.le).trans (mul_le_mul_of_nonneg_left hlog hMx.le))
      ((hgn i hi.le).trans (mul_le_mul_of_nonneg_left hlog hMg.le))
    simpa only [M,add_mul] using hh
  have hk : (growingBlockCoordinate hd x).1≤n :=
    (growingBlockCoordinate_le_self hd x).trans (hxy.trans hyn)
  have hl : (growingBlockCoordinate hd y).1≤n :=
    (growingBlockCoordinate_le_self hd y).trans hyn
  have hb := hwn _ hk _ hl
  change |∑ k∈Finset.Ico (growingBlockCoordinate hd x).1 (growingBlockCoordinate hd y).1,
    ∑ j : Fin (d k), Z ω k j| ≤ _ at hb
  have hBound := abs_interval_le_of_growingBlockDeviation hd hmono hA.le ha hr hM (Z ω)
    (u:=u n) hxy hyn hcap hb
  simp only [he] at hBound
  change |kacIntervalDifference (X ω) (G ω) x y| ≤ _ at hBound
  apply hBound.trans
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      have h := Nat.cast_nonneg (α:=ℝ) n; linarith))))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end KacLimitSet2611

