import KacChapterSeven.GapTilt

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ClusterCost {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y : Ω → ℝ) (L : ℝ) (n : ℕ) :=
  Measurable Y ∧ Integrable (fun z => Real.exp (3*Y z)) Q ∧
    mgf Y Q 3 ≤ Real.exp (3*(0.015*rho L*Real.log n))

def inwardCap (x : Path) (n : ℕ) :=
  min (3*Real.log n) (realRootCount (kacPolynomial x n) (Icc (-1) 1):ℝ)

/-- The joint estimates needed before applying the exponential Markov inequality.
The error count may be capped on the exceptional event. -/
def JointCounts (L θ ε : ℝ) (ν : Measure ℝ) (n : ℕ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Path)
    (X : GapLabels → Ω → ℝ) (Y : Ω → ℝ) (F : Set Ω),
    IsProbabilityMeasure P ∧ MeasurePreserving U P (iidCoefficientMeasure ν) ∧
    GaussianGaps P L X ∧ P.real F ≤ (n:ℝ)^(-3:ℝ) ∧
    ClusterCost (gapTilt P (gapTotal L n X) θ) Y L n ∧
    ∀ᵐ z ∂P, z ∉ F → inwardCap (U z) n ≤
      gapTotal L n X z + Y z + (2.005*rho L + ε)*Real.log n

theorem joint_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L θ : ℝ} {n : ℕ} {G Y : Ω → ℝ} (ht : θ ∈ Ioc (0:ℝ) 3)
    (hg : Integrable (fun x => Real.exp (θ*G x)) P) (hc : ClusterCost (gapTilt P G θ) Y L n) :
    Integrable (fun z => Real.exp (θ*(G z+Y z))) P ∧
      mgf (fun z => G z+Y z) P θ ≤ mgf G P θ * (2*Real.exp (θ*(0.015*rho L*Real.log n))) := by
  letI : IsProbabilityMeasure (gapTilt P G θ) := isProbabilityMeasure_tilted hg
  obtain ⟨hi,hb⟩ := subcritical_cost hc.1 ht hc.2.1 hc.2.2
  obtain ⟨hi',he⟩ := gapTilt_sum hg hi
  exact ⟨hi',he.trans_le (mul_le_mul_of_nonneg_left hb (mgf_pos hg).le)⟩

theorem joint_chernoff {L θ ε : ℝ} (hL : 30 ≤ L) (ht : θ ∈ Ioc (0:ℝ) 3) (he : 0 < ε)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ} (hu : u < 3) :
    ∀ᶠ n : ℕ in atTop, JointCounts L θ ε ν n →
      (iidCoefficientMeasure ν).real {x | u < inner x n} ≤
        (n:ℝ)^(-3:ℝ) + 2*(n:ℝ)^(exponentI L u θ+(1+θ)*ε) := by
  filter_upwards [gap_exponential_upper hL ht.1.le he,eventually_gt_atTop 1]
    with n h hn hJ
  obtain ⟨Ω,m,P,U,X,Y,F,hP,hU,hX,hF,hY,hc⟩ := hJ
  let G := gapTotal L n X
  let t := (u - (2.005*rho L + ε))*Real.log n
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have hm : Measurable (fun x => inner x n) :=
    ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)).div_const _
  rw [←hU.measureReal_preimage (measurableSet_lt (measurable_const (a:=u)) hm).nullMeasurableSet]
  have hsub : P.real (U ⁻¹' {x | u < inner x n}) ≤ P.real (F ∪ {z | t ≤ G z + Y z}) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hc] with z hz hx
    by_cases hf : z ∈ F
    · exact Or.inl hf
    have h₁ : u*Real.log n < inwardCap (U z) n :=
      lt_min (mul_lt_mul_of_pos_right hu hp) ((lt_div_iff₀ hp).mp hx)
    right
    change t ≤ G z + Y z
    unfold t G
    linarith only [h₁,hz hf]
  apply (hsub.trans (measureReal_union_le _ _)).trans
  apply add_le_add hF
  obtain ⟨hi,hb⟩ := joint_mgf ht (gap_exponential hX n θ).2.1 hY
  apply (measure_ge_le_exp_mul_mgf t ht.1.le hi).trans
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h P X hX) (by positivity))
    (Real.exp_pos _).le).trans_eq
  rw [Real.rpow_def_of_pos (by positivity)]
  unfold t exponentI
  rw [←mul_assoc,←Real.exp_add,mul_left_comm,←Real.exp_add]
  congr 2
  ring

end KacChapterSeven
