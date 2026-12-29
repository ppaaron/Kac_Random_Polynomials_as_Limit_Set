import KacChapterSeven.SimulatedWindow
import KacChapterSeven.PrefixTrials

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def SharedMass (ν μ : Measure ℝ) (e : ℝ) :=
  ∃ ρ : Measure ℝ, ρ ≤ ν ∧ ρ ≤ μ ∧ 1-e ≤ ρ.real univ

theorem product_dominated {ι : Type*} [Fintype ι] {ρ μ : Measure ℝ} [IsFiniteMeasure ρ]
    (h : ρ ≤ μ) : Measure.pi (fun _ : ι => ρ) ≤ Measure.pi (fun _ : ι => μ) := by
  have ht : (Measure.pi (fun _ : ι => ρ)).toOuterMeasure ≤
      OuterMeasure.pi (fun _ : ι => μ.toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    rw [Measure.coe_toOuterMeasure,Measure.pi_pi]
    exact Finset.prod_le_prod' (fun i _ => h (s i))
  apply Measure.le_iff.mpr
  intro s hs
  conv_rhs => rw [Measure.pi,toMeasure_apply _ _ hs]
  exact ht s

theorem SharedMass.finite {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {e : ℝ} (h : SharedMass ν μ e)
    {ι : Type*} [Fintype ι] {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi (fun _ : ι => ν)).real A ≤
      (Measure.pi (fun _ : ι => μ)).real A + Fintype.card ι * e := by
  obtain ⟨ρ,hν,hμ,hρ⟩ := h
  letI : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hν
  let R := Measure.pi (fun _ : ι => ρ)
  let P := Measure.pi (fun _ : ι => ν)
  let Q := Measure.pi (fun _ : ι => μ)
  have hp : R.real Aᶜ ≤ P.real Aᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (product_dominated hν Aᶜ)
  have hq : R.real A ≤ Q.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) (product_dominated hμ A)
  rw [measureReal_compl hA,measureReal_compl hA,probReal_univ (μ:=P)] at hp
  have hu : R.real univ = (ρ.real univ)^Fintype.card ι := by
    simp [R,measureReal_def,Measure.pi_univ,ENNReal.toReal_pow]
  have hh := one_add_mul_le_pow (show -2 ≤ ρ.real univ - 1 by linarith [show 0 ≤ ρ.real univ from measureReal_nonneg])
    (Fintype.card ι)
  rw [add_sub_cancel] at hh
  change P.real A ≤ Q.real A + _
  linarith only [hp,hq,hu,hh,mul_le_mul_of_nonneg_left hρ
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

theorem SharedMass.prefix {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {e : ℝ} (h : SharedMass ν μ e)
    {n : ℕ} {A : Set Path} (hA : MeasurableSet A) (hd : DependsBefore n A) :
    (iidCoefficientMeasure ν).real A ≤ (iidCoefficientMeasure μ).real A + n*e := by
  let S := Finset.range n
  let f (x : S → ℝ) (i : ℕ) := if hi : i ∈ S then x ⟨i,hi⟩ else 0
  have hm : Measurable f := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S
    · simp only [f,dif_pos h]
      exact measurable_pi_apply _
    · simp only [f,dif_neg h]
      exact measurable_const
  have he : cylinder S (f ⁻¹' A) = A := by
    ext x
    rw [mem_cylinder,mem_preimage]
    exact hd _ _ (fun i hi => by simp [f,S,hi])
  have hc := h.finite (hA.preimage hm)
  rw [Fintype.card_coe,show S.card = n from Finset.card_range n] at hc
  rw [←he,iidCoefficientMeasure,iidCoefficientMeasure,measureReal_def,measureReal_def,
    Measure.infinitePi_cylinder _ (hA.preimage hm),Measure.infinitePi_cylinder _ (hA.preimage hm)]
  exact hc

end KacChapterSeven
