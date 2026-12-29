import KacLimitSet2611.GaussianProfileTiltTail

/-! With a finite rational mesh, exponential tilting gives a lower
bound for a centered zero-count profile. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

def centeredCountProfileEvent {Ω : Type*} (Z : ℝ → Ω → ℝ)
    (m : ℕ) (L a η : ℝ) : Set Ω :=
  {ω | Z L ω ≤ (a+η)*L ∧ ∀ j : Fin (m+1),
    (a*((j.val:ℝ)/m)-η)*L ≤ Z (((j.val:ℝ)/m)*L) ω}

theorem measurableSet_centeredCountProfileEvent {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ → Ω → ℝ} (hZ : ∀ t, Measurable (Z t)) (m : ℕ) (L a η : ℝ) :
    MeasurableSet (centeredCountProfileEvent Z m L a η) := by
  rw [show centeredCountProfileEvent Z m L a η = {ω | Z L ω ≤ (a+η)*L} ∩
    ⋂ j : Fin (m+1), {ω | (a*((j.val:ℝ)/m)-η)*L ≤ Z (((j.val:ℝ)/m)*L) ω} by
      ext ω
      simp [centeredCountProfileEvent]]
  exact (measurableSet_le (hZ L) measurable_const).inter
    (MeasurableSet.iInter (fun j => measurableSet_le measurable_const (hZ (((j.val:ℝ)/m)*L))))

private def gaussianCenteredProfileBad (m : ℕ) (L a η : ℝ) :
    Option (Fin (m+1)) → Set (ℕ → ℝ)
  | none => gaussianCenteredProfileUpperBad L a η
  | some j => gaussianCenteredProfileLowerBad L ((j.val:ℝ)/m) a η

private theorem measurableSet_gaussianCenteredProfileBad (m : ℕ) (L a η : ℝ)
    (i : Option (Fin (m+1))) : MeasurableSet (gaussianCenteredProfileBad m L a η i) := by
  cases i with
  | none => exact measurableSet_gaussianCenteredProfileUpperBad L a η
  | some j => exact measurableSet_gaussianCenteredProfileLowerBad L ((j.val:ℝ)/m) a η

private theorem gaussianCenteredProfile_compl (m : ℕ) (L a η : ℝ) :
    (centeredCountProfileEvent gaussianCenteredZeroCount m L a η)ᶜ =
      ⋃ i, gaussianCenteredProfileBad m L a η i := by
  ext ω
  change (¬ (gaussianCenteredZeroCount L ω ≤ (a+η)*L ∧ ∀ j : Fin (m+1),
    (a*((j.val:ℝ)/m)-η)*L ≤ gaussianCenteredZeroCount (((j.val:ℝ)/m)*L) ω)) ↔ _
  rw [mem_iUnion]
  constructor
  · intro h
    by_cases hU : gaussianCenteredZeroCount L ω ≤ (a+η)*L
    · have hbad := not_forall.mp (fun hL => h ⟨hU,hL⟩)
      obtain ⟨j,hj⟩ := hbad
      exact ⟨some j,lt_of_not_ge hj⟩
    · exact ⟨none,lt_of_not_ge hU⟩
  · rintro ⟨i,hi⟩ ⟨hU,hL⟩
    cases i with
    | none => exact not_lt_of_ge hU hi
    | some j => exact not_lt_of_ge (hL j) hi

theorem eventually_gaussianCenteredProfile_measure_lower {m : ℕ} (hm : 0 < m)
    {s a η δ : ℝ} (hs : 0 < s) (ha : deriv kacPressure s=a) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-(a*s-kacPressure s+s*η+δ)*L) ≤
        gaussianCoefficientMeasure.real (centeredCountProfileEvent gaussianCenteredZeroCount m L a η) := by
  obtain ⟨t,ht,hts,hplus,hminus⟩ := exists_kacPressure_tilt_increment hs ha (show 0 < η/2 by positivity)
  let g := t*η/4
  have hg : 0 < g := by dsimp only [g]; positivity
  let D : ℝ := Fintype.card (Option (Fin (m+1)))
  have hD : 0 < D := by
    simp [D]
    positivity
  let d := (1/2:ℝ)/D
  have hd : 0 < d := div_pos (by norm_num) hD
  have htail (i : Option (Fin (m+1))) :
      ∀ᶠ L : ℝ in atTop,
        (∫ ω in gaussianCenteredProfileBad m L a η i,
          Real.exp (s*gaussianCenteredZeroCount L ω) ∂gaussianCoefficientMeasure) ≤
          Real.exp ((kacPressure s-g)*L) := by
    cases i with
    | none => exact eventually_gaussianCenteredProfileUpperBad_tilt_le hs ht hη hplus
    | some j =>
      exact eventually_gaussianCenteredProfileLowerBad_tilt_le hm
        (Nat.le_of_lt_succ j.isLt) hs ht hts hη hminus
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr htail,
    eventually_exp_pressure_deficit_le_centered_mgf_mul hs.le hg hd,
    eventually_exp_pressure_deficit_le_centered_mgf_mul hs.le hδ (by norm_num : 0 < (1/2:ℝ))]
    with L hL htail hsmall htarget
  let E := centeredCountProfileEvent gaussianCenteredZeroCount m L a η
  let A := gaussianCenteredProfileBad m L a η
  let f (ω : ℕ → ℝ) := Real.exp (s*gaussianCenteredZeroCount L ω)
  let M := mgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s
  have hf : Integrable f gaussianCoefficientMeasure := integrable_exp_gaussianCenteredZeroCount hL s
  have hE : MeasurableSet E := measurableSet_centeredCountProfileEvent
    measurable_gaussianCenteredZeroCount m L a η
  have hBad : (∫ ω in Eᶜ, f ω ∂gaussianCoefficientMeasure) ≤ (1/2:ℝ)*M := by
    rw [show Eᶜ=⋃ i, A i from gaussianCenteredProfile_compl m L a η]
    calc
      _ ≤ ∑ i, ∫ ω in A i, f ω ∂gaussianCoefficientMeasure :=
        setIntegral_iUnion_fintype_le_of_nonneg hf (fun _ => (Real.exp_pos _).le) A
          (measurableSet_gaussianCenteredProfileBad m L a η)
      _ ≤ ∑ _ : Option (Fin (m+1)), d*M :=
        Finset.sum_le_sum (fun i _ => (htail i).trans hsmall)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change D*(d*M)=(1/2:ℝ)*M
        unfold d
        field_simp [hD.ne']
  have hGood : (1/2:ℝ)*M ≤ ∫ ω in E, f ω ∂gaussianCoefficientMeasure := by
    have h := integral_add_compl hE hf
    change (∫ ω in E, f ω ∂gaussianCoefficientMeasure)+
      (∫ ω in Eᶜ, f ω ∂gaussianCoefficientMeasure)=M at h
    linarith
  let b := s*((a+η)*L)
  have hUpper : (∫ ω in E, f ω ∂gaussianCoefficientMeasure) ≤
      gaussianCoefficientMeasure.real E*Real.exp b := by
    rw [←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hE
    intro ω hω
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hω.1 hs.le
  apply le_of_mul_le_mul_right _ (Real.exp_pos b)
  rw [←Real.exp_add,show -(a*s-kacPressure s+s*η+δ)*L+b=(kacPressure s-δ)*L by
    dsimp only [b]
    ring]
  exact htarget.trans (hGood.trans hUpper)

end KacLimitSet2611
