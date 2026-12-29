import KacLimitSet2611.GaussianCenteredProfile
import KacLimitSet2611.GaussianDegreeProcess

/-! Degree-indexed profile events are measurable path events up to null
sets. The finite mesh controls every intermediate centered length. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem centeredCountProfile_full_lower {Ω : Type*} {Z : ℝ → Ω → ℝ} {m : ℕ}
    (hm : 0 < m) {L a η : ℝ} {ω : Ω} (hω : ω∈centeredCountProfileEvent Z m L a η) :
    (a-η)*L ≤ Z L ω := by
  have he : (m:ℝ)≠0 := (Nat.cast_pos.mpr hm).ne'
  simpa only [Fin.val_last,div_self he,one_mul,mul_one] using hω.2 (Fin.last m)

theorem centeredCountProfile_lower_at_length {Ω : Type*} {Z : ℝ → Ω → ℝ} {m : ℕ}
    (hm : 0 < m) {L a η r : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hr₀ : 0 ≤ r) (hr₁ : r ≤ L)
    {ω : Ω} (hZ : Monotone (fun t => Z t ω)) (hω : ω∈centeredCountProfileEvent Z m L a η) :
    a*r-(η+a/m)*L ≤ Z r ω := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let x := (m:ℝ)*r/L
  have hx₀ : 0 ≤ x := div_nonneg (mul_nonneg hm'.le hr₀) hL.le
  have hx₁ : x ≤ (m:ℝ) :=
    (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hr₁ hm'.le)
  let j := ⌊x⌋₊
  have hj₀ : (j:ℝ) ≤ x := Nat.floor_le hx₀
  have hj₁ : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
  have hj : j ≤ m := by exact_mod_cast hj₀.trans hx₁
  let i : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let u := (j:ℝ)/m
  have he : x*(L/m)=r := by
    dsimp only [x]
    field_simp [hm'.ne',hL.ne']
  have hu₀ : u*L ≤ r := by
    have h := mul_le_mul_of_nonneg_right hj₀ (div_nonneg hL.le hm'.le)
    rw [he] at h
    simpa only [u,div_eq_mul_inv,mul_assoc,mul_comm L] using h
  have hu₁ : r ≤ u*L+L/m := by
    have h := mul_le_mul_of_nonneg_right hj₁.le (div_nonneg hL.le hm'.le)
    rw [he,add_mul,one_mul] at h
    have hv : (j:ℝ)*(L/m)=u*L := by dsimp only [u]; ring
    rwa [hv] at h
  have hbound : (a*u-η)*L ≤ Z (u*L) ω := hω.2 i
  calc
    _ ≤ (a*u-η)*L := by
      have h := mul_le_mul_of_nonneg_left hu₁ ha
      have he' : a*(u*L+L/m)-(η+a/m)*L=(a*u-η)*L := by ring
      linarith only [h,he']
    _ ≤ _ := hbound.trans (hZ hu₀)

noncomputable def pathCenteredZeroCount (L : ℝ) (p : ℝ → ℝ) : ℝ :=
  pathGridZeroCount (-(L/2)) (L/2) p

theorem measurable_pathCenteredZeroCount (L : ℝ) : Measurable (pathCenteredZeroCount L) :=
  (Measurable.of_discrete : Measurable (fun j : ℕ => (j:ℝ))).comp
    (measurable_pathGridZeroCount _ _)

private theorem pathGridZeroCount_self (a : ℝ) (p : ℝ → ℝ) : pathGridZeroCount a a p=0 := by
  have h (n : ℕ) : pathGridSignCount a a n p=0 := by
    simp [pathGridSignCount,gaussianGridPoint,gaussianGridStep,not_lt.mpr (mul_self_nonneg (p a))]
  exact (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (h n).symm))).limUnder_eq

theorem pathCenteredZeroCount_eq_count_ae {L : ℝ} (hL : 0 ≤ L) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      pathCenteredZeroCount L (fun x => gaussianRegularProcess x ω)=gaussianCenteredZeroCount L ω := by
  rcases hL.eq_or_lt with he | hp
  · subst L
    filter_upwards [gaussianIntervalZeroCount_self_ae 0] with ω hω
    simp only [pathCenteredZeroCount,gaussianCenteredZeroCount,zero_div,neg_zero,pathGridZeroCount_self,hω]
  · filter_upwards [pathGridZeroCount_eq_gaussianIntervalZeroCount_ae (show -(L/2) < L/2 by linarith)]
      with ω hω
    exact congrArg (Nat.cast : ℕ → ℝ) hω

noncomputable def gaussianDegreeCenteredZeroCount (n : ℤ) (L : ℝ) (ω : ℤ → ℝ) : ℝ :=
  gaussianCenteredZeroCount L (gaussianBackwardCoefficients n ω)

theorem measurable_gaussianDegreeCenteredZeroCount (n : ℤ) (L : ℝ) :
    Measurable (gaussianDegreeCenteredZeroCount n L) :=
  (measurable_gaussianCenteredZeroCount L).comp (measurable_gaussianBackwardCoefficients n)

theorem gaussianDegreeCenteredZeroCount_mono (n : ℤ) (ω : ℤ → ℝ) :
    Monotone (fun L => gaussianDegreeCenteredZeroCount n L ω) :=
  fun _ _ h => gaussianCenteredZeroCount_mono h (gaussianBackwardCoefficients n ω)

theorem gaussianDegreeCenteredProfile_measure (n : ℤ) (m : ℕ) (L a η : ℝ) :
    gaussianBilateralMeasure.real (centeredCountProfileEvent (gaussianDegreeCenteredZeroCount n) m L a η) =
      gaussianCoefficientMeasure.real (centeredCountProfileEvent gaussianCenteredZeroCount m L a η) := by
  let P := gaussianBackwardCoefficients n
  have hP : MeasurePreserving P gaussianBilateralMeasure gaussianCoefficientMeasure :=
    ⟨measurable_gaussianBackwardCoefficients n,gaussianBackwardCoefficients_map n⟩
  let E := centeredCountProfileEvent gaussianCenteredZeroCount m L a η
  change gaussianBilateralMeasure.real (P ⁻¹' E)=gaussianCoefficientMeasure.real E
  exact hP.measureReal_preimage (measurableSet_centeredCountProfileEvent
    measurable_gaussianCenteredZeroCount m L a η).nullMeasurableSet

theorem gaussianDegreeCenteredProfile_ae_path (n : ℤ) (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (a η : ℝ) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      ω∈centeredCountProfileEvent (gaussianDegreeCenteredZeroCount n) m L a η ↔
      (fun t => gaussianDegreeProcess n t ω)∈centeredCountProfileEvent pathCenteredZeroCount m L a η := by
  let P := gaussianBackwardCoefficients n
  have hP : MeasurePreserving P gaussianBilateralMeasure gaussianCoefficientMeasure :=
    ⟨measurable_gaussianBackwardCoefficients n,gaussianBackwardCoefficients_map n⟩
  have h₀ := pathCenteredZeroCount_eq_count_ae hL
  have h₁ := ae_all_iff.mpr (fun j : Fin (m+1) =>
    pathCenteredZeroCount_eq_count_ae
      (show 0 ≤ ((j.val:ℝ)/m)*L from mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL))
  filter_upwards [hP.quasiMeasurePreserving.ae h₀,hP.quasiMeasurePreserving.ae h₁] with ω h₀ h₁
  change (gaussianCenteredZeroCount L (P ω) ≤ (a+η)*L ∧
    ∀ j : Fin (m+1), (a*((j.val:ℝ)/m)-η)*L ≤ gaussianCenteredZeroCount (((j.val:ℝ)/m)*L) (P ω)) ↔
    (pathCenteredZeroCount L (fun t => gaussianRegularProcess t (P ω)) ≤ (a+η)*L ∧
      ∀ j : Fin (m+1), (a*((j.val:ℝ)/m)-η)*L ≤ pathCenteredZeroCount (((j.val:ℝ)/m)*L)
        (fun t => gaussianRegularProcess t (P ω)))
  simp only [h₀,h₁]

end KacLimitSet2611
