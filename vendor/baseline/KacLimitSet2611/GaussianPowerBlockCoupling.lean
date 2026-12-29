import KacLimitSet2611.GaussianPowerBlockWindows
import KacLimitSet2611.GaussianProfileBlockProbability
import KacLimitSet2611.GaussianIndependentBlocks
import KacLimitSet2611.HarmonicDivergence
import KacLimitSet2611.IndependentBlockLimsup

/-! Auxiliary block successes are independent. The original and auxiliary
full-window counts disagree in only finitely many polynomial blocks. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace KacLimitSet2611

abbrev GaussianBlockSample := (ℤ ⊕ (ℕ × ℤ)) → ℝ

noncomputable def gaussianBlockMeasure : Measure GaussianBlockSample :=
  gaussianProductMeasure (ℤ ⊕ (ℕ × ℤ))

instance : IsProbabilityMeasure gaussianBlockMeasure := by
  unfold gaussianBlockMeasure
  infer_instance

def gaussianBlockOriginal : GaussianBlockSample → ℤ → ℝ :=
  reindexCoefficients (Sum.inl : ℤ → ℤ ⊕ (ℕ × ℤ))

theorem gaussianBlockOriginal_preserving :
    MeasurePreserving gaussianBlockOriginal gaussianBlockMeasure gaussianBilateralMeasure :=
  ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _ Sum.inl_injective⟩

def gaussianPowerBlockCoefficients (p j : ℕ) : GaussianBlockSample → ℤ → ℝ :=
  gaussianDegreeBlockCoefficients (fun j => (gaussianPowerBlockStart p j:ℤ))
    (fun j => (gaussianPowerBlockEnd p j:ℤ)) j

theorem gaussianPowerBlockCoefficients_preserving (p j : ℕ) :
    MeasurePreserving (gaussianPowerBlockCoefficients p j) gaussianBlockMeasure gaussianBilateralMeasure :=
  gaussianDegreeBlockCoefficients_preserving _ _ j

def gaussianPowerBlockSuccess (p m : ℕ) (a η : ℝ) (j : ℕ) : Set (ℤ → ℝ) :=
  ⋃ i : Fin (gaussianPowerBlockSize p j),
    centeredCountProfileEvent (gaussianDegreeCenteredZeroCount (gaussianPowerBlockCandidate p j i:ℤ)) m
      (gaussianBlockWindow (gaussianPowerBlockSize p j)) a η

theorem measurableSet_gaussianPowerBlockSuccess (p m : ℕ) (a η : ℝ) (j : ℕ) :
    MeasurableSet (gaussianPowerBlockSuccess p m a η j) :=
  MeasurableSet.iUnion (fun _ => measurableSet_centeredCountProfileEvent
    (measurable_gaussianDegreeCenteredZeroCount _) _ _ _ _)

def gaussianPowerBlockAuxSuccess (p m : ℕ) (a η : ℝ) (j : ℕ) : Set GaussianBlockSample :=
  gaussianPowerBlockCoefficients p j ⁻¹' gaussianPowerBlockSuccess p m a η j

theorem measurableSet_gaussianPowerBlockAuxSuccess (p m : ℕ) (a η : ℝ) (j : ℕ) :
    MeasurableSet (gaussianPowerBlockAuxSuccess p m a η j) :=
  (gaussianPowerBlockCoefficients_preserving p j).measurable
    (measurableSet_gaussianPowerBlockSuccess p m a η j)

theorem iIndepSet_gaussianPowerBlockAuxSuccess (p m : ℕ) (a η : ℝ) :
    iIndepSet (gaussianPowerBlockAuxSuccess p m a η) gaussianBlockMeasure := by
  apply (iIndepSet_iff_meas_biInter (measurableSet_gaussianPowerBlockAuxSuccess p m a η)).mpr
  intro S
  have h := gaussianDegreeBlockCoefficients_indep _ _ (gaussianPowerBlock_disjoint p)
  exact h.measure_inter_preimage_eq_mul S (sets := gaussianPowerBlockSuccess p m a η)
    (fun i _ => measurableSet_gaussianPowerBlockSuccess p m a η i)

theorem tsum_gaussianPowerBlockAuxSuccess_eq_top {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    {a s η δ ε : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (htilt : deriv kacPressure s=a)
    (hJ : a*s-kacPressure s < 1) (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+a/m)+δ ≤ ε/8) (hεp : 3*ε*(p:ℝ) ≤ 1) :
    ∑' j, gaussianBlockMeasure (gaussianPowerBlockAuxSuccess p m a η j) = ⊤ := by
  let J := a*s-kacPressure s
  let C := 1+2*(1+(1-J)⁻¹)
  have hC : 0 < C := by
    unfold C
    have h := inv_nonneg.mpr (sub_nonneg.mpr hJ.le)
    linarith
  apply tsum_eq_top_of_eventual_harmonic_lower_bound (inv_pos.mpr hC)
  have hblock := (tendsto_gaussianPowerBlockSize_atTop hp).eventually
    (eventually_gaussianDegreeBlock_success_lower hm ha hs htilt hJ hη hδ hε hslack)
  filter_upwards [hblock] with j hj
  let K := gaussianPowerBlockSize p j
  let q := j+1
  let n : ℤ := (gaussianPowerBlockStart p j:ℤ)+(K:ℤ)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hcand (i : Fin K) : n+(i.val:ℤ)=(gaussianPowerBlockCandidate p j i:ℤ) := by
    simp [n,gaussianPowerBlockCandidate,K]
  have h := hj n
  simp only [hcand] at h
  change (K:ℝ)^(-(3*ε))/C ≤ gaussianBilateralMeasure.real (gaussianPowerBlockSuccess p m a η j) at h
  have ht : (q:ℝ)^(-1:ℝ) ≤ (K:ℝ)^(-(3*ε)) := by
    change _ ≤ (((q^p:ℕ):ℝ))^(-(3*ε))
    rw [Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    linarith only [hεp]
  have hscale : C⁻¹/((j:ℝ)+1) ≤ (K:ℝ)^(-(3*ε))/C := by
    have hh := div_le_div_of_nonneg_right ht hC.le
    rw [Real.rpow_neg_one] at hh
    simpa only [q,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_comm C⁻¹] using hh
  have hprob : gaussianBlockMeasure.real (gaussianPowerBlockAuxSuccess p m a η j) =
      gaussianBilateralMeasure.real (gaussianPowerBlockSuccess p m a η j) :=
    (gaussianPowerBlockCoefficients_preserving p j).measureReal_preimage
      (measurableSet_gaussianPowerBlockSuccess p m a η j).nullMeasurableSet
  rw [←ofReal_measureReal (measure_ne_top gaussianBlockMeasure _),hprob]
  exact ENNReal.ofReal_le_ofReal (hscale.trans h)

def gaussianPowerBlockMismatch (p j : ℕ) : Set GaussianBlockSample :=
  ⋃ i : Fin (gaussianPowerBlockSize p j), {ω |
    gaussianDegreeCenteredZeroCount (gaussianPowerBlockCandidate p j i:ℤ)
        (gaussianBlockWindow (gaussianPowerBlockSize p j)) (gaussianBlockOriginal ω) ≠
      gaussianDegreeCenteredZeroCount (gaussianPowerBlockCandidate p j i:ℤ)
        (gaussianBlockWindow (gaussianPowerBlockSize p j)) (gaussianPowerBlockCoefficients p j ω)}

theorem summable_gaussianPowerBlockMismatch {p : ℕ} (hp : 0 < p) :
    Summable (fun j => gaussianBlockMeasure.real (gaussianPowerBlockMismatch p j)) := by
  obtain ⟨C,hC,hcomparison⟩ := exists_gaussianDegreeBlock_count_comparison_bound
  have hscale := tendsto_gaussianPowerBlockSize_atTop hp
  have hs : Summable (fun j : ℕ => (((j+1:ℕ):ℝ))^(-2:ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hscale.eventually (eventually_gaussianBlock_restart_error_le_power C hC 3),
    (tendsto_gaussianBlockWindow_atTop.comp hscale).eventually (eventually_gt_atTop 0)] with j herror hL
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  let K := gaussianPowerBlockSize p j
  let L := gaussianBlockWindow K
  change 0 < L at hL
  let x := Real.log (K:ℝ)
  let w := gaussianBlockMargin K
  let s (j : ℕ) : ℤ := gaussianPowerBlockStart p j
  let t (j : ℕ) : ℤ := gaussianPowerBlockEnd p j
  let A (i : Fin K) : Set GaussianBlockSample :=
    {ω | gaussianDegreeCenteredZeroCount (gaussianPowerBlockCandidate p j i:ℤ) L (gaussianBlockOriginal ω) ≠
      gaussianDegreeCenteredZeroCount (gaussianPowerBlockCandidate p j i:ℤ) L
        (gaussianPowerBlockCoefficients p j ω)}
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr (gaussianPowerBlockSize_pos p j)
  have hLx : L ≤ x := sub_le_self _ (Real.sqrt_nonneg _)
  have hA (i : Fin K) : gaussianBlockMeasure.real (A i) ≤ Real.exp (-3*x) := by
    let h := K+i.val
    have hi : s j+(h:ℤ)=(gaussianPowerBlockCandidate p j i:ℤ) := by
      unfold h s gaussianPowerBlockCandidate K
      push_cast
      ring
    have hvalid : s j+(h:ℤ) ≤ t j := by
      rw [hi]
      change (gaussianPowerBlockCandidate p j i:ℤ) ≤ (gaussianPowerBlockEnd p j:ℤ)
      exact_mod_cast gaussianPowerBlockCandidate_le_end p j i
    have hab : -(L/2) < L/2 := by linarith
    have hb := hcomparison s t j h hvalid hab (L/2) (fun _ hx => abs_le.mpr hx)
    rw [hi] at hb
    have hEq : gaussianBlockMeasure.real (A i) ≤ C*(1+L^2)*Real.exp (-(h:ℝ)*Real.exp (-L)/3) := by
      have hlen : L/2- -(L/2)=L := by ring
      rw [hlen,show -2*(L/2)= -L by ring] at hb
      apply le_trans _ hb
      apply measureReal_mono _ (measure_ne_top gaussianBlockMeasure _)
      intro ω hω hEq
      apply hω
      exact congrArg (Nat.cast : ℕ → ℝ) hEq
    have hhe : Real.exp w ≤ (h:ℝ)*Real.exp (-L) := by
      have hle : (K:ℝ) ≤ h := by exact_mod_cast (show K ≤ h by unfold h; omega)
      have hh := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-L)).le
      have hLw : -L=w-Real.log (K:ℝ) := by unfold L gaussianBlockWindow w; ring
      rw [hLw,Real.exp_sub,Real.exp_log hK] at hh
      have he : (K:ℝ)*(Real.exp w/(K:ℝ))=Real.exp w := by field_simp [hK.ne']
      rw [hLw,Real.exp_sub,Real.exp_log hK]
      rwa [he] at hh
    have hsq := pow_le_pow_left₀ hL.le hLx 2
    have herr : C*(1+L^2)*Real.exp (-(h:ℝ)*Real.exp (-L)/3) ≤
        C*(1+x^2)*Real.exp (-Real.exp w/3) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC)
      · exact Real.exp_le_exp.mpr (by linarith only [hhe])
      · exact (Real.exp_pos _).le
      · positivity
    exact hEq.trans (herr.trans herror)
  change gaussianBlockMeasure.real (⋃ i, A i) ≤ _
  calc
    _ ≤ ∑ i, gaussianBlockMeasure.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _ : Fin K, Real.exp (-3*x) := Finset.sum_le_sum (fun i _ => hA i)
    _ = (K:ℝ)^(-2:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.rpow_def_of_pos hK]
      conv_lhs => rw [←Real.exp_log hK,←Real.exp_add]
      congr 1
      dsimp only [x]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast gaussianPowerBlockSize_ge hp j) (by norm_num)

end KacLimitSet2611
