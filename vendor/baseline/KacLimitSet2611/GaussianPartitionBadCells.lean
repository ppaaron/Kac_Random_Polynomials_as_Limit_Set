import KacLimitSet2611.PartitionCandidateCells
import KacLimitSet2611.UnitGridSmallJet

/-! These measurable tests detect endpoints and near-double zeros. The
probabilities within one residue class are controlled by separated Gaussian
value and derivative vectors. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

def endpointCandidateSite (a b : ℝ) (i : Fin 2) : ℝ := if i.val=0 then a else b

def gaussianEndpointCellBad (a b δ : ℝ) : Set (ℕ → ℝ) :=
  {ω | ∃ i : Fin 2, |gaussianRegularProcess (endpointCandidateSite a b i) ω| ≤ δ}

def gaussianGridJetCellBad (a : ℝ) (m : ℕ) (δ : ℝ) : Set (ℕ → ℝ) :=
  {ω | ∃ i : Fin (m+2), |gaussianRegularProcess (unitGridPoint a m i) ω| ≤ 2*δ ∧
    |gaussianRegularDeriv (unitGridPoint a m i) ω| ≤ 2*δ}

theorem measurableSet_gaussianEndpointCellBad (a b δ : ℝ) :
    MeasurableSet (gaussianEndpointCellBad a b δ) := by
  have he : gaussianEndpointCellBad a b δ =
      ⋃ i : Fin 2, {ω | |gaussianRegularProcess (endpointCandidateSite a b i) ω| ≤ δ} := by
    ext ω
    simp only [gaussianEndpointCellBad,Set.mem_setOf_eq,Set.mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion (fun i => measurableSet_le
    (measurable_gaussianRegularProcess _).abs measurable_const)

theorem measurableSet_gaussianGridJetCellBad (a : ℝ) (m : ℕ) (δ : ℝ) :
    MeasurableSet (gaussianGridJetCellBad a m δ) := by
  have he : gaussianGridJetCellBad a m δ = ⋃ i : Fin (m+2),
      {ω | |gaussianRegularProcess (unitGridPoint a m i) ω| ≤ 2*δ} ∩
        {ω | |gaussianRegularDeriv (unitGridPoint a m i) ω| ≤ 2*δ} := by
    ext ω
    simp only [gaussianGridJetCellBad,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
  rw [he]
  exact MeasurableSet.iUnion (fun i => (measurableSet_le
    (measurable_gaussianRegularProcess _).abs measurable_const).inter
    (measurableSet_le (measurable_gaussianRegularDeriv _).abs measurable_const))

noncomputable def gaussianBadCellCovarianceFactor : ℝ := ((Real.tanh 1)⁻¹)^4

theorem one_le_gaussianBadCellCovarianceFactor : 1 ≤ gaussianBadCellCovarianceFactor := by
  have h₀ : 0 < Real.tanh 1 := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono (show (0:ℝ)<1 by norm_num)
  have h₁ : 1 ≤ (Real.tanh 1)⁻¹ := (one_le_inv₀ h₀).mpr (Real.tanh_lt_one _).le
  exact one_le_pow₀ h₁

def gaussianPartitionBadCellExcess (N : ℕ) (x : ℕ → ℝ) (m k : ℕ) (δ : ℝ) :
    Set (ℕ → ℝ) :=
  ⋃ c : Fin 32,
    {ω | k ≤ finiteCandidateCellCount (fun j =>
      let i := (cellPartitionIndex N c j).val
      gaussianEndpointCellBad (x i) (x (i+1)) δ) ω} ∪
    {ω | k ≤ finiteCandidateCellCount (fun j =>
      gaussianGridJetCellBad (x (cellPartitionIndex N c j).val) m δ) ω}

theorem measurableSet_gaussianPartitionBadCellExcess (N : ℕ) (x : ℕ → ℝ)
    (m k : ℕ) (δ : ℝ) :
    MeasurableSet (gaussianPartitionBadCellExcess N x m k δ) :=
  MeasurableSet.iUnion (fun _ =>
    (measurableSet_le measurable_const (measurable_finiteCandidateCellCount _
      (fun _ => measurableSet_gaussianEndpointCellBad _ _ _))).union
    (measurableSet_le measurable_const (measurable_finiteCandidateCellCount _
      (fun _ => measurableSet_gaussianGridJetCellBad _ _ _))))

theorem gaussianPartitionBadCellCount_le_of_notMem_excess {N : ℕ} {x : ℕ → ℝ}
    {m k : ℕ} {δ : ℝ} {ω : ℕ → ℝ}
    (h : ω∉gaussianPartitionBadCellExcess N x m k δ) :
    finiteCandidateCellCount (fun j : Fin N =>
      gaussianEndpointCellBad (x j.val) (x (j.val+1)) δ ∪
        gaussianGridJetCellBad (x j.val) m δ) ω ≤ 64*k := by
  refine (finiteCandidateCellCount_union_le _ _ _).trans ?_
  rw [finiteCandidateCellCount_eq_sum_partitionColor,
    finiteCandidateCellCount_eq_sum_partitionColor (E := fun j : Fin N =>
      gaussianGridJetCellBad (x j.val) m δ)]
  have hE (c : Fin 32) : finiteCandidateCellCount (fun j =>
      let i := (cellPartitionIndex N c j).val
      gaussianEndpointCellBad (x i) (x (i+1)) δ) ω ≤ k :=
    (lt_of_not_ge (fun hj => h (mem_iUnion.mpr ⟨c,Or.inl hj⟩))).le
  have hJ (c : Fin 32) : finiteCandidateCellCount (fun j =>
      gaussianGridJetCellBad (x (cellPartitionIndex N c j).val) m δ) ω ≤ k :=
    (lt_of_not_ge (fun hj => h (mem_iUnion.mpr ⟨c,Or.inr hj⟩))).le
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun c _ => hE c
  have hj := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun c _ => hJ c
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←add_mul,show (32:ℕ)+32=64 by decide] using add_le_add he hj

theorem gaussianPartitionBadCellExcess_measureReal_le {N m k : ℕ} {x : ℕ → ℝ} {δ R : ℝ}
    (hx : ∀ j : ℕ, 1/16 ≤ x (j+1)-x j ∧ x (j+1)-x j ≤ 1)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hV : ((N:ℝ)*2)*(2*δ) ≤ R)
    (hJ : ((N:ℝ)*(m+2))*(4*δ)^2 ≤ R) :
    gaussianCoefficientMeasure.real (gaussianPartitionBadCellExcess N x m k δ) ≤
      64*(R^k*gaussianBadCellCovarianceFactor^(k^2)) := by
  let D := gaussianBadCellCovarianceFactor
  let A := R^k*D^(k^2)
  let p := (Real.tanh 1)⁻¹
  have hp : 1 ≤ p := by
    apply (one_le_inv₀ _).mpr (Real.tanh_lt_one _).le
    simpa only [Real.tanh_zero] using real_tanh_strictMono (show (0:ℝ)<1 by norm_num)
  have hD : 0 ≤ D := zero_le_one.trans one_le_gaussianBadCellCovarianceFactor
  have hC : ((Real.tanh 1)^(k*k))⁻¹ ≤ D^(k^2) := by
    rw [←inv_pow,pow_two]
    change p^(k*k) ≤ (p^4)^(k*k)
    exact pow_le_pow_left₀ (zero_le_one.trans hp)
      (by simpa only [pow_one] using pow_le_pow_right₀ hp (show 1 ≤ (4:ℕ) by decide)) _
  have hC' : (((Real.tanh 1)^(k*k))^4)⁻¹ = D^(k^2) := by
    rw [←inv_pow,←inv_pow,pow_two]
    change (p^(k*k))^4=(p^4)^(k*k)
    rw [←pow_mul,←pow_mul,mul_comm (k*k) 4]
  have hbound (c : Fin 32) :
      gaussianCoefficientMeasure.real
        ({ω | k ≤ finiteCandidateCellCount (fun j =>
          let i := (cellPartitionIndex N c j).val
          gaussianEndpointCellBad (x i) (x (i+1)) δ) ω} ∪
        {ω | k ≤ finiteCandidateCellCount (fun j =>
          gaussianGridJetCellBad (x (cellPartitionIndex N c j).val) m δ) ω}) ≤ A+A := by
    let L := (cellPartitionClass N c).card
    let v := cellPartitionIndex N c
    let y (i : Fin L) := x (v i).val
    let z (i : Fin L) := x ((v i).val+1)
    have hL : (L:ℝ) ≤ N := by
      exact_mod_cast ((cellPartitionClass N c).card_le_univ.trans_eq (Fintype.card_fin N))
    have hsite (i : Fin L) (j : Fin 2) : endpointCandidateSite (y i) (z i) j∈Icc (y i) (y i+1) := by
      unfold endpointCandidateSite
      split
      · exact ⟨le_rfl,by linarith⟩
      · exact ⟨by dsimp [z,y]; linarith only [(hx (v i).val).1],
          by dsimp [z,y]; linarith only [(hx (v i).val).2]⟩
    have hv := gaussian_many_candidate_value_cells_measureReal_le (k := k)
      (fun i j => endpointCandidateSite (y i) (z i) j) (by norm_num : (0:ℝ)<1) hδ
      (fun i j hij s t => one_le_sub_of_partitionColor (fun j => (hx j).1)
        hij (hsite i s) (hsite j t))
    have hj := gaussian_many_candidate_jet_cells_measureReal_le (k := k)
      (fun i j => unitGridPoint (y i) m j) (by norm_num : (0:ℝ)<1) (show 0 ≤ 2*δ by positivity)
      (fun i j hij s t => one_le_sub_of_partitionColor (fun j => (hx j).1)
        hij (unitGridPoint_mem (y i) m s) (unitGridPoint_mem (y j) m t))
    refine (measureReal_union_le _ _).trans (add_le_add (hv.trans ?_) (hj.trans ?_))
    · have hh : ((L:ℝ)*2)*(2*δ) ≤ R := by nlinarith only [hV,mul_nonneg (sub_nonneg.mpr hL) hδ]
      calc
        _ = (((L:ℝ)*2)*(2*δ))^k*((Real.tanh 1)^(k*k))⁻¹ := by
          norm_num only [Nat.cast_ofNat]
          rw [mul_pow ((L:ℝ)*2) (2*δ)]
          ac_rfl
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hh _) hC
          (inv_nonneg.mpr (pow_nonneg ((inv_nonneg.mp (zero_le_one.trans hp)) : 0 ≤ Real.tanh 1) _)) (pow_nonneg hR _)
    · have hh : ((L:ℝ)*(m+2))*(4*δ)^2 ≤ R :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity))
          (sq_nonneg _)).trans hJ
      calc
        _ = (((L:ℝ)*(m+2))*(4*δ)^2)^k*D^(k^2) := by
          push_cast
          rw [hC',show (2:ℝ)*(2*δ)=4*δ by ring,mul_pow ((L:ℝ)*((m:ℝ)+2)),←pow_mul,two_mul]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (pow_nonneg hD _)
  unfold gaussianPartitionBadCellExcess
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 32,(A+A) := Finset.sum_le_sum (fun c _ => hbound c)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [A,D]; ring

end KacLimitSet2611
