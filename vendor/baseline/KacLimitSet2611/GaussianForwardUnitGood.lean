import KacLimitSet2611.GaussianPartitionBadCells
import KacLimitSet2611.GaussianArrayUnitDerivativeBound

/-! On one Gaussian path, all sufficiently late unit intervals are stable
at an exponentially decreasing tolerance. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

noncomputable def gaussianForwardTolerance (n : ℕ) : ℝ :=
  Real.exp (-(n:ℝ)/4)

private theorem single_cell_excess_eq {Ω : Type*} (E : Set Ω) :
    {ω | 1 ≤ finiteCandidateCellCount (fun _ : Fin 1 => E) ω}=E := by
  classical
  ext ω
  by_cases h : ω∈E
  · simp [finiteCandidateCellCount,h]
  · simp [finiteCandidateCellCount,h]

theorem gaussianEndpointCellBad_measureReal_le (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussianCoefficientMeasure.real (gaussianEndpointCellBad a b δ) ≤
      4*δ*gaussianBadCellCovarianceFactor := by
  have h := gaussian_many_candidate_value_cells_measureReal_le (N:=1) (k:=1)
    (fun _ j => endpointCandidateSite a b j) (show (0:ℝ)<1 by norm_num) hδ
    (fun i j h _ _ => (lt_irrefl _ (Subsingleton.elim j i ▸ h)).elim)
  change gaussianCoefficientMeasure.real {ω | 1 ≤ finiteCandidateCellCount
    (fun _ : Fin 1 => gaussianEndpointCellBad a b δ) ω} ≤ _ at h
  rw [single_cell_excess_eq] at h
  have hp₀ : 0 < Real.tanh 1 := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono (show (0:ℝ)<1 by norm_num)
  have hp : 1 ≤ (Real.tanh 1)⁻¹ := (one_le_inv₀ hp₀).mpr (Real.tanh_lt_one _).le
  have hD : (Real.tanh 1)⁻¹ ≤ gaussianBadCellCovarianceFactor := by
    simpa only [pow_one,gaussianBadCellCovarianceFactor] using
      pow_le_pow_right₀ hp (show 1 ≤ (4:ℕ) by decide)
  refine h.trans ?_
  norm_num
  have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*δ by positivity)
  linarith only [hh]

theorem gaussianGridJetCellBad_measureReal_le (a : ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussianCoefficientMeasure.real (gaussianGridJetCellBad a m δ) ≤
      ((m:ℝ)+2)*(4*δ)^2*gaussianBadCellCovarianceFactor := by
  have h := gaussian_many_candidate_jet_cells_measureReal_le (N:=1) (k:=1)
    (fun _ j => unitGridPoint a m j) (show (0:ℝ)<1 by norm_num) (show 0 ≤ 2*δ by positivity)
    (fun i j h _ _ => (lt_irrefl _ (Subsingleton.elim j i ▸ h)).elim)
  change gaussianCoefficientMeasure.real {ω | 1 ≤ finiteCandidateCellCount
    (fun _ : Fin 1 => gaussianGridJetCellBad a m δ) ω} ≤ _ at h
  rw [single_cell_excess_eq] at h
  refine h.trans_eq ?_
  simp only [Nat.cast_one, one_mul, pow_one,Nat.cast_add,Nat.cast_ofNat,←inv_pow,
    gaussianBadCellCovarianceFactor,show (2:ℝ)*(2*δ)=4*δ by ring]
  ring

theorem ae_gaussian_forward_unit_cells_good :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ᶠ n : ℕ in atTop,
      let f := fun t => gaussianRegularProcess t ω
      let δ := gaussianForwardTolerance n
      δ < |f (n:ℝ)| ∧ δ < |f ((n:ℝ)+1)| ∧
        ∀ t ∈ Icc (n:ℝ) ((n:ℝ)+1), |f t| ≤ δ → δ ≤ |deriv f t| := by
  let g (_ : ℕ) (ω : ℕ → ℝ) := ω
  let M (_ : ℕ) := 1
  let a (n : ℕ) (_ : Fin (M n)) : ℝ := n
  have hG (n : ℕ) : MeasurePreserving (g n) gaussianCoefficientMeasure gaussianCoefficientMeasure :=
    MeasurePreserving.id _
  have hM : ∀ᶠ n : ℕ in atTop, M n ≤ n+1 :=
    Eventually.of_forall (fun n => Nat.succ_le_succ (Nat.zero_le n))
  obtain ⟨B,hB,hder⟩ := exists_ae_gaussian_row_unit_derivative_bound g hG M a hM
  let m (n : ℕ) := ⌈B*((n:ℝ)+1)/gaussianForwardTolerance n⌉₊
  let E (n : ℕ) (_ : Fin (M n)) := gaussianEndpointCellBad (n:ℝ) ((n:ℝ)+1)
      (gaussianForwardTolerance n) ∪ gaussianGridJetCellBad (n:ℝ) (m n) (gaussianForwardTolerance n)
  let D := gaussianBadCellCovarianceFactor
  let A := (4+16*(B+3))*D
  let H := (4:ℝ)^4*(Nat.factorial 4)*Real.exp (1/4)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (zero_le_one.trans one_le_gaussianBadCellCovarianceFactor)
  have hH : 0 ≤ H := by unfold H; positivity
  have ht : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (E n j) ≤
      (A*H)*((((n:ℝ)+1)^3)⁻¹) := Eventually.of_forall fun n _ => by
    let N := (n:ℝ)+1
    let δ := gaussianForwardTolerance n
    have hN₁ : 1 ≤ N := by unfold N; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hN : 0 < N := zero_lt_one.trans_le hN₁
    have hd : 0 < δ := Real.exp_pos _
    have hd1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
      change -(n:ℝ)/4 ≤ 0
      linarith only [Nat.cast_nonneg (α:=ℝ) n])
    have hm : (m n:ℝ)+2 ≤ (B+3)*N/δ := by
      have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hB.le hN.le) hd.le)
      change (m n:ℝ) < B*N/δ+1 at h
      have h' := (lt_div_iff₀' hd).mp (show (m n:ℝ)-1 < B*N/δ by linarith only [h])
      apply (le_div_iff₀ hd).mpr
      nlinarith only [h',hd1,hN₁]
    have hp : N^4*δ ≤ H := by
      have h := Real.pow_div_factorial_le_exp (N/4) (by positivity) 4
      have hh := (div_le_iff₀ (show 0 < (Nat.factorial 4:ℝ) by positivity)).mp h
      have hx : Real.exp (N/4)*δ=Real.exp (1/4) := by
        unfold δ gaussianForwardTolerance N
        rw [←Real.exp_add,show ((n:ℝ)+1)/4 + -(n:ℝ)/4=1/4 by ring]
      have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ 4^4*δ from by positivity)
      have h₁ : (N/4)^4*(4^4*δ)=N^4*δ := by ring
      have h₂ : Real.exp (N/4)*(Nat.factorial 4)*(4^4*δ)=H := by
        unfold H
        rw [←hx]
        ring
      rwa [h₁,h₂] at he
    have hp' : N*δ ≤ H*(N^3)⁻¹ := by
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos hN _)).mpr
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hp
    have hD : 0 ≤ D := zero_le_one.trans one_le_gaussianBadCellCovarianceFactor
    refine (measureReal_union_le _ _).trans
      ((add_le_add (gaussianEndpointCellBad_measureReal_le _ _ hd.le)
        (gaussianGridJetCellBad_measureReal_le _ _ hd.le)).trans ?_)
    change 4*δ*D+((m n:ℝ)+2)*(4*δ)^2*D ≤ (A*H)*(N^3)⁻¹
    calc
      _ ≤ 4*(N*δ)*D+((B+3)*N/δ)*(4*δ)^2*D := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hd.le hN₁) (by norm_num)) hD
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hD
      _ = A*(N*δ) := by unfold A; field_simp [hd.ne']; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp' hA).trans_eq (by ring)
  have he' := ae_gaussian_rows_avoid_small_cells g hG M hM E (fun n _ =>
    (measurableSet_gaussianEndpointCellBad _ _ _).union (measurableSet_gaussianGridJetCellBad _ _ _))
    (mul_nonneg hA hH) ht
  filter_upwards [he',hder] with ω hω hderω
  filter_upwards [hω,hderω] with n hn hDn
  dsimp only
  let f (t : ℝ) := gaussianRegularProcess t ω
  let N := (n:ℝ)+1
  let δ := gaussianForwardTolerance n
  have hd : 0 < δ := Real.exp_pos _
  have ha : ω∉E n 0 := hn 0
  have hf : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (gaussianRegularProcess_analytic ω t (mem_univ t)).contDiffAt
  have hmesh : B*N/((m n:ℝ)+1) ≤ δ := by
    have h : B*N/δ ≤ (m n:ℝ) := Nat.le_ceil _
    have hh := (div_le_iff₀ hd).mp h
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hh,hd]
  have hB' : 0 ≤ B*N := mul_nonneg hB.le (by unfold N; positivity)
  have hBd : B*Real.log N ≤ B*N := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by unfold N; positivity)).trans (sub_le_self _ zero_le_one)) hB.le
  have henv (t : ℝ) (ht : t∈Icc (n:ℝ) ((n:ℝ)+1)) :
      |deriv f t| ≤ B*N ∧ |deriv (deriv f) t| ≤ B*N :=
    ⟨((hDn 0 t ht).1).trans hBd,((hDn 0 t ht).2).trans hBd⟩
  refine ⟨lt_of_not_ge (fun h => ha (Or.inl ⟨0,?_⟩)),
    lt_of_not_ge (fun h => ha (Or.inl ⟨1,?_⟩)),?_⟩
  · simpa only [endpointCandidateSite,Fin.val_zero,if_true] using h
  · simpa [endpointCandidateSite] using h
  · intro t ht hv
    exact le_of_not_gt (fun hh => ha (Or.inr (exists_unitGridPoint_small_jet hf ht hB'
      hmesh henv hv hh.le)))

end KacLimitSet2611
