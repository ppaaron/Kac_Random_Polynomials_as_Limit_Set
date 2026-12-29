import KacLimitSet2611.ComplexGridFredholm
import KacLimitSet2611.GaussianGridEigenvalues
import KacLimitSet2611.ComplexMatrixSpectral

/-! The complex grid pencil has a uniform spectral gap on bounded
subsets of a half plane. Its determinant limit does not vanish there. -/
open Matrix Filter
open scoped Matrix BigOperators Topology

namespace KacLimitSet2611

private noncomputable def gridSpectralError (L : ℝ) (m : ℕ) : ℝ :=
  L*gaussianGridStep 0 L m/Real.pi

private theorem gridSpectralError_nonneg {L : ℝ} (hL : 0 < L) (m : ℕ) :
    0 ≤ gridSpectralError L m := by
  unfold gridSpectralError
  exact div_nonneg (mul_nonneg hL.le (gaussianGridStep_pos hL m).le) Real.pi_pos.le

private theorem gridSpectralError_times_cells (L : ℝ) (m : ℕ) :
    gridSpectralError L m*((m:ℝ)+1) = L^2/Real.pi := by
  unfold gridSpectralError
  rw [show L*gaussianGridStep 0 L m/Real.pi*((m:ℝ)+1) =
    L*(gaussianGridStep 0 L m*((m:ℝ)+1))/Real.pi by ring,gaussianGridStep_mul_cells]
  ring

private theorem eventually_small_gridSpectralError {L : ℝ} (M : ℝ) :
    ∀ᶠ m in atTop, M*gridSpectralError L m ≤ 1/4 := by
  have h := ((((tendsto_gaussianGridStep 0 L).const_mul L).div_const Real.pi).const_mul M)
  have ht : Tendsto (fun m => M*gridSpectralError L m) atTop (𝓝 (0:ℝ)) := by
    simpa only [gridSpectralError,mul_zero,zero_div] using h
  exact ((tendsto_order.mp ht).2 _ (by norm_num : (0:ℝ)<1/4)).mono (fun _ hx => hx.le)

private theorem scalar_factor_re_lower {L : ℝ} (hL : 0 < L) (m : ℕ)
    (q : ℂ) (hq : -(1/4:ℝ) < q.re) (i : Fin (m+1)) :
    1-(max (gaussianGridEigenvalue L m i) 0/4+‖q‖*gridSpectralError L m) ≤
      (1+q*(gaussianGridEigenvalue L m i:ℂ)).re := by
  let eigen := gaussianGridEigenvalue L m i
  let γ := gridSpectralError L m
  have hlo : -γ ≤ eigen := (gaussianGrid_eigenvalues_bounds hL m i).1
  have hn : 0 ≤ ‖q‖*γ := mul_nonneg (norm_nonneg _) (gridSpectralError_nonneg hL m)
  change 1-(max eigen 0/4+‖q‖*γ) ≤ (1+q*(eigen:ℂ)).re
  simp only [Complex.add_re,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  by_cases h : 0 ≤ eigen
  · rw [max_eq_left h]
    have hq' := mul_le_mul_of_nonneg_right hq.le h
    linarith
  · have hu : ‖q‖*eigen ≤ q.re*eigen := mul_le_mul_of_nonpos_right (Complex.re_le_norm _) (le_of_not_ge h)
    have hv := mul_le_mul_of_nonneg_left hlo (norm_nonneg q)
    rw [max_eq_right (le_of_not_ge h)]
    linarith

theorem eventually_gaussianGrid_complex_spectral_gap {L : ℝ} (hL : 0 < L) (M : ℝ) :
    ∀ᶠ m in atTop, ∀ q : ℂ, -(1/4:ℝ) < q.re → ‖q‖ ≤ M →
      ∀ i : Fin (m+1), (1/2:ℝ) ≤ ‖1+q*(gaussianGridEigenvalue L m i:ℂ)‖ := by
  filter_upwards [eventually_small_gridSpectralError (L := L) M] with m hm q hq hv i
  have hp : max (gaussianGridEigenvalue L m i) 0 ≤ 1 :=
    max_le (gaussianGrid_eigenvalues_bounds hL m i).2 zero_le_one
  have hx := (mul_le_mul_of_nonneg_right hv (gridSpectralError_nonneg hL m)).trans hm
  refine le_trans ?_ ((scalar_factor_re_lower hL m q hq i).trans (Complex.re_le_norm _))
  linarith

private theorem exp_neg_twice_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h₁ : 1 ≤ (1-x)*(2*x+1) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
  exact h₁.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))

theorem complexWhFredholmKernelSeries_ne_zero {L : ℝ} (hL : 0 < L)
    {q : ℂ} (hq : -(1/4:ℝ) < q.re) : complexWhFredholmKernelSeries L q ≠ 0 := by
  let B := (L/Real.pi + L^2/Real.pi)/4 + ‖q‖*(L^2/Real.pi)
  have hdet : ∀ᶠ m in atTop, Real.exp (-(2*B)) ≤ ‖complexGridScalarDet L m q‖ := by
    filter_upwards [eventually_small_gridSpectralError (L := L) ‖q‖] with m hm
    let eigen := gaussianGridEigenvalue L m
    let γ := gridSpectralError L m
    let β (i : Fin (m+1)) := max (eigen i) 0/4+‖q‖*γ
    have hb (i : Fin (m+1)) : 0 ≤ β i ∧ β i ≤ 1/2 := by
      have h₁ : 0 ≤ max (eigen i) 0 := le_max_right _ _
      have h₂ : max (eigen i) 0 ≤ 1 :=
        max_le (gaussianGrid_eigenvalues_bounds hL m i).2 zero_le_one
      have hγ : 0 ≤ ‖q‖*γ := mul_nonneg (norm_nonneg _) (gridSpectralError_nonneg hL m)
      dsimp only [β]
      constructor <;> linarith
    have hsum : (∑ i : Fin (m+1), β i) ≤ B := by
      have hmax (i : Fin (m+1)) : max (eigen i) 0 ≤ eigen i+γ := by
        have hlo : -γ ≤ eigen i := (gaussianGrid_eigenvalues_bounds hL m i).1
        have hγ : 0 ≤ γ := gridSpectralError_nonneg hL m
        exact max_le (by linarith) (by linarith)
      have ht : (∑ i : Fin (m+1), eigen i) ≤ L/Real.pi := by
        have h := (gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m).trace_eq_sum_eigenvalues
        change _ = (∑ i : Fin (m+1), eigen i) at h
        rw [← h]
        exact gaussianGrid_trace_le hL m
      have he := gridSpectralError_times_cells L m
      have hh : (∑ i : Fin (m+1), max (eigen i) 0) ≤ L/Real.pi+L^2/Real.pi := by
        have ha := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1)))) (fun i _ => hmax i)
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ha
        have hd : ((m:ℝ)+1)*γ = L^2/Real.pi := by simpa only [mul_comm] using he
        linarith
      simp only [β,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      change _ ≤ (L/Real.pi+L^2/Real.pi)/4+‖q‖*(L^2/Real.pi)
      rw [show ((m:ℝ)+1)*(‖q‖*γ) = ‖q‖*(γ*((m:ℝ)+1)) by ring,he]
      exact add_le_add (div_le_div_of_nonneg_right hh (by norm_num)) le_rfl
    rw [complexGridScalarDet,det_complex_real_matrix_one_add _
      (gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m),norm_prod]
    calc
      _ ≤ Real.exp (-(2*∑ i : Fin (m+1), β i)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = ∏ i : Fin (m+1), Real.exp (-(2*β i)) := by
        rw [Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum]
      _ ≤ _ := Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ =>
        (exp_neg_twice_le_one_sub (hb i).1 (hb i).2).trans
          ((scalar_factor_re_lower hL m q hq i).trans (Complex.re_le_norm _)))
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_complexGridScalarDet hL q).norm hdet
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

end KacLimitSet2611
