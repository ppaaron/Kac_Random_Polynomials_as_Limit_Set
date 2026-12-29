import KacLimitSet2611.GaussianFinitePrefixBound
import KacLimitSet2611.KacCoupledEndpointCount

/-! Short prefixes of the Gaussian comparison rows are controlled on
their square-root length scale, uniformly over all degrees. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace KacLimitSet2611

private theorem gaussian_normalized_prefix_abs_tail (k : ℕ) (A : ℝ) :
    gaussianCoefficientMeasure.real {ξ | A < |gaussianNormalizedPrefix k k ξ|} ≤
      2*Real.exp (1/2-A) := by
  let X := gaussianNormalizedPrefix k k
  let v : ℝ≥0 := ⟨∑ j : Fin k, (((Real.sqrt ((k:ℝ)+1))⁻¹)^2), Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  have hl : gaussianCoefficientMeasure.map X=gaussianReal 0 v :=
    gaussianFiniteForm_map_eq_gaussianReal (fun _ : Fin k => (Real.sqrt ((k:ℝ)+1))⁻¹)
  have hv : (v:ℝ)≤1 := by
    change (∑ _ : Fin k, (((Real.sqrt ((k:ℝ)+1))⁻¹)^2))≤1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,
      Real.sq_sqrt (by positivity),←div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hm : Measurable X := measurable_gaussianFiniteForm _
  have hi (t : ℝ) : Integrable (fun ξ => Real.exp (t*X ξ)) gaussianCoefficientMeasure := by
    rw [show (fun ξ => Real.exp (t*X ξ)) = ((fun x : ℝ => Real.exp (t*x)) ∘ X) from rfl,
      ←integrable_map_measure ((by fun_prop : Continuous (fun x : ℝ => Real.exp (t*x))).aestronglyMeasurable)
      hm.aemeasurable,hl]
    exact integrable_exp_mul_gaussianReal t
  have hg (t : ℝ) : cgf X gaussianCoefficientMeasure t=(v:ℝ)*t^2/2 := by
    simpa using cgf_gaussianReal hl t
  have h₁ : gaussianCoefficientMeasure.real {ξ | A ≤ X ξ} ≤ Real.exp (1/2-A) := by
    refine (measure_ge_le_exp_cgf A (by norm_num : (0:ℝ)≤1) (hi 1)).trans ?_
    rw [Real.exp_le_exp,hg]
    linarith only [hv]
  have h₂ : gaussianCoefficientMeasure.real {ξ | X ξ ≤ -A} ≤ Real.exp (1/2-A) := by
    refine (measure_le_le_exp_cgf (-A) (by norm_num : (-1:ℝ)≤0) (hi (-1))).trans ?_
    rw [Real.exp_le_exp,hg]
    linarith only [hv]
  have hs : {ξ | A < |X ξ|} ⊆ {ξ | A ≤ X ξ} ∪ {ξ | X ξ ≤ -A} := by
    intro ξ h
    change A < |X ξ| at h
    rcases lt_abs.mp h with h | h
    · exact Or.inl h.le
    · exact Or.inr (by change X ξ ≤ -A; linarith only [h])
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (by linarith only [h₁,h₂]))

def gaussianSquareRootPrefixBad (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ k : Fin (n+2), {ξ | 6*Real.log ((n:ℝ)+1) < |gaussianNormalizedPrefix k.val k.val ξ|}

theorem measurableSet_gaussianSquareRootPrefixBad (n : ℕ) :
    MeasurableSet (gaussianSquareRootPrefixBad n) :=
  MeasurableSet.iUnion (fun _ => measurableSet_lt measurable_const (measurable_gaussianFiniteForm _).abs)

theorem summable_gaussianSquareRootPrefixBad :
    Summable (fun n => gaussianCoefficientMeasure.real (gaussianSquareRootPrefixBad n)) := by
  let C := 4*Real.exp (1/2)
  have hs : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using h
  apply (hs.mul_left C).of_nonneg_of_le (fun _ => measureReal_nonneg)
  intro n
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have he : Real.exp (1/2-6*Real.log N)=Real.exp (1/2)*(N^6)⁻¹ := by
    rw [Real.exp_sub,show (6:ℝ)*Real.log N=((6:ℕ):ℝ)*Real.log N by rfl,
      Real.exp_nat_mul,Real.exp_log hN,div_eq_mul_inv]
  calc
    _ ≤ ∑ _ : Fin (n+2), 2*Real.exp (1/2-6*Real.log N) :=
      (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum (fun k _ => gaussian_normalized_prefix_abs_tail k.val (6*Real.log N)))
    _ = ((n:ℝ)+2)*(2*Real.exp (1/2)*(N^6)⁻¹) := by
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
        Nat.cast_ofNat,mul_assoc]
    _ ≤ (2*N)*(2*Real.exp (1/2)*(N^6)⁻¹) :=
      mul_le_mul_of_nonneg_right (by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    _ = C*(N^5)⁻¹ := by unfold C; field_simp [hN.ne']; ring
    _ ≤ C*(N^2)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))) (by unfold C; positivity)

theorem ae_gaussian_row_squareRoot_prefix_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (g : ℕ → Ω → ℕ → ℝ)
    (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n+1,
      |∑ j ∈ Finset.range k, g n ω j| ≤ (6*Real.log ((n:ℝ)+1))*Real.sqrt ((k:ℝ)+1) := by
  have h (n : ℕ) : μ.real (g n ⁻¹' gaussianSquareRootPrefixBad n) =
      gaussianCoefficientMeasure.real (gaussianSquareRootPrefixBad n) :=
    (hg n).measureReal_preimage (measurableSet_gaussianSquareRootPrefixBad n).nullMeasurableSet
  have hs : Summable (fun n => μ.real (g n ⁻¹' gaussianSquareRootPrefixBad n)) := by
    simpa only [h] using summable_gaussianSquareRootPrefixBad
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with ω hw
  filter_upwards [hw] with n hn k hk
  have hk' : k < n+2 := by omega
  have hle : |gaussianNormalizedPrefix k k (g n ω)| ≤ 6*Real.log ((n:ℝ)+1) :=
    not_lt.mp (fun hh => hn (mem_iUnion.mpr ⟨⟨k,hk'⟩,hh⟩))
  rw [gaussianNormalizedPrefix_eq,←Finset.sum_div,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hle

end KacLimitSet2611

