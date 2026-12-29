import KacLimitSet2611.GaussianCoefficientSpace
import KacLimitSet2611.ChernoffUpper

/-! The paper's moment assumption and the common coefficient product law. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

def HasAbsoluteExponentialMoment (ν : Measure ℝ) : Prop :=
  ∃ α > (0 : ℝ), Integrable (fun x : ℝ => Real.exp (α*|x|)) ν

noncomputable def iidCoefficientMeasure (ν : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance iidCoefficientMeasure_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (iidCoefficientMeasure ν) := by
  unfold iidCoefficientMeasure
  infer_instance

theorem iidCoefficientMeasure_gaussian :
    iidCoefficientMeasure (gaussianReal 0 1) = gaussianCoefficientMeasure := rfl

theorem iidCoefficient_hasLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ℕ) :
    HasLaw (fun ξ : ℕ → ℝ => ξ j) ν (iidCoefficientMeasure ν) :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => ν) j⟩

theorem iidCoefficient_independent (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun (j : ℕ) (ξ : ℕ → ℝ) => ξ j) (iidCoefficientMeasure ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => (id : ℝ → ℝ))
    (fun _ => measurable_id)

theorem measurePreserving_iidCoefficientPaths {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ j, Measurable (ξ j)) (hindep : iIndepFun ξ μ)
    (hlaw : ∀ j, μ.map (ξ j) = ν) :
    MeasurePreserving (fun ω j => ξ j ω) μ (iidCoefficientMeasure ν) := by
  refine ⟨measurable_pi_lambda _ hξ, ?_⟩
  simpa only [iidCoefficientMeasure, hlaw] using
    (iIndepFun_iff_map_fun_eq_infinitePi_map hξ).mp hindep

theorem integrable_exp_mul_of_abs_exp {ν : Measure ℝ} {α s : ℝ}
    (h : Integrable (fun x : ℝ => Real.exp (α*|x|)) ν) (hs : |s| ≤ α) :
    Integrable (fun x : ℝ => Real.exp (s*x)) ν := by
  refine h.mono' (by fun_prop) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self (s*x)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))

theorem integrable_abs_pow_of_abs_exp {ν : Measure ℝ} {α : ℝ} (hα : 0 < α)
    (h : Integrable (fun x : ℝ => Real.exp (α*|x|)) ν) (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k) ν := by
  refine (h.const_mul ((k.factorial:ℝ)/α^k)).mono' (by fun_prop) (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  have hk : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hb := Real.pow_div_factorial_le_exp (α*|x|) (mul_nonneg hα.le (abs_nonneg x)) k
  rw [mul_pow,div_le_iff₀ hk] at hb
  calc
    |x|^k = (α^k*|x|^k)/α^k := by field_simp [hα.ne']
    _ ≤ (Real.exp (α*|x|))*(k.factorial:ℝ)/α^k :=
      div_le_div_of_nonneg_right hb (pow_nonneg hα.le _)
    _ = _ := by ring

theorem hasAbsoluteExponentialMoment_integrable_pow {ν : Measure ℝ}
    (h : HasAbsoluteExponentialMoment ν) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) ν := by
  obtain ⟨α,hα,h⟩ := h
  apply (integrable_abs_pow_of_abs_exp hα h k).mono' (by fun_prop)
  exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_pow])

theorem measureReal_abs_gt_le_of_abs_exp {ν : Measure ℝ} [IsProbabilityMeasure ν] {α : ℝ}
    (hα : 0 < α) (h : Integrable (fun x : ℝ => Real.exp (α*|x|)) ν) (A : ℝ) :
    ν.real {x | A < |x|} ≤ (∫ x, Real.exp (α*|x|) ∂ν)*Real.exp (-α*A) := by
  let f (x : ℝ) := Real.exp (α*|x|)
  have hsub : {x : ℝ | A < |x|} ⊆ {x | Real.exp (α*A) ≤ f x} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hα.le)
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => (Real.exp_pos (α*|x|)).le))
    h (Real.exp (α*A))
  have hdiv : ν.real {x | Real.exp (α*A) ≤ f x} ≤ (∫ x, f x ∂ν)/Real.exp (α*A) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact hb
  exact (measureReal_mono hsub).trans (hdiv.trans_eq (by rw [neg_mul,Real.exp_neg,div_eq_mul_inv]))

theorem ae_iidCoefficient_log_envelope {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : HasAbsoluteExponentialMoment ν) :
    ∃ A > (0:ℝ), ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      ∀ j ≤ n, |ξ j| ≤ A*Real.log ((n:ℝ)+1) := by
  obtain ⟨α,hα,h⟩ := h
  let A := 4/α
  let C := ∫ x, Real.exp (α*|x|) ∂ν
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 ≤ C := integral_nonneg (fun x => (Real.exp_pos _).le)
  refine ⟨A,hA,?_⟩
  let E (n : ℕ) := ⋃ j : Fin (n+1), {ξ : ℕ → ℝ | A*Real.log ((n:ℝ)+1) < |ξ j|}
  have hs : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have hz := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using hz
  have hsum : Summable (fun n => (iidCoefficientMeasure ν).real (E n)) := by
    apply (hs.mul_left C).of_nonneg_of_le (fun _ => measureReal_nonneg)
    intro n
    let N := (n:ℝ)+1
    have hN : 0 < N := by unfold N; positivity
    have hN₁ : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he : Real.exp (-α*(A*Real.log N))=(N^4)⁻¹ := by
      rw [show -α*(A*Real.log N)= -(((4:ℕ):ℝ)*Real.log N) by unfold A; field_simp [hα.ne']; ring,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log hN]
    have hb (j : Fin (n+1)) :
        (iidCoefficientMeasure ν).real {ξ | A*Real.log N < |ξ j|} ≤ C*(N^4)⁻¹ := by
      have hj := iidCoefficient_hasLaw ν j.val
      have hm : MeasurableSet {x : ℝ | A*Real.log N < |x|} :=
        measurableSet_lt measurable_const measurable_id.abs
      change (iidCoefficientMeasure ν).real ((fun ξ : ℕ → ℝ => ξ j.val) ⁻¹'
        {x | A*Real.log N < |x|}) ≤ _
      rw [measureReal_def,←Measure.map_apply_of_aemeasurable hj.aemeasurable hm,hj.map_eq,←measureReal_def]
      exact (measureReal_abs_gt_le_of_abs_exp hα h _).trans_eq (by rw [he])
    calc
      _ ≤ ∑ _ : Fin (n+1), C*(N^4)⁻¹ :=
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun j _ => hb j))
      _ = C*(N^3)⁻¹ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        change N*(C*(N^4)⁻¹) = _
        field_simp [hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))) hC
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ξ hξ
  filter_upwards [hξ] with n hn
  intro j hj
  apply le_of_not_gt
  intro hbad
  exact hn (mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,hbad⟩)

end KacLimitSet2611
