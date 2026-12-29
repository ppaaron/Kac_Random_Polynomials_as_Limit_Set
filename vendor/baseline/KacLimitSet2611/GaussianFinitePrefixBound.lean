import KacLimitSet2611.GaussianFiniteForm
import KacLimitSet2611.ChernoffUpper

/-! A summable bound for the maximum of the normalized coefficient
partial sums through a single degree. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal

namespace KacLimitSet2611

private theorem gaussianFiniteForm_abs_tail {N : ℕ} (a : Fin N → ℝ)
    (ha : (∑ j, (a j)^2) ≤ 1) (A : ℝ) :
    gaussianCoefficientMeasure.real {ξ | A < |gaussianFiniteForm a ξ|} ≤
      2*Real.exp (1/2-A) := by
  let X := gaussianFiniteForm a
  let v : ℝ≥0 := ⟨∑ j, (a j)^2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  have hlaw : gaussianCoefficientMeasure.map X=gaussianReal 0 v := gaussianFiniteForm_map_eq_gaussianReal a
  have hi (t : ℝ) : Integrable (fun ξ => Real.exp (t*X ξ)) gaussianCoefficientMeasure := by
    change Integrable ((fun x : ℝ => Real.exp (t*x)) ∘ X) _
    rw [←integrable_map_measure
      (show AEStronglyMeasurable (fun x : ℝ => Real.exp (t*x)) (gaussianCoefficientMeasure.map X)
        from (by fun_prop : Continuous (fun x : ℝ => Real.exp (t*x))).aestronglyMeasurable)
      (measurable_gaussianFiniteForm a).aemeasurable,hlaw]
    exact integrable_exp_mul_gaussianReal t
  have hcgf (t : ℝ) : cgf X gaussianCoefficientMeasure t = (v:ℝ)*t^2/2 := by
    simpa using cgf_gaussianReal hlaw t
  have hup : gaussianCoefficientMeasure.real {ξ | A ≤ X ξ} ≤ Real.exp (1/2-A) := by
    apply (measure_ge_le_exp_cgf A (by norm_num : (0:ℝ)≤1) (hi 1)).trans
    rw [Real.exp_le_exp,hcgf]
    change -1*A+(∑ j, (a j)^2)*1^2/2 ≤ 1/2-A
    linarith only [ha]
  have hlo : gaussianCoefficientMeasure.real {ξ | X ξ ≤ -A} ≤ Real.exp (1/2-A) := by
    apply (measure_le_le_exp_cgf (-A) (by norm_num : (-1:ℝ)≤0) (hi (-1))).trans
    rw [Real.exp_le_exp,hcgf]
    change -(-1)*(-A)+(∑ j, (a j)^2)*(-1)^2/2 ≤ 1/2-A
    linarith only [ha]
  have hset : {ξ | A < |X ξ|} ⊆ {ξ | A ≤ X ξ} ∪ {ξ | X ξ ≤ -A} := by
    intro ξ hξ
    change A < |X ξ| at hξ
    rcases lt_abs.mp hξ with hp | hn
    · exact Or.inl hp.le
    · exact Or.inr (by change X ξ ≤ -A; linarith only [hn])
  exact (measureReal_mono hset).trans ((measureReal_union_le _ _).trans (by linarith only [hup,hlo]))

noncomputable def gaussianNormalizedPrefix (n k : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  gaussianFiniteForm (fun _ : Fin k => (Real.sqrt ((n:ℝ)+1))⁻¹) ξ

theorem gaussianNormalizedPrefix_eq (n k : ℕ) (ξ : ℕ → ℝ) :
    gaussianNormalizedPrefix n k ξ =
      ∑ j ∈ Finset.range k, ξ j/Real.sqrt ((n:ℝ)+1) := by
  unfold gaussianNormalizedPrefix gaussianFiniteForm
  rw [←Fin.sum_univ_eq_sum_range _ k]
  simp only [div_eq_mul_inv,mul_comm]

def gaussianFinitePrefixBad (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ k : Fin (n+2), {ξ | 6*Real.log ((n:ℝ)+1) < |gaussianNormalizedPrefix n k ξ|}

theorem measurableSet_gaussianFinitePrefixBad (n : ℕ) : MeasurableSet (gaussianFinitePrefixBad n) :=
  MeasurableSet.iUnion (fun k => measurableSet_lt measurable_const
    (measurable_gaussianFiniteForm (fun _ : Fin k.val => (Real.sqrt ((n:ℝ)+1))⁻¹)).abs)

theorem summable_gaussianFinitePrefixBad :
    Summable (fun n => gaussianCoefficientMeasure.real (gaussianFinitePrefixBad n)) := by
  let C := 4*Real.exp (1/2)
  have hsum : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using h
  apply (hsum.mul_left C).of_nonneg_of_le (fun _ => measureReal_nonneg)
  intro n
  let N := (n:ℝ)+1
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have htail (k : Fin (n+2)) :
      gaussianCoefficientMeasure.real {ξ | 6*Real.log N < |gaussianNormalizedPrefix n k ξ|} ≤
        2*Real.exp (1/2-6*Real.log N) := by
    apply gaussianFiniteForm_abs_tail
    have hk : (k.val:ℝ) ≤ N := by
      have h : k.val ≤ n+1 := Nat.le_of_lt_succ k.isLt
      unfold N
      exact_mod_cast h
    have hN' : 0 ≤ (n:ℝ)+1 := hN.le
    simp only [inv_pow,Real.sq_sqrt hN',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←div_eq_mul_inv]
    exact (div_le_one hN).mpr hk
  have he : Real.exp (1/2-6*Real.log N)=Real.exp (1/2)*(N^6)⁻¹ := by
    rw [Real.exp_sub,show (6:ℝ)*Real.log N=((6:ℕ):ℝ)*Real.log N by rfl,
      Real.exp_nat_mul,Real.exp_log hN,div_eq_mul_inv]
  calc
    _ ≤ ∑ _ : Fin (n+2), 2*Real.exp (1/2-6*Real.log N) :=
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun k _ => htail k))
    _ = ((n:ℝ)+2)*(2*Real.exp (1/2)*(N^6)⁻¹) := by simp only
      [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc]
    _ ≤ (2*N)*(2*Real.exp (1/2)*(N^6)⁻¹) := mul_le_mul_of_nonneg_right
      (by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    _ = C*(N^5)⁻¹ := by unfold C; field_simp [hN.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))) (by unfold C; positivity)

end KacLimitSet2611
