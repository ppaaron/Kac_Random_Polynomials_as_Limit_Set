import KacLimitSet2611.KacSignedReversalLaws
import KacLimitSet2611.FiniteWeightedExponentialBound
import KacLimitSet2611.GaussianSquareRootPrefix

/-! The original coefficients obey the same square-root prefix scale
used in the short-cell zero bound. -/
open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem exists_ae_signed_reverse_squareRoot_prefix
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) :
    ∃ C > (0:ℝ), ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop,
      ∀ k ≤ n+1, ∀ σ : ℝ, |σ|=1 →
        |∑ i∈range k,signedKacCoefficients σ (reverseKacCoefficients n ξ) i|≤
          C*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
  obtain ⟨A,hA,a,ha,hmgf⟩ := exists_coefficient_local_quadratic_mgf hExp hmean
  let C := 6/a
  let B := 2*Real.exp (A*a^2)
  let μ := iidCoefficientMeasure ν
  have hC : 0<C := by unfold C; positivity
  have hB : 0≤B := by unfold B; positivity
  refine ⟨C,hC,?_⟩
  have hRows (neg : Bool) : ∀ᵐ ξ ∂ μ, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1,
      |∑ i∈range k,signedExtendedKacRow n neg ξ i|≤
        C*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1) := by
    let X (n i : ℕ) (ξ : ℕ → ℝ) := signedExtendedKacRow n neg ξ i
    let W (k : ℕ) := Real.sqrt ((k:ℝ)+1)
    let Z (n k : ℕ) (ξ : ℕ → ℝ) := ∑ i∈range k,(W k)⁻¹*X n i ξ
    let F (n k : ℕ) := {ξ | C*Real.log ((n:ℝ)+1) < |Z n k ξ|}
    let Bad (n : ℕ) := ⋃ k : Fin (n+2), F n k
    have hW (k : ℕ) : 0<W k := Real.sqrt_pos.mpr (by positivity)
    have htail (n k : ℕ) : μ.real (F n k)≤B*((n:ℝ)+1)^(-6:ℝ) := by
      have hw : ∑ _i∈range k,((W k)⁻¹)^2 ≤ (1:ℝ)^2 := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,inv_pow,W,
          Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1),←div_eq_mul_inv,one_pow]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hi := iIndepFun_signedExtendedKacRow ν n neg
      have hm := measurable_signedExtendedKacRow n neg
      have h := weightedSum_abs_exp_integral_le hi hm hA.le (show (0:ℝ)≤1 by norm_num)
        ha.le (signedExtendedKacRow_local_mgf hmgf n neg) (range k) (fun _ => (W k)⁻¹)
        hw (by simp)
      obtain ⟨hI,hBnd⟩ := h
      have hBnd' : (∫ ξ,Real.exp (a*|Z n k ξ|) ∂μ)≤B := by
        simpa only [X,Z,B,one_pow,mul_one] using hBnd
      have hs : F n k ⊆ {ξ | C*Real.log ((n:ℝ)+1) ≤ |Z n k ξ|} := by
        intro ξ hz
        change C*Real.log ((n:ℝ)+1) < |Z n k ξ| at hz
        exact hz.le
      apply (measureReal_mono hs).trans
      refine (measureReal_abs_ge_le_exp_of_integral_abs_exp ha.le hI hBnd').trans_eq ?_
      rw [Real.rpow_def_of_pos (by positivity : 0<(n:ℝ)+1)]
      congr 2
      unfold C
      field_simp [ha.ne']
    have hSum : Summable (fun n : ℕ => μ.real (Bad n)) := by
      have hs : Summable (fun n : ℕ => (2*B)*((n:ℝ)+1)^(-5:ℝ)) := by
        have h : Summable (fun n : ℕ => (n:ℝ)^(-5:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
        simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h).mul_left (2*B)
      apply Summable.of_nonneg_of_le (fun n => measureReal_nonneg) (fun n => ?_) hs
      calc
        _ ≤ ∑ k : Fin (n+2), μ.real (F n k) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : Fin (n+2), B*((n:ℝ)+1)^(-6:ℝ) := Finset.sum_le_sum (fun k _ => htail n k)
        _ = ((n:ℝ)+2)*(B*((n:ℝ)+1)^(-6:ℝ)) := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
        _ ≤ (2*((n:ℝ)+1))*(B*((n:ℝ)+1)^(-6:ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
            (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))
        _ = _ := by
          rw [show (2*((n:ℝ)+1))*(B*((n:ℝ)+1)^(-6:ℝ)) =
            (2*B)*(((n:ℝ)+1)*((n:ℝ)+1)^(-6:ℝ)) by ring]
          congr 1
          calc
            _ = ((n:ℝ)+1)^(1:ℝ)*((n:ℝ)+1)^(-6:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add (by positivity : 0<(n:ℝ)+1)]; norm_num
    filter_upwards [ae_eventually_notMem_of_summable_measureReal hSum] with ξ hξ
    filter_upwards [hξ] with n hn k hk
    have hz : |Z n k ξ|≤ C*Real.log ((n:ℝ)+1) :=
      le_of_not_gt (fun h => hn (mem_iUnion.mpr ⟨⟨k,by omega⟩,h⟩))
    dsimp only [Z] at hz
    rw [←Finset.mul_sum,abs_mul,abs_of_pos (inv_pos.mpr (hW k)),
      inv_mul_eq_div,div_le_iff₀ (hW k)] at hz
    exact hz
  filter_upwards [hRows false,hRows true] with ξ hf ht
  filter_upwards [hf,ht] with n hfn htn k hk σ hσ
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ with rfl | rfl
  · have he (i : ℕ) (hi : i∈range k) :
        signedExtendedKacRow n false ξ i = signedKacCoefficients 1 (reverseKacCoefficients n ξ) i := by
      have hi' : i≤n := by have ht := mem_range.mp hi; omega
      simp [signedExtendedKacRow,kacRowSign,signedKacCoefficients,reverseKacCoefficients,
        extendedKacReverseIndex,hi']
    simpa only [Finset.sum_congr rfl he] using hfn k hk
  · have he (i : ℕ) (hi : i∈range k) :
        signedExtendedKacRow n true ξ i = signedKacCoefficients (-1) (reverseKacCoefficients n ξ) i := by
      have hi' : i≤n := by have ht := mem_range.mp hi; omega
      simp [signedExtendedKacRow,kacRowSign,signedKacCoefficients,reverseKacCoefficients,
        extendedKacReverseIndex,hi']
    simpa only [Finset.sum_congr rfl he] using htn k hk

end KacLimitSet2611

