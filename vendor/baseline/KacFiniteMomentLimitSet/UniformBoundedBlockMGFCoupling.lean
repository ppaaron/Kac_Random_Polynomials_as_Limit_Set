import KacFiniteMomentLimitSet.UniformFiniteBlockCoupling
import KacFiniteMomentLimitSet.BoundedCouplingExponential
import KacLimitSet2611.ExponentialMomentLocalVariance

set_option autoImplicit false

/-! A common local exponential bound for full-vector Gaussian block
couplings of changing bounded laws. The constants use only a common
fractional-moment bound; the cutoff must be at most sqrt(block length). -/

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_bounded_finite_block_mgf_coupling
    {γ M : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 ≤ M) :
    ∃ A > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℝ),
      (∀ᵐ x ∂ν, |x| ≤ B) → Integrable (fun x : ℝ => |x| ^ (2 + γ)) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) ≤ M →
      ∀ d > (0 : ℕ), B ≤ Real.sqrt (d : ℝ) →
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        ∀ t : ℝ, |t| ≤ (1 / 16 : ℝ) / Real.sqrt (d : ℝ) →
          Integrable (fun z => Real.exp (t * finiteBlockTotalError z)) P ∧
          mgf finiteBlockTotalError P t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - γ / 512))) := by
  obtain ⟨C, hC, hCouple⟩ := uniform_finite_block_quadratic_coupling hγ hγ₁ hM
  let a : ℝ := 1 / 4
  let E := universalCouplingExponentialConstant
  let A := (C + (8 / a ^ 2) * E) / 2
  have ha : 0 < a := by norm_num [a]
  have hE : 0 < E := universalCouplingExponentialConstant_pos
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro ν _ B hBound hMoment hMean hSecond hMomentBound d hd hB
  obtain ⟨P, hP, hFirst, hSecondLaw, hQuadratic⟩ := hCouple ν hMoment hMean hSecond hMomentBound d hd
  letI : IsProbabilityMeasure P := hP
  have hError := bounded_coupled_normalized_error_exponential hd hBound hMean hSecond hB P hFirst hSecondLaw
  let s := Real.sqrt (d : ℝ)
  let U (z : (Fin d → ℝ) × (Fin d → ℝ)) := normalizedFiniteBlockSum z.1 - normalizedFiniteBlockSum z.2
  let ρ := P.map U
  let q := (d : ℝ) ^ (-γ / 512)
  have hm : Measurable U := ((measurable_normalizedFiniteBlockSum d).comp measurable_fst).sub
    ((measurable_normalizedFiniteBlockSum d).comp measurable_snd)
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : 0 < s := Real.sqrt_pos.mpr hd₀
  have hss : s ^ 2 = (d : ℝ) := Real.sq_sqrt hd₀.le
  have hq : 0 < q := Real.rpow_pos_of_pos hd₀ _
  have hφ : Measurable (fun x : ℝ => Real.exp (a * |x|)) := by fun_prop
  have hExp : Integrable (fun x : ℝ => Real.exp (a * |x|)) ρ :=
    (integrable_map_measure hφ.aestronglyMeasurable hm.aemeasurable).mpr hError.1
  have hExpB : (∫ x : ℝ, Real.exp (a * |x|) ∂ρ) ≤ E :=
    (integral_map hm.aemeasurable hφ.aestronglyMeasurable).trans_le hError.2.1
  have hZero : (∫ x : ℝ, x ∂ρ) = 0 :=
    (integral_map (f := id) hm.aemeasurable measurable_id.aestronglyMeasurable).trans hError.2.2
  have hVar : (∫ x : ℝ, x ^ 2 ∂ρ) ≤ C * q ^ 2 := by
    have hPower : q ^ 2 = (d : ℝ) ^ (-γ / 256) := by
      dsimp [q]
      rw [pow_two, ← Real.rpow_add hd₀]
      congr 1
      ring
    rw [hPower, integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => x ^ 2) _ by fun_prop)]
    exact hQuadratic
  have hExact (z : (Fin d → ℝ) × (Fin d → ℝ)) : finiteBlockTotalError z = s * U z := by
    unfold finiteBlockTotalError U normalizedFiniteBlockSum
    rw [Finset.sum_sub_distrib, ← sub_div]
    exact (mul_div_cancel₀ _ hs.ne').symm
  refine ⟨P, hP, hFirst, hSecondLaw, ?_⟩
  intro t ht
  have ht' : |t * s| ≤ a / 4 := by
    rw [abs_mul, abs_of_pos hs]
    have h := (le_div_iff₀ hs).mp ht
    simpa only [a, show (1 / 4 : ℝ) / 4 = 1 / 16 by norm_num] using h
  obtain ⟨hI, hMgf⟩ := local_exp_moment_bound_of_small_second ha hq hExp hExpB hZero hVar ht'
  have hProbe : Measurable (fun x : ℝ => Real.exp ((t * s) * x)) := by fun_prop
  have hLift : Integrable ((fun x : ℝ => Real.exp ((t * s) * x)) ∘ U) P :=
    (integrable_map_measure hProbe.aestronglyMeasurable hm.aemeasurable).mp hI
  refine ⟨by simpa only [Function.comp_apply, hExact, mul_assoc] using hLift, ?_⟩
  have hMap := integral_map (μ := P) hm.aemeasurable hProbe.aestronglyMeasurable
  change (∫ x : ℝ, Real.exp ((t * s) * x) ∂ρ) = ∫ z, Real.exp ((t * s) * U z) ∂P at hMap
  unfold mgf
  simp_rw [hExact, ← mul_assoc]
  rw [← hMap]
  refine hMgf.trans_eq ?_
  have hPower : (d : ℝ) * q = (d : ℝ) ^ (1 - γ / 512) := by
    change (d : ℝ) * (d : ℝ) ^ (-γ / 512) = _
    calc
      _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-γ / 512) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hd₀]; congr 1; ring
  change Real.exp (A * q * (t * s) ^ 2) = _
  rw [mul_pow, hss, ← hPower]
  congr 1
  ring

end KacFiniteMomentLimitSet
