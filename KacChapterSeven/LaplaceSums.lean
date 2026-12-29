import KacChapterSeven.GapLaplace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem laplace_normalized_sum_local_mgf
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} (hd : 0 < d) {B t : ℝ}
    (hBound : LocalLaplace ν B) (hB : B ≤ Real.sqrt (d : ℝ)) (ht : |t| ≤ 1) :
    Integrable (fun z : Fin d → ℝ => Real.exp (t * normalizedFiniteBlockSum z))
      (Measure.infinitePi (fun _ : Fin d => ν)) ∧
      mgf normalizedFiniteBlockSum (Measure.infinitePi (fun _ : Fin d => ν)) t ≤ Real.exp ((3:ℝ) * t ^ 2) := by
  let R := Measure.infinitePi (fun _ : Fin d => ν)
  let s := t / Real.sqrt (d : ℝ)
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd₀
  have hScale : |s| * B ≤ 1 := by
    rw [show |s| = |t| / Real.sqrt (d : ℝ) by dsimp [s]; rw [abs_div, abs_of_pos hs]]
    calc
      _ ≤ (|t| / Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = |t| := div_mul_cancel₀ _ hs.ne'
      _ ≤ 1 := ht
  have hLocal := hBound s hScale
  have hInd : iIndepFun (fun i : Fin d => fun z : Fin d → ℝ => z i) R :=
    iIndepFun_infinitePi (P := fun _ : Fin d => ν) (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hOne (i : Fin d) : Integrable (fun z : Fin d → ℝ => Real.exp (s * z i)) R ∧
      mgf (fun z : Fin d → ℝ => z i) R s ≤ Real.exp (s ^ 2 * (3:ℝ)) := by
    have hEval : MeasurePreserving (fun z : Fin d → ℝ => z i) R ν := measurePreserving_eval_infinitePi _ i
    have hI : Integrable (fun x : ℝ => Real.exp (s * x)) (R.map (fun z : Fin d → ℝ => z i)) := by
      rw [hEval.map_eq]
      exact hLocal.1
    refine ⟨hI.comp_measurable hEval.measurable, ?_⟩
    have hLaw : HasLaw (fun z : Fin d → ℝ => z i) ν R := ⟨hEval.aemeasurable, hEval.map_eq⟩
    have hMap := hLaw.integral_comp (show AEStronglyMeasurable (fun x : ℝ => Real.exp (s * x)) ν by fun_prop)
    simp only [Function.comp_apply] at hMap
    change (∫ z : (Fin d → ℝ), Real.exp (s * z i) ∂ R) ≤ _
    rw [hMap]
    simpa only [mgf, id_eq, mul_comm] using hLocal.2
  have hSum := local_mgf_sum_of_iIndepFun (fun i : Fin d => measurable_pi_apply i) hInd Finset.univ
    (fun _ => (3:ℝ)) s (fun i _ => hOne i)
  have hEq (z : Fin d → ℝ) : t * normalizedFiniteBlockSum z = s * ∑ i, z i := by
    unfold normalizedFiniteBlockSum s
    ring
  have hCoeff : s ^ 2 * (∑ _i : Fin d, (3:ℝ)) = (3:ℝ) * t ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [s]
    rw [div_pow, Real.sq_sqrt hd₀.le]
    field_simp [hd₀.ne']
  refine ⟨by simpa only [hEq] using hSum.1, ?_⟩
  change (∫ z : (Fin d → ℝ), Real.exp (t * normalizedFiniteBlockSum z) ∂ R) ≤ _
  simp_rw [hEq]
  exact hSum.2.trans_eq (by rw [hCoeff])

theorem laplace_normalized_sum_absolute_exponential
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {d : ℕ} (hd : 0 < d) {B a : ℝ}
    (hBound : LocalLaplace ν B) (hB : B ≤ Real.sqrt (d : ℝ)) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Integrable (fun z : Fin d → ℝ => Real.exp (a * |normalizedFiniteBlockSum z|))
      (Measure.infinitePi (fun _ : Fin d => ν)) ∧
      (∫ z : (Fin d → ℝ), Real.exp (a * |normalizedFiniteBlockSum z|)
        ∂Measure.infinitePi (fun _ : Fin d => ν)) ≤ 2 * Real.exp ((3:ℝ) * a ^ 2) := by
  have hPlus := laplace_normalized_sum_local_mgf hd hBound hB (show |a| ≤ 1 by rwa [abs_of_nonneg ha])
  have hMinus := laplace_normalized_sum_local_mgf hd hBound hB
    (show |-a| ≤ 1 by rwa [abs_neg, abs_of_nonneg ha])
  rw [neg_sq] at hMinus
  exact absolute_exponential_of_two_mgf_bounds (measurable_normalizedFiniteBlockSum d) ha hPlus hMinus

end KacChapterSeven
