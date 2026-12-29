import KacChapterSeven.EvaluationLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem evaluation_mark_bound {L : ℝ} {m b : Path} (h : InwardParameters L m b)
    (hL : 30 ≤ L) (k : ℕ) {σ r u s : ℝ} (hσ : |σ| = 1) (hr : 0 < r) (hs : 0 ≤ s)
    (hs' : s ≤ 1) {M K : ℕ} (hMK : M ≤ K+1) (hsmall : (M:ℝ)*s ≤ 1/2)
    (hbig : m k*u ≤ (M:ℝ)) (ha : 4*r ≤ |b k| * Real.exp (-u)) :
    (iidCoefficientMeasure (inwardLaw m b)).real
      {ξ | |kacEval (signedKacCoefficients σ ξ) K (1-s)| ≤ r} ≤ 2*Real.exp (-u) := by
  let ν := inwardLaw m b
  letI : IsProbabilityMeasure ν := (inward_heavy h hL).1
  let w (i : ℕ) := σ ^ i * (1-s)^i
  have hw (i : ℕ) (hi : i < M) : 0 < |w i*b k| ∧ 2*r ≤ |w i*b k| * Real.exp (-u) := by
    have hw' : 1/2 ≤ |w i| := by
      unfold w
      rw [abs_mul,abs_pow,hσ,one_pow,one_mul,abs_pow,
        abs_of_nonneg (sub_nonneg.mpr hs'),sub_eq_add_neg]
      exact le_trans (by linarith only [hsmall,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hi.le) hs]) (one_add_mul_le_pow (by linarith : -2 ≤ -s) i)
    have he : 2*r ≤ |w i*b k| * Real.exp (-u) := by
      rw [abs_mul,mul_assoc]
      exact le_trans (by linarith only [ha]) (mul_le_mul_of_nonneg_right hw' (by positivity))
    exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) he) (Real.exp_pos _).le,he⟩
  have hm := all_scales h (by linarith) k
  have hk : 0 < m k := by linarith
  have hn : 0 ≤ 1-1/m k := sub_nonneg.mpr ((div_le_one hk).mpr (by linarith))
  have hmiss : (1-1/m k)^M ≤ Real.exp (-u) := by
    refine (pow_le_pow_left₀ hn (show 1-1/m k ≤ Real.exp (-(1/m k)) by
      linarith only [Real.add_one_le_exp (-(1/m k))]) M).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,neg_le_neg_iff,mul_one_div]
    exact (le_div_iff₀ hk).mpr (by linarith)
  have hmass := evalLaw_mass (r := r) h hL k w (Real.exp_pos _).le hMK hw 0
  rw [evalLaw,Measure.map_apply (by fun_prop) measurableSet_Icc,zero_add,zero_sub] at hmass
  have he : {ξ | |kacEval (signedKacCoefficients σ ξ) K (1-s)| ≤ r} =
      (fun ξ : Path => ∑ i ∈ Finset.range (K+1), w i*ξ i) ⁻¹' Icc (-r) r := by
    ext ξ
    simp only [mem_setOf_eq,mem_preimage,mem_Icc,abs_le,kacEval,signedKacCoefficients,w]
    simp_rw [mul_right_comm (σ ^ _) (ξ _)]
  rw [he]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hmass).trans (by linarith only [hmiss])

end KacChapterSeven
