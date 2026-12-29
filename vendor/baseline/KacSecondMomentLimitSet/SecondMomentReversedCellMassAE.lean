import KacSecondMomentLimitSet.SecondMomentCoreCellTail
import KacSecondMomentLimitSet.ForwardCoreGeometry
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_reversed_core_short_cell_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^b) (2*2^b), ∀ σ : Bool,
        ∀ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
          (B.card : ℝ) ≤ δ*dyadicLogScale b →
          (∑ i ∈ B, (realRootCount (kacPolynomial (signedKacCoefficients (rowSign σ) (reverseCoefficientPrefix n ξ)) n)
            (Icc (Real.tanh (3*Real.log (dyadicLogScale b)+(i.val : ℝ)))
              (Real.tanh (3*Real.log (dyadicLogScale b)+(i.val : ℝ)+1))) : ℝ)) ≤ ρ*dyadicLogScale b := by
  classical
  obtain ⟨K,hK,δ,hδ,hTail⟩ := second_moment_core_short_cell_tail hM hMean hSecond
    (fun σ j => (rowSign σ)^j) (fun σ j => by rw [abs_pow,rowSign_abs,one_pow])
    (by norm_num : (0 : ℝ) ≤ 1) hρ (by norm_num : (0 : ℝ) < 2)
  refine ⟨δ,hδ,?_⟩
  have hSum : Summable (fun b => 2*K*Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left (2*K)
  apply ae_eventually_of_eventually_summable_exceptions _ _ hSum
  filter_upwards [dyadicLogScale_tendsto.eventually hTail,
    eventually_forward_core_geometry (1 : ℕ+) (by norm_num : (0 : ℝ) ≤ 1/2000)] with b hTail hGeometry
  let T := dyadicLogScale b
  let N := secondMomentCoreCellCount T
  let a := 3*Real.log T
  let I := Finset.Ico (2^b) (2*2^b)
  let G (i : I × Bool) : Set (ℕ → ℝ) := {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ*T ∧
    ρ*T ≤ ∑ j ∈ B, (realRootCount (kacPolynomial (signedKacCoefficients (rowSign i.2) ξ) i.1.val)
      (Icc (Real.tanh (a+(j.val : ℝ))) (Real.tanh (a+(j.val : ℝ)+1))) : ℝ)}
  let E (i : I × Bool) := reverseCoefficientPrefix i.1.val ⁻¹' G i
  have hEach (i : I × Bool) : (iidCoefficientMeasure ν).real (E i) ≤ K*Real.exp (-(2*T)) := by
    have hn : Real.exp T ≤ (i.1.val : ℝ) := by
      rw [dyadicLogScale_exp]
      exact_mod_cast (Finset.mem_Ico.mp i.1.property).1
    have hRaw := hTail N i.1.val a i.2 (by simpa only [one_mul] using hGeometry.2.2.2.2) hn le_rfl
      (by simpa only [add_zero] using hGeometry.2.2.2.1)
    exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν i.1.val) (G i)).trans hRaw
  refine ⟨⋃ i : I × Bool, E i,?_,?_⟩
  · calc
      _ ≤ ∑ i : I × Bool, (iidCoefficientMeasure ν).real (E i) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _i : I × Bool, K*Real.exp (-(2*T)) := sum_le_sum (fun i _ => hEach i)
      _ = 2*K*Real.exp (-T) := by
        have hCard : I.card = 2^b := by dsimp only [I]; rw [Nat.card_Ico]; omega
        simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,hCard,
          nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
        rw [←dyadicLogScale_exp]
        change (Real.exp T*2)*(K*Real.exp (-(2*T))) = _
        calc
          _ = (2*K)*(Real.exp T*Real.exp (-(2*T))) := by ring
          _ = _ := by rw [←Real.exp_add]; congr 2; ring
  · intro ξ hOutside n hn σ B hB
    exact (lt_of_not_ge (fun hBad => hOutside (Set.mem_iUnion.mpr ⟨(⟨n,hn⟩,σ),B,hB,hBad⟩))).le

end KacSecondMomentLimitSet
