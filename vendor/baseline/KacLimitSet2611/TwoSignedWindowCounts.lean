import KacLimitSet2611.KacExteriorWindowAssembly
import KacLimitSet2611.KacSechIntervalCount

/-! Split the symmetric windows into two disjoint intervals and reflect
the negative one, retaining the exact distinct-zero count. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem ncard_zeroSet_two_signed_intervals {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hpos : {t | t∈Icc a b ∧ f t=0}.Finite)
    (hneg : {t | t∈Icc a b ∧ f (-t)=0}.Finite) :
    {t | t∈Icc (-b) (-a) ∪ Icc a b ∧ f t=0}.ncard =
      {t | t∈Icc a b ∧ f t=0}.ncard + {t | t∈Icc a b ∧ f (-t)=0}.ncard := by
  let P := {t | t∈Icc a b ∧ f t=0}
  let N := {t | t∈Icc a b ∧ f (-t)=0}
  let R := {t | t∈Icc (-b) (-a) ∧ f t=0}
  have hR : (fun t : ℝ => -t) '' N=R := by
    ext t
    constructor
    · rintro ⟨u,⟨hu,hz⟩,rfl⟩
      exact ⟨⟨neg_le_neg hu.2,neg_le_neg hu.1⟩,hz⟩
    · rintro ⟨ht,hz⟩
      refine ⟨-t,⟨⟨?_,?_⟩,?_⟩,neg_neg t⟩
      · simpa only [neg_neg] using neg_le_neg ht.2
      · simpa only [neg_neg] using neg_le_neg ht.1
      · simpa only [neg_neg] using hz
  have hfinite : R.Finite := hR ▸ hneg.image _
  have hdis : Disjoint P R := Set.disjoint_left.mpr (fun t hp hn => by
    have h₁ : a ≤ t := hp.1.1
    have h₂ : t ≤ -a := hn.1.2
    linarith only [ha,h₁,h₂])
  have he : {t | t∈Icc (-b) (-a) ∪ Icc a b ∧ f t=0}=P∪R := by
    ext t
    simp only [P,R,mem_setOf_eq,mem_union]
    tauto
  rw [he,ncard_union_eq hdis hpos hfinite,←hR,ncard_image_of_injective _ neg_injective]

theorem kacPolynomial_signedReverse_ne_zero {ξ : ℕ → ℝ} {j n : ℕ} (hj : j≤n)
    (hξ : ξ j≠0) {σ : ℝ} (hσ : σ≠0) :
    kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n≠0 := by
  apply kacPolynomial_ne_zero
  refine ⟨n-j,Nat.sub_le _ _,?_⟩
  simpa only [signedKacCoefficients,reverseKacCoefficients,Nat.sub_sub_self hj] using
    mul_ne_zero (pow_ne_zero (n-j) hσ) hξ

theorem kacReciprocalMainCount_eq_signed_counts {ξ : ℕ → ℝ} {n j : ℕ}
    (hj : j≤n) (hξ : ξ j≠0) {a b : ℝ} (ha : 0 < a) :
    kacReciprocalMainCount ξ n a b =
      realRootCount (kacPolynomial (signedKacCoefficients 1 (reverseKacCoefficients n ξ)) n)
        (Icc (Real.tanh a) (Real.tanh b)) +
      realRootCount (kacPolynomial (signedKacCoefficients (-1) (reverseKacCoefficients n ξ)) n)
        (Icc (Real.tanh a) (Real.tanh b)) := by
  let η := reverseKacCoefficients n ξ
  have hη₁ : signedKacCoefficients 1 η=η := by
    funext k
    simp only [signedKacCoefficients,one_pow,one_mul]
  have hP : kacPolynomial η n≠0 := by
    have h := kacPolynomial_signedReverse_ne_zero hj hξ (show (1:ℝ)≠0 by norm_num)
    rwa [hη₁] at h
  have hN : kacPolynomial (signedKacCoefficients (-1) η) n≠0 :=
    kacPolynomial_signedReverse_ne_zero hj hξ (by norm_num)
  have ht : 0 < Real.tanh a := by simpa only [Real.tanh_zero] using real_tanh_strictMono ha
  unfold kacReciprocalMainCount kacReciprocalMainWindow
  rw [hη₁,realRootCount_eq_ncard_kacEval_of_ne_zero hP,realRootCount_eq_ncard_kacEval_of_ne_zero hP,
    realRootCount_eq_ncard_kacEval_of_ne_zero hN]
  have hpos : {t | t∈Icc (Real.tanh a) (Real.tanh b) ∧ kacEval η n t=0}.Finite :=
    (Polynomial.finite_setOf_isRoot hP).subset (fun t h => (kacPolynomial_eval η n t).trans h.2)
  have hneg : {t | t∈Icc (Real.tanh a) (Real.tanh b) ∧
        kacEval (signedKacCoefficients (-1) η) n t=0}.Finite :=
    (Polynomial.finite_setOf_isRoot hN).subset (fun t h => (kacPolynomial_eval _ n t).trans h.2)
  have he (t : ℝ) : kacEval (signedKacCoefficients (-1) η) n t=kacEval η n (-t) :=
    kacEval_alternating η n t
  simpa only [he] using ncard_zeroSet_two_signed_intervals ht hpos (by simpa only [he] using hneg)

end KacLimitSet2611
