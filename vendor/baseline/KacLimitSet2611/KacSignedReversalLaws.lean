import KacLimitSet2611.KacReciprocalTransfer
import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.KacLocalExponentialMoments
import KacLimitSet2611.KacOriginShortRootToJet
import KacLimitSet2611.GaussianForwardCoordinates

/-! Extend a finite row reversal to a permutation of all indices. The
row sign preserves the two-sided concentration and moment estimates. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

def extendedKacReverseIndex (n i : ℕ) : ℕ := if i≤n then n-i else i

theorem extendedKacReverseIndex_involutive (n : ℕ) :
    Function.Involutive (extendedKacReverseIndex n) := by
  intro i
  by_cases hi : i≤n
  · simp only [extendedKacReverseIndex,if_pos hi,if_pos (Nat.sub_le n i)]
    omega
  · simp [extendedKacReverseIndex,hi]

def kacRowSign (neg : Bool) (i : ℕ) : ℝ := if neg then (-1:ℝ)^i else 1

theorem abs_kacRowSign (neg : Bool) (i : ℕ) : |kacRowSign neg i|=1 := by
  cases neg <;> simp [kacRowSign,abs_pow]

noncomputable def signedExtendedKacRow (n : ℕ) (neg : Bool) (ξ : ℕ → ℝ) (i : ℕ) : ℝ :=
  kacRowSign neg i*ξ (extendedKacReverseIndex n i)

theorem measurable_signedExtendedKacRow (n : ℕ) (neg : Bool) (j : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => signedExtendedKacRow n neg ξ j) :=
  (measurable_pi_apply (extendedKacReverseIndex n j)).const_mul _

theorem iIndepFun_signedExtendedKacRow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (neg : Bool) :
    iIndepFun (fun i ξ => signedExtendedKacRow n neg ξ i) (iidCoefficientMeasure ν) :=
  ((iidCoefficient_independent ν).precomp (extendedKacReverseIndex_involutive n).injective).comp
    (fun i x => kacRowSign neg i*x) (fun _ => measurable_id.const_mul _)

theorem abs_signedExtendedKacRow_of_le (n : ℕ) (neg : Bool) (ξ : ℕ → ℝ) {j : ℕ} (hj : j≤n) :
    |signedExtendedKacRow n neg ξ j|=|ξ (n-j)| := by
  simp only [signedExtendedKacRow,abs_mul,abs_kacRowSign,one_mul,extendedKacReverseIndex,if_pos hj]

theorem kacLogCoordinateEval_extendedRow_eq (ξ : ℕ → ℝ) (n : ℕ) (neg : Bool) :
    kacLogCoordinateEval (signedExtendedKacRow n neg ξ) n =
      kacLogCoordinateEval (if neg then alternatingKacCoefficients (reverseKacCoefficients n ξ)
        else reverseKacCoefficients n ξ) n := by
  funext t
  unfold kacLogCoordinateEval kacEval
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  cases neg <;> simp [signedExtendedKacRow,kacRowSign,extendedKacReverseIndex,h,
    reverseKacCoefficients,alternatingKacCoefficients]

theorem kacLogShortRootCount_extendedRow_eq (ξ : ℕ → ℝ) (n : ℕ) (neg : Bool) (t : ℝ) :
    kacLogShortRootCount (signedExtendedKacRow n neg ξ) n t =
      kacLogShortRootCount (if neg then alternatingKacCoefficients (reverseKacCoefficients n ξ)
        else reverseKacCoefficients n ξ) n t := by
  unfold kacLogShortRootCount
  rw [kacLogCoordinateEval_extendedRow_eq]

theorem map_signedExtendedKacRow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (neg : Bool) (j : ℕ) :
    (iidCoefficientMeasure ν).map (fun ξ => signedExtendedKacRow n neg ξ j) =
      ν.map (fun x => kacRowSign neg j*x) := by
  change (iidCoefficientMeasure ν).map ((fun x : ℝ => kacRowSign neg j*x) ∘
    (fun ξ : ℕ → ℝ => ξ (extendedKacReverseIndex n j))) = _
  have hφ : Measurable (fun x : ℝ => kacRowSign neg j*x) := measurable_id.const_mul _
  have hm : Measurable (fun ξ : ℕ → ℝ => ξ (extendedKacReverseIndex n j)) := measurable_pi_apply _
  rw [←Measure.map_map hφ hm,(iidCoefficient_hasLaw ν _).map_eq]

theorem signedExtendedKacRow_interval_nonconcentration
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {r p : ℝ}
    (h : ∀ z,ν.real (Icc (z-r) (z+r))≤1-p) (n : ℕ) (neg : Bool) (j : ℕ) (z : ℝ) :
    ((iidCoefficientMeasure ν).map (fun ξ => signedExtendedKacRow n neg ξ j)).real
      (Icc (z-r) (z+r))≤1-p := by
  rw [map_signedExtendedKacRow]
  let s := kacRowSign neg j
  have hs : |s|=1 := abs_kacRowSign neg j
  rcases le_total 0 s with h₀ | h₀
  · rw [abs_of_nonneg h₀] at hs
    change (ν.map (fun x : ℝ => s*x)).real _ ≤ _
    simpa only [hs,one_mul,Measure.map_id'] using h z
  · rw [abs_of_nonpos h₀] at hs
    have hneg : s= -1 := by linarith
    change (ν.map (fun x : ℝ => s*x)).real _ ≤ _
    have hφ : Measurable (fun x : ℝ => s*x) := measurable_id.const_mul _
    rw [map_measureReal_apply hφ measurableSet_Icc]
    have he : (fun x : ℝ => s*x) ⁻¹' Icc (z-r) (z+r)=Icc (-z-r) (-z+r) := by
      ext x
      rw [Set.mem_preimage,Set.mem_Icc,Set.mem_Icc,hneg,neg_one_mul]
      constructor <;> intro hx <;> exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    rw [he]
    exact h (-z)

theorem signedExtendedKacRow_local_mgf
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {A a : ℝ}
    (h : ∀ t : ℝ, |t|≤a → Integrable (fun x : ℝ => Real.exp (t*x)) ν ∧
      (∫ x : ℝ, Real.exp (t*x) ∂ν)≤Real.exp (A*t^2))
    (n : ℕ) (neg : Bool) (j : ℕ) (t : ℝ) (ht : |t|≤a) :
    Integrable (fun ξ => Real.exp (t*signedExtendedKacRow n neg ξ j)) (iidCoefficientMeasure ν) ∧
      mgf (fun ξ => signedExtendedKacRow n neg ξ j) (iidCoefficientMeasure ν) t≤Real.exp (A*t^2) := by
  let s := kacRowSign neg j
  let i := extendedKacReverseIndex n j
  let f (x : ℝ) := Real.exp ((t*s)*x)
  have hs : |s|=1 := abs_kacRowSign neg j
  have ht' : |t*s|≤a := by rw [abs_mul,hs,mul_one]; exact ht
  have hsq : s^2=1 := by rw [←sq_abs,hs,one_pow]
  obtain ⟨hI,hBound⟩ := h (t*s) ht'
  simp only [signedExtendedKacRow,←mul_assoc,mgf]
  change Integrable (fun ξ : ℕ → ℝ => f (ξ i)) (iidCoefficientMeasure ν) ∧
    (∫ ξ : ℕ → ℝ,f (ξ i) ∂iidCoefficientMeasure ν)≤Real.exp (A*t^2)
  have hi := iidCoefficient_hasLaw ν i
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨?_,?_⟩
  · apply (integrable_map_measure hf.aestronglyMeasurable hi.aemeasurable).mp
    rw [hi.map_eq]
    exact hI
  · calc
      _ = ∫ x,f x ∂ν := hi.integral_comp hf.aestronglyMeasurable
      _ ≤ _ := by simpa only [mul_pow,hsq,mul_one] using hBound

end KacLimitSet2611

