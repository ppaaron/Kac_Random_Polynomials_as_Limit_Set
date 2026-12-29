import KacLimitSet2611.KacPrefixApproximation
import KacLimitSet2611.ExponentialCoefficientLaw

/-! Borel–Cantelli and parity interleaving for the prefix estimates in
Proposition 3.1. The strong approximation tail is an explicit input. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

def LogarithmicKacOrdinaryPrefixApproximation (ξ g : ℕ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ k : ℕ, |kacSignedPrefixDifference ξ g 1 k|≤C*Real.log ((k:ℝ)+2)

theorem ae_logarithmicKacOrdinaryPrefixApproximation_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ g : Ω → ℕ → ℝ) {A C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (htail : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, 0≤x →
      μ.real {ω | ∃ k ≤ m, C*Real.log ((m:ℝ)+1)+x <
        |kacSignedPrefixDifference (ξ ω) (g ω) 1 k|} ≤ A*Real.exp (-c*x)) :
    ∀ᵐ ω ∂μ, LogarithmicKacOrdinaryPrefixApproximation (ξ ω) (g ω) := by
  let D := C+2/c
  have hD : 0≤D := add_nonneg hC (div_nonneg (by norm_num) hc.le)
  let E (m : ℕ) := {ω | ∃ k ≤ m, D*Real.log ((m:ℝ)+1) <
    |kacSignedPrefixDifference (ξ ω) (g ω) 1 k|}
  have hsum : Summable (fun m => μ.real (E m)) := by
    have hs : Summable (fun m : ℕ => (((m:ℝ)+1)^2)⁻¹) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
      have he (m : ℕ) : ((m:ℝ)+1)^(-2:ℝ) = (((m:ℝ)+1)^2)⁻¹ := by
        rw [show (-2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
      simpa only [Nat.cast_add,Nat.cast_one,he] using h
    apply (hs.mul_left A).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    let x := (2/c)*Real.log ((m:ℝ)+1)
    have hx : 0≤x := mul_nonneg (by positivity) (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg m)))
    have he : D*Real.log ((m:ℝ)+1)=C*Real.log ((m:ℝ)+1)+x := by unfold D x; ring
    have hp : Real.exp (-c*x)=(((m:ℝ)+1)^2)⁻¹ := by
      rw [show -c*x= -(((2:ℕ):ℝ)*Real.log ((m:ℝ)+1)) by unfold x; field_simp [hc.ne']; ring,
        Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity)]
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    unfold E
    rw [he,←hp]
    exact htail m hm x hx
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω
  obtain ⟨m,hm⟩ := eventually_atTop.mp hω
  let f (j : ℕ) := |kacSignedPrefixDifference (ξ ω) (g ω) 1 j|/Real.log ((j:ℝ)+2)
  let B := ∑ j ∈ Finset.range m, f j
  have hlog (j : ℕ) : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hf (j : ℕ) : 0≤f j := div_nonneg (abs_nonneg _) (hlog j).le
  have hB : 0≤B := Finset.sum_nonneg (fun j _ => hf j)
  refine ⟨D+B,add_nonneg hD hB,fun k => ?_⟩
  by_cases hk : k < m
  · have hb : f k ≤ B := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr hk)
    exact ((div_le_iff₀ (hlog k)).mp hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (hlog k).le)
  · have hp : |kacSignedPrefixDifference (ξ ω) (g ω) 1 k|≤D*Real.log ((k:ℝ)+1) :=
      le_of_not_gt (fun h => hm k (le_of_not_gt hk) ⟨k,le_rfl,h⟩)
    have hlog' : Real.log ((k:ℝ)+1)≤Real.log ((k:ℝ)+2) :=
      Real.log_le_log (by positivity) (by linarith)
    exact hp.trans ((mul_le_mul_of_nonneg_left hlog' hD).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (hlog k).le))

def interleaveKacCoefficients (ξ η : ℕ → ℝ) (j : ℕ) : ℝ :=
  Sum.elim ξ η (Equiv.natSumNatEquivNat.symm j)

theorem interleaveKacCoefficients_even (ξ η : ℕ → ℝ) (j : ℕ) :
    interleaveKacCoefficients ξ η (2*j)=ξ j := by
  have he : Equiv.natSumNatEquivNat (Sum.inl j)=2*j :=
    congrFun Equiv.natSumNatEquivNat_apply (Sum.inl j)
  rw [←he,interleaveKacCoefficients,Equiv.symm_apply_apply]
  rfl

theorem interleaveKacCoefficients_odd (ξ η : ℕ → ℝ) (j : ℕ) :
    interleaveKacCoefficients ξ η (2*j+1)=η j := by
  have he : Equiv.natSumNatEquivNat (Sum.inr j)=2*j+1 :=
    congrFun Equiv.natSumNatEquivNat_apply (Sum.inr j)
  rw [←he,interleaveKacCoefficients,Equiv.symm_apply_apply]
  rfl

theorem kacSignedPrefixDifference_interleave_even (ξ η g h : ℕ → ℝ) {σ : ℝ}
    (hσ : |σ|=1) (m : ℕ) :
    kacSignedPrefixDifference (interleaveKacCoefficients ξ η) (interleaveKacCoefficients g h) σ (2*m) =
      kacSignedPrefixDifference ξ g 1 m+σ*kacSignedPrefixDifference η h 1 m := by
  have hs : σ^2=1 := by
    have he := congrArg (fun t : ℝ => t^2) hσ
    simpa only [sq_abs,one_pow] using he
  unfold kacSignedPrefixDifference
  rw [sum_range_pairs]
  simp only [interleaveKacCoefficients_even,interleaveKacCoefficients_odd,pow_succ,pow_mul,hs,one_pow,one_mul]
  rw [Finset.sum_add_distrib,Finset.mul_sum]

theorem kacSignedPrefixDifference_interleave_odd (ξ η g h : ℕ → ℝ) {σ : ℝ}
    (hσ : |σ|=1) (m : ℕ) :
    kacSignedPrefixDifference (interleaveKacCoefficients ξ η) (interleaveKacCoefficients g h) σ (2*m+1) =
      kacSignedPrefixDifference ξ g 1 (m+1)+σ*kacSignedPrefixDifference η h 1 m := by
  have hs : σ^2=1 := by
    have he := congrArg (fun t : ℝ => t^2) hσ
    simpa only [sq_abs,one_pow] using he
  have he : kacSignedPrefixDifference (interleaveKacCoefficients ξ η) (interleaveKacCoefficients g h) σ (2*m+1) =
      kacSignedPrefixDifference (interleaveKacCoefficients ξ η) (interleaveKacCoefficients g h) σ (2*m)+
        (ξ m-g m) := by
    unfold kacSignedPrefixDifference
    rw [Finset.sum_range_succ]
    simp only [pow_mul,hs,one_pow,one_mul,interleaveKacCoefficients_even]
  rw [he,kacSignedPrefixDifference_interleave_even _ _ _ _ hσ]
  have he' : kacSignedPrefixDifference ξ g 1 (m+1)=kacSignedPrefixDifference ξ g 1 m+(ξ m-g m) := by
    simp only [kacSignedPrefixDifference,Finset.sum_range_succ,one_pow,one_mul]
  rw [he']
  ring

theorem LogarithmicKacOrdinaryPrefixApproximation.interleave {ξ η g h : ℕ → ℝ}
    (h₀ : LogarithmicKacOrdinaryPrefixApproximation ξ g)
    (h₁ : LogarithmicKacOrdinaryPrefixApproximation η h) :
    LogarithmicKacPrefixApproximation (interleaveKacCoefficients ξ η) (interleaveKacCoefficients g h) := by
  obtain ⟨A,hA,hξ⟩ := h₀
  obtain ⟨B,hB,hη⟩ := h₁
  refine ⟨A+B,add_nonneg hA hB,fun n σ hσ => ?_⟩
  have h (i j : ℕ) (hi : i≤n) (hj : j≤n) :
      |kacSignedPrefixDifference ξ g 1 i+σ*kacSignedPrefixDifference η h 1 j| ≤
        (A+B)*Real.log ((n:ℝ)+2) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,hσ,one_mul,add_mul]
    exact add_le_add
      ((hξ i).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hi) _)) hA))
      ((hη j).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hj) _)) hB))
  let m := n/2
  have he : n=2*m∨n=2*m+1 := by unfold m; omega
  rcases he with he | he
  · rw [he,kacSignedPrefixDifference_interleave_even _ _ _ _ hσ]
    exact (h m m (by omega) (by omega)).trans_eq (by rw [he])
  · rw [he,kacSignedPrefixDifference_interleave_odd _ _ _ _ hσ]
    exact (h (m+1) m (by omega) (by omega)).trans_eq (by rw [he])

end KacLimitSet2611
