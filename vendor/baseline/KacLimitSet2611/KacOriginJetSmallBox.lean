import KacLimitSet2611.MatrixBlockJointLaw
import KacLimitSet2611.KacLogJetPeakBounds
import KacLimitSet2611.KacLogJetVandermonde

/-! The local box event on normalized logarithmic jets is bounded by the
matrix concentration estimate. All remaining coefficients are a shift. -/
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped BigOperators Matrix

namespace KacLimitSet2611

noncomputable def kacNormalizedLogJet {d : ℕ} (t : ℝ) (q₀ : ℕ)
    (F D : Finset ℕ) (ξ : ℕ → ℝ) : Fin d → ℝ :=
  fun i => ∑ j ∈ D, (kacLogDerivativeWeight t (q₀+i.val) j /
    kacLogDerivativeScale F t (q₀+i.val))*ξ j

theorem measureReal_kacNormalizedLogJet_box_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i,Measurable (ξ i))
    (v : Fin (2*m) × Fin d → ℕ) (hv : Function.Injective v)
    (F D : Finset ℕ) (hD : ∀ i j,v (i,j)∈D) (t : ℝ) (q₀ : ℕ)
    {s r p ε : ℝ} (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1) (hε : 0 < ε)
    (hnorm : ∀ i (z : Fin d → ℝ), s^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,
      ((kacLogJetBlock t q₀ (fun l => v (i,l)) (fun l : Fin d =>
        kacLogDerivativeScale F t (q₀+l.val)) *ᵥ z) j)^2)
    (hν : ∀ i a, (μ.map (ξ i)).real (Icc (a-r) (a+r))≤1-p) (a : Fin d → ℝ) :
    μ.real {ω | ∀ j, |kacNormalizedLogJet t q₀ F D (fun i => ξ i ω) j-a j|≤ε} ≤
      Real.exp (1/2)*
        ((20/(1-Real.exp (-(1/4:ℝ))))*(1+Real.sqrt (d:ℝ)*ε/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let I := (Finset.univ : Finset (Fin (2*m) × Fin d)).image v
  let S := D\I
  let b (j : Fin d) (i : ℕ) :=
    kacLogDerivativeWeight t (q₀+j.val) i/kacLogDerivativeScale F t (q₀+j.val)
  let W (z : S → ℝ) (j : Fin d) := ∑ i : S, b j i*z i
  let X (ω : Ω) (i : Fin (2*m)) (j : Fin d) := ξ (v (i,j)) ω
  let A (i : Fin (2*m)) :=
    kacLogJetBlock t q₀ (fun l => v (i,l)) (fun l : Fin d => kacLogDerivativeScale F t (q₀+l.val))
  have hID : I⊆D := by
    intro i hi
    obtain ⟨⟨a,j⟩,_,rfl⟩ := Finset.mem_image.mp hi
    exact hD a j
  have hS (i : Fin (2*m)) (j : Fin d) : v (i,j)∉S := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem v (Finset.mem_univ (i,j)))
  have hW : Measurable W := by
    apply measurable_pi_iff.mpr
    intro j
    apply Finset.measurable_sum
    intro i _
    have hi : Measurable (fun x : S → ℝ => x i) := measurable_pi_apply i
    exact hi.const_mul _
  have he (ω : Ω) (j : Fin d) : kacNormalizedLogJet t q₀ F D (fun i => ξ i ω) j =
      W (fun i : S => ξ i ω) j+matrixBlockSum A (X ω) j := by
    change ∑ i ∈ D,b j i*ξ i ω = _
    rw [←Finset.sum_sdiff hID]
    congr 1
    · exact (Finset.sum_coe_sort S (fun i => b j i*ξ i ω)).symm
    · unfold I
      rw [Finset.sum_image (g:=v) (f:=fun i : ℕ => b j i*ξ i ω) (fun _ _ _ _ he => hv he),Fintype.sum_prod_type]
      simp only [matrixBlockSum,Finset.sum_apply,Matrix.mulVec,dotProduct,kacLogJetBlock,
        Matrix.of_apply,b,A,X]
  have hρ : 0 < Real.sqrt (d:ℝ)*ε :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε
  refine (measureReal_mono ?_).trans
    (measureReal_matrixCoordinates_ball_le hm hξ hξm v hv S hS W hW A hs hr hp hp₁ hρ hnorm hν a)
  intro ω hω
  have hω' (j : Fin d) : |W (fun i : S => ξ i ω) j+matrixBlockSum A (X ω) j-a j|≤ε := by
    rw [←he]
    exact hω j
  change (∑ j : Fin d,(W (fun i : S => ξ i ω) j+matrixBlockSum A (X ω) j-a j)^2)≤_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ ∑ _j : Fin d, ε^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω' j) 2
    _ = _ := by simp

end KacLimitSet2611

