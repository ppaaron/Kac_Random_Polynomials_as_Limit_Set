import KacFiniteMomentLimitSet.FilteredLogJetBlocks
import KacFiniteMomentLimitSet.LinearCoefficientJetSmallBox
import KacFiniteMomentLimitSet.EighthBlockSmallBallScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Matrix Finset Polynomial KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

noncomputable def filteredNormalizedLogJet {d : ℕ} (P : ℝ[X]) (t : ℝ) (q : ℕ)
    (F D : Finset ℕ) (ξ : ℕ → ℝ) : Fin d → ℝ :=
  linearCoefficientJet (fun j i => P.eval (i : ℝ) * kacLogDerivativeWeight t (q + j.val) i /
    filteredLogDerivativeScale P F t (q + j.val)) D ξ

set_option maxHeartbeats 1400000 in
theorem admissible_filtered_logJet_small_box
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i, Measurable (ξ i))
    {r p t h a a₁ b η ε γ : ℝ} (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z - r) (z + r)) ≤ 1 - p)
    (ht : 0 < t) (htSmall : t ≤ 1 / 8) (hh : 1 ≤ h)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hab : a₁ < b) (hη : 0 < η)
    (hLarge : 8 ≤ η * h) (hε : ε ≤ η / 16) (hGap : 8 * η ≤ b - a₁)
    (hBase : 1 ≤ 16 * Real.exp 1 * b / η)
    (hExponent : η * Real.log (16 * Real.exp 1 * b / η) + 9 * η ^ 2 / a₁ +
      (Real.log (1 + 4 * b) + 1) * ε ≤ γ / 2)
    (E J D : Finset ℕ)
    (hLoss : (E.card : ℝ) * Real.log (Real.exp 1 + h) ≤ ε * h)
    (hHoles : 2 * J.card + 8 ≤ ⌊t⁻¹⌋₊)
    (hD : kacOriginJetSupport t a b h \ J ⊆ D)
    (z : Fin ⌊η * h⌋₊ → ℝ) :
    μ.real {ω | ∀ j, |filteredNormalizedLogJet (finiteExponentFilter E) t ⌈a₁ * h⌉₊
      (kacOriginJetSupport t a b h) D (fun i => ξ i ω) j - z j| ≤ Real.exp (-γ * h)} ≤
      Real.exp (1 / 2) *
        ((60 / ((1 - Real.exp (-(1 / 4 : ℝ))) * Real.sqrt p)) *
          (Real.sqrt t + ((Real.sqrt (η * h) * Real.sqrt (η * (b + 1))) * h *
            Real.exp (-γ * h / 2)) / r)) ^ ⌊η * h⌋₊ := by
  let d := ⌊η * h⌋₊
  let q := ⌈a₁ * h⌉₊
  let F := kacOriginJetSupport t a b h
  let P := finiteExponentFilter E
  let s := filteredJetMatrixScale t h η b (γ / 2)
  let R := (Real.sqrt (η * (b + 1)) * h / Real.sqrt t) * Real.exp (γ * h / 2)
  have hhPos : 0 < h := zero_lt_one.trans_le hh
  have hb : 0 < b := ha₁.trans hab
  have hs : 0 < s := filteredJetMatrixScale_pos ht hhPos hη hb
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsR : s⁻¹ = R := by dsimp only [s, filteredJetMatrixScale, R]; rw [inv_inv]; congr 2 <;> ring
  have hD₀ : (d : ℝ) ≤ η * h := Nat.floor_le (mul_nonneg hη.le hhPos.le)
  have hd : 0 < d := by
    have hFloor := Nat.lt_floor_add_one (η * h)
    change η * h < (d : ℝ) + 1 at hFloor
    have hdReal : 0 < (d : ℝ) := by linarith only [hFloor, hLarge]
    exact Nat.cast_pos.mp hdReal
  obtain ⟨m, hm, hM, v, hv, hMem, hNorm⟩ := admissible_filtered_logJet_blocks
    ht htSmall hh ha₁ ha hab hη hLarge hε hGap hBase hExponent E J hLoss hHoles
  have hProb := measureReal_linearCoefficientJet_box_le hm hd hξ hξm v hv
    (fun j i => P.eval (i : ℝ) * kacLogDerivativeWeight t (q + j.val) i /
      filteredLogDerivativeScale P F t (q + j.val)) D (fun i j => hD (hMem (i, j)))
    hs hr hp hp₁ (Real.exp_pos (-γ * h)) hNorm hν z
  apply hProb.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀
  · have hden : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hmReal : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  · have hScale := matrix_smallBall_base_le_eighth hs hr hp
      (show 0 ≤ Real.sqrt (d : ℝ) * Real.exp (-γ * h) by positivity) ht hM hsR.le
    apply hScale.trans
    have hden : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 60 / ((1 - Real.exp (-(1 / 4 : ℝ))) * Real.sqrt p) by positivity)
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hr.le
    exact sqrt_mul_radius_mul_inverse_scale ht hD₀ hR.le (le_refl R)

end KacFiniteMomentLimitSet
