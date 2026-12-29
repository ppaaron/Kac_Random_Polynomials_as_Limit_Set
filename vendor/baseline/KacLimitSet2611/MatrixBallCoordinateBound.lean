import Mathlib

/-! An explicit lower squared-norm bound converts each transformed ball
into a coordinate box, whose probability factors. -/
open MeasureTheory Set Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem measureReal_matrix_ball_le_of_coordinate_bounds
    {d : ℕ} (ν : Fin d → Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det≠0) {s ρ B : ℝ}
    (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hnorm : ∀ z : Fin d → ℝ, s^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2)
    (hB : ∀ j a, (ν j).real (Icc a (a+2*(ρ/s))) ≤ B)
    (y : Fin d → ℝ) :
    (Measure.infinitePi ν).real {z |
      (∑ j : Fin d,((A *ᵥ z) j-y j)^2) ≤ ρ^2} ≤ B^d := by
  let u := A⁻¹ *ᵥ y
  have hu : A *ᵥ u=y := by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
  let V (j : Fin d) := Icc (u j-ρ/s) (u j+ρ/s)
  have hsub : {z | (∑ j : Fin d,((A *ᵥ z) j-y j)^2) ≤ ρ^2} ⊆ (Set.univ : Set (Fin d)).pi V := by
    intro z hz
    refine mem_pi.mpr (fun j _ => ?_)
    let w := z-u
    have hw : A *ᵥ w=(A *ᵥ z)-y := by unfold w; rw [Matrix.mulVec_sub,hu]
    have hW := hnorm w
    rw [hw] at hW
    have hsq : (s*w j)^2 ≤ ρ^2 := by
      rw [mul_pow]
      apply (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg (w k))
        (Finset.mem_univ j)) (sq_nonneg s)).trans
      exact hW.trans hz
    have hAbs := (sq_le_sq₀ (abs_nonneg (s*w j)) hρ).mp (by simpa only [sq_abs] using hsq)
    rw [abs_mul,abs_of_pos hs] at hAbs
    have habs := (le_div_iff₀' hs).mpr hAbs
    have h := abs_le.mp habs
    change -(ρ/s)≤z j-u j ∧ z j-u j≤ρ/s at h
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hM : (Measure.infinitePi ν).real ((Set.univ : Set (Fin d)).pi V) =
      ∏ j : Fin d,(ν j).real (V j) := by
    have hPi := Measure.infinitePi_pi_univ (μ:=ν) (t:=V) (fun _ => measurableSet_Icc)
    rw [measureReal_def,hPi,tprod_fintype,ENNReal.toReal_prod]
    rfl
  have hPi (j : Fin d) : (ν j).real (V j) ≤ B := by
    have he : u j-ρ/s+2*(ρ/s)=u j+ρ/s := by ring
    simpa only [V,he] using hB j (u j-ρ/s)
  refine (measureReal_mono hsub).trans ?_
  rw [hM]
  exact (Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j _ => hPi j)).trans_eq
    (by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin])

end KacLimitSet2611
