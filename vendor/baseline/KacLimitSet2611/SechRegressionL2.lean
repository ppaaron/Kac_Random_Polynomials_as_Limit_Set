import KacLimitSet2611.SechRegressionKernel
import KacLimitSet2611.GaussianSechL2

/-! The covariance of a finite regression residual and orthogonality to every
observation used for the regression. All formulas hold for any finite list
of distinct locations. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace KacLimitSet2611

noncomputable def gaussianRegressionL2 (s : List ℝ) (u : ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  sechRegressionResidual s gaussianSechL2 u

theorem gaussianRegressionL2_cons (a : ℝ) (s : List ℝ) (u : ℝ) :
    gaussianRegressionL2 (a :: s) u = gaussianRegressionL2 s u -
      sechRegressionCoefficient s a u • gaussianRegressionL2 s a := rfl

theorem gaussianRegressionL2_inner (s : List ℝ) (hs : s.Nodup) (u v : ℝ) :
    ⟪gaussianRegressionL2 s u, gaussianRegressionL2 s v⟫ =
      sechRegressionFactor s u * sechRegressionFactor s v * sechCovariance u v := by
  induction s generalizing u v with
  | nil =>
    simpa only [gaussianRegressionL2, sechRegressionResidual, sechRegressionFactor, List.map_nil,
      List.prod_nil, one_mul] using gaussianSechL2_inner u v
  | cons a s ih =>
    obtain ⟨hna, hTail⟩ := List.nodup_cons.mp hs
    have hp := sechRegressionFactor_ne_zero hna
    calc
      _ = sechRegressionFactor s u * sechRegressionFactor s v *
          (sechCovariance u v - sechCovariance u a * sechCovariance a v) := by
        simp only [gaussianRegressionL2_cons, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, ih hTail, sechCovariance_self,
          sechRegressionCoefficient]
        rw [sechCovariance_comm v a]
        field_simp [hp]
        ring
      _ = _ := by
        rw [sechCovariance_schur, sechRegressionFactor_cons, sechRegressionFactor_cons]
        ring

theorem inner_gaussianRegressionL2_eq_of_orthogonal
    (s : List ℝ) (W : Lp ℝ 2 gaussianCoefficientMeasure)
    (h : ∀ a ∈ s, ⟪W, gaussianSechL2 a⟫ = 0) (u : ℝ) :
    ⟪W, gaussianRegressionL2 s u⟫ = ⟪W, gaussianSechL2 u⟫ := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih =>
    have ht : ∀ v ∈ s, ⟪W, gaussianSechL2 v⟫ = 0 :=
      fun v hv => h v (List.mem_cons.mpr (Or.inr hv))
    rw [gaussianRegressionL2_cons, inner_sub_right, real_inner_smul_right,
      ih ht u, ih ht a, h a (List.mem_cons.mpr (Or.inl rfl)), mul_zero, sub_zero]

theorem gaussianRegressionL2_inner_observation (s : List ℝ) (hs : s.Nodup) (u v : ℝ)
    (hv : v ∈ s) : ⟪gaussianRegressionL2 s u, gaussianSechL2 v⟫ = 0 := by
  induction s generalizing u v with
  | nil => simp at hv
  | cons a s ih =>
    obtain ⟨hna, hTail⟩ := List.nodup_cons.mp hs
    have hOld (v : ℝ) (hv : v ∈ s) :
        ⟪gaussianRegressionL2 (a :: s) u, gaussianSechL2 v⟫ = 0 := by
      rw [gaussianRegressionL2_cons, inner_sub_left, real_inner_smul_left, ih hTail u v hv,
        ih hTail a v hv, mul_zero, sub_zero]
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      rw [← inner_gaussianRegressionL2_eq_of_orthogonal s _ hOld a,
        gaussianRegressionL2_cons, inner_sub_left, real_inner_smul_left,
        gaussianRegressionL2_inner s hTail, gaussianRegressionL2_inner s hTail, sechCovariance_self]
      unfold sechRegressionCoefficient
      have hp := sechRegressionFactor_ne_zero hna
      field_simp [hp]
      ring
    · exact hOld v hv

end KacLimitSet2611
