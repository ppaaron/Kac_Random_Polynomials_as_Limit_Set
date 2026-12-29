import KacLimitSet2611.GaussianRegressionDerivative

/-! Differentiating the sech regression in L² gives its residual derivative
covariance and its orthogonality to the observations. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace KacLimitSet2611

noncomputable def gaussianRegressionDerivL2 (s : List ℝ) (u : ℝ) :
    Lp ℝ 2 gaussianCoefficientMeasure :=
  deriv (gaussianRegressionL2 s) u

theorem differentiableAt_gaussianRegressionL2 (s : List ℝ) (u : ℝ) :
    DifferentiableAt ℝ (gaussianRegressionL2 s) u := by
  induction s with
  | nil => exact (hasDerivAt_gaussianSechL2 u).differentiableAt
  | cons a s ih =>
    exact ih.sub ((analyticAt_sechRegressionCoefficient s a u).differentiableAt.smul
      (differentiableAt_const (gaussianRegressionL2 s a)))

theorem gaussianRegressionDerivL2_cons (a : ℝ) (s : List ℝ) (u : ℝ) :
    gaussianRegressionDerivL2 (a :: s) u =
      gaussianRegressionDerivL2 s u -
        deriv (sechRegressionCoefficient s a) u • gaussianRegressionL2 s a := by
  have h := (differentiableAt_gaussianRegressionL2 s u).hasDerivAt.sub
    ((analyticAt_sechRegressionCoefficient s a u).differentiableAt.hasDerivAt.smul
      (hasDerivAt_const u (gaussianRegressionL2 s a)))
  simpa only [gaussianRegressionDerivL2, smul_zero, zero_add, add_zero] using h.deriv

theorem gaussianRegressionL2_mem_submodule
    (P : Submodule ℝ (Lp ℝ 2 gaussianCoefficientMeasure)) (s : List ℝ)
    (hs : ∀ a ∈ s, gaussianSechL2 a ∈ P) (u : ℝ) (hu : gaussianSechL2 u ∈ P) :
    gaussianRegressionL2 s u ∈ P := by
  induction s generalizing u with
  | nil => exact hu
  | cons a s ih =>
    have htail : ∀ v ∈ s, gaussianSechL2 v ∈ P :=
      fun v hv => hs v (List.mem_cons.mpr (Or.inr hv))
    have ha := ih htail a (hs a (List.mem_cons_self ..))
    rw [gaussianRegressionL2_cons]
    exact P.sub_mem (ih htail u hu) (P.smul_mem _ ha)

theorem gaussianSechDerivL2_sub_regressionDeriv_mem_submodule
    (P : Submodule ℝ (Lp ℝ 2 gaussianCoefficientMeasure)) (s : List ℝ)
    (hs : ∀ a ∈ s, gaussianSechL2 a ∈ P) (u : ℝ) :
    gaussianSechDerivL2 u - gaussianRegressionDerivL2 s u ∈ P := by
  induction s with
  | nil =>
    change gaussianSechDerivL2 u - deriv gaussianSechL2 u ∈ P
    rw [(hasDerivAt_gaussianSechL2 u).deriv, sub_self]
    exact P.zero_mem
  | cons a s ih =>
    have htail : ∀ v ∈ s, gaussianSechL2 v ∈ P :=
      fun v hv => hs v (List.mem_cons.mpr (Or.inr hv))
    have ha := gaussianRegressionL2_mem_submodule P s htail a (hs a (List.mem_cons_self ..))
    rw [gaussianRegressionDerivL2_cons, sub_sub_eq_add_sub, add_comm (gaussianSechDerivL2 u),
      add_sub_assoc, add_comm]
    exact P.add_mem (ih htail) (P.smul_mem _ ha)

theorem gaussianRegressionDerivL2_inner_observation (s : List ℝ) (hs : s.Nodup)
    (u v : ℝ) (hv : v ∈ s) :
    ⟪gaussianRegressionDerivL2 s u, gaussianSechL2 v⟫ = 0 := by
  have h := (differentiableAt_gaussianRegressionL2 s u).hasDerivAt.inner ℝ
    (hasDerivAt_const u (gaussianSechL2 v))
  have he : (fun t => ⟪gaussianRegressionL2 s t, gaussianSechL2 v⟫) = fun _ => 0 :=
    funext (fun t => gaussianRegressionL2_inner_observation s hs t v hv)
  rw [he] at h
  simpa only [gaussianRegressionDerivL2, inner_zero_right, zero_add, deriv_const] using h.deriv.symm

private theorem differentiableAt_sechCovariance_left (u v : ℝ) :
    DifferentiableAt ℝ (fun t => sechCovariance t v) u := by
  unfold sechCovariance
  exact ((hasDerivAt_sech_reciprocal (u - v)).comp u (h := fun t : ℝ => t - v)
    ((hasDerivAt_id u).sub_const v)).differentiableAt

private theorem hasDerivAt_regressionFactor_mul_at_site {s : List ℝ} {u : ℝ} (hu : u ∈ s)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g u) :
    HasDerivAt (fun t => sechRegressionFactor s t * g t)
      (sechRegressionFactor (s.erase u) u * g u) u := by
  have h := (analyticAt_sechRegressionFactor s u).differentiableAt.hasDerivAt.mul hg.hasDerivAt
  simpa only [sechRegressionFactor_deriv_at_site hu, sechRegressionFactor_at_site hu,
    zero_mul, add_zero, zero_add] using h

theorem gaussianRegressionDerivL2_inner_residual (s : List ℝ) (hs : s.Nodup)
    (u v : ℝ) (hu : u ∈ s) :
    ⟪gaussianRegressionDerivL2 s u, gaussianRegressionL2 s v⟫ =
      sechRegressionFactor (s.erase u) u * sechRegressionFactor s v * sechCovariance u v := by
  have h := (differentiableAt_gaussianRegressionL2 s u).hasDerivAt.inner ℝ
    (hasDerivAt_const u (gaussianRegressionL2 s v))
  have he : (fun t => ⟪gaussianRegressionL2 s t, gaussianRegressionL2 s v⟫) =
      fun t => sechRegressionFactor s t * (sechRegressionFactor s v * sechCovariance t v) :=
    funext (fun t => (gaussianRegressionL2_inner s hs t v).trans (mul_assoc _ _ _))
  rw [he] at h
  have hg : DifferentiableAt ℝ (fun t => sechRegressionFactor s v * sechCovariance t v) u :=
    (differentiableAt_sechCovariance_left u v).const_mul _
  simpa only [gaussianRegressionDerivL2, inner_zero_right, zero_add, mul_assoc] using
    h.deriv.symm.trans (hasDerivAt_regressionFactor_mul_at_site hu hg).deriv

theorem gaussianRegressionDerivL2_inner_at_sites (s : List ℝ) (hs : s.Nodup)
    (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) :
    ⟪gaussianRegressionDerivL2 s u, gaussianRegressionDerivL2 s v⟫ =
      sechRegressionFactor (s.erase u) u * sechRegressionFactor (s.erase v) v * sechCovariance u v := by
  have h := (hasDerivAt_const v (gaussianRegressionDerivL2 s u)).inner ℝ
    (differentiableAt_gaussianRegressionL2 s v).hasDerivAt
  have he : (fun t => ⟪gaussianRegressionDerivL2 s u, gaussianRegressionL2 s t⟫) =
      fun t => sechRegressionFactor (s.erase u) u * (sechRegressionFactor s t * sechCovariance t u) := by
    funext t
    rw [gaussianRegressionDerivL2_inner_residual s hs u t hu, sechCovariance_comm u t, mul_assoc]
  rw [he] at h
  have htarget := (hasDerivAt_regressionFactor_mul_at_site hv
    (differentiableAt_sechCovariance_left v u)).const_mul (sechRegressionFactor (s.erase u) u)
  simpa only [gaussianRegressionDerivL2, inner_zero_left, add_zero, sechCovariance_comm v u,
    mul_assoc] using h.deriv.symm.trans htarget.deriv

end KacLimitSet2611
