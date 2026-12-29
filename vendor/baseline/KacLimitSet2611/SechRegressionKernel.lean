import KacLimitSet2611.SechFeature

/-! The one-point covariance factorization and the finite product of tanh factors. -/

namespace KacLimitSet2611

noncomputable def sechCovariance (u v : ℝ) : ℝ := (Real.cosh (u - v))⁻¹

theorem sechCovariance_comm (u v : ℝ) : sechCovariance u v = sechCovariance v u := by
  unfold sechCovariance
  rw [← Real.cosh_neg (u - v), neg_sub]

theorem sechCovariance_self (u : ℝ) : sechCovariance u u = 1 := by
  simp [sechCovariance]

theorem sechCovariance_schur (a u v : ℝ) :
    sechCovariance u v - sechCovariance u a * sechCovariance a v =
      Real.tanh (u - a) * Real.tanh (v - a) * sechCovariance u v := by
  have h := sech_geometric_identity (u - a) (v - a)
  rw [show (u - a) - (v - a) = u - v by ring, ← div_eq_mul_inv] at h
  have hn : 1 - Real.tanh (u - a) * Real.tanh (v - a) ≠ 0 := by
    have ht := (le_abs_self _).trans_lt (abs_tanh_mul_lt_one (u - a) (v - a))
    linarith
  have he := (div_eq_iff hn).mp h
  rw [sechCovariance_comm a v]
  unfold sechCovariance
  calc
    _ = (Real.cosh (u - v))⁻¹ -
        (Real.cosh (u - v))⁻¹ * (1 - Real.tanh (u - a) * Real.tanh (v - a)) := by rw [he]
    _ = _ := by ring

noncomputable def sechRegressionFactor (s : List ℝ) (u : ℝ) : ℝ :=
  (s.map (fun a => Real.tanh (u - a))).prod

theorem sechRegressionFactor_cons (a : ℝ) (s : List ℝ) (u : ℝ) :
    sechRegressionFactor (a :: s) u = Real.tanh (u - a) * sechRegressionFactor s u := rfl

theorem sechRegressionFactor_ne_zero {s : List ℝ} {u : ℝ} (hu : u ∉ s) :
    sechRegressionFactor s u ≠ 0 := by
  induction s with
  | nil => simp [sechRegressionFactor]
  | cons a s ih =>
    have hna : u ≠ a := fun h => hu (List.mem_cons.mpr (Or.inl h))
    have hns : u ∉ s := fun h => hu (List.mem_cons.mpr (Or.inr h))
    rw [sechRegressionFactor_cons]
    apply mul_ne_zero _ (ih hns)
    intro he
    have hzero : Real.tanh (u - a) = Real.tanh 0 := he.trans Real.tanh_zero.symm
    exact hna (sub_eq_zero.mp (Real.tanh_injective hzero))

noncomputable def sechRegressionCoefficient (s : List ℝ) (a u : ℝ) : ℝ :=
  (sechRegressionFactor s u / sechRegressionFactor s a) * sechCovariance u a

noncomputable def sechRegressionResidual {V : Type*} [Sub V] [SMul ℝ V]
    (s : List ℝ) (F : ℝ → V) (u : ℝ) : V :=
  match s with
  | [] => F u
  | a :: tail =>
    sechRegressionResidual tail F u -
      sechRegressionCoefficient tail a u • sechRegressionResidual tail F a

theorem sechRegressionResidual_cons {V : Type*} [Sub V] [SMul ℝ V]
    (a : ℝ) (s : List ℝ) (F : ℝ → V) (u : ℝ) :
    sechRegressionResidual (a :: s) F u =
      sechRegressionResidual s F u -
        sechRegressionCoefficient s a u • sechRegressionResidual s F a := rfl

end KacLimitSet2611
