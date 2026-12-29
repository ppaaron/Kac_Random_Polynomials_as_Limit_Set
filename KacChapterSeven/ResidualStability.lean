import KacChapterSeven.SparseDichotomy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def transitionLevel (Q : ℕ) (T : ℝ) := ((Q:ℝ)+3)*Real.log T

theorem transitionLevel_bounds {Q : ℕ} {T : ℝ} (ht : 16 ≤ T) :
    2 ≤ transitionLevel Q T ∧
    Real.exp (-transitionLevel Q T) ≤ fineError Q T/16 ∧
    2*T^2+1 < Real.exp (transitionLevel Q T) := by
  have hp : 0 < T := by linarith
  have ho : 1 ≤ T := by linarith
  have h₁ : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hp]
    linarith [Real.exp_one_lt_d9]
  have he : Real.exp (transitionLevel Q T) = T^Q * T^3 := by
    rw [transitionLevel,←pow_add,show (Q:ℝ)+3 = ((Q+3:ℕ):ℝ) by push_cast; rfl,
      Real.exp_nat_mul,Real.exp_log hp]
  refine ⟨?_,?_,?_⟩
  · unfold transitionLevel
    nlinarith [(Nat.cast_nonneg (α:=ℝ) Q)]
  · rw [Real.exp_neg,he,fineError]
    field_simp
    exact ht.trans (le_self_pow₀ ho (by decide : 3 ≠ 0))
  rw [he]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ho))
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg T)]

theorem small_residual_jet {X Y F : ℝ → ℝ} {u δ : ℝ} (hδ : 0 < δ)
    (hx : DifferentiableAt ℝ X u) (hy : DifferentiableAt ℝ Y u)
    (h : JetClose (X+Y) F u (δ/16))
    (h₁ : |Y u| ≤ δ/16) (h₂ : |deriv Y u| ≤ δ/16) :
    JetClose X F u (δ/4) := by
  have hs : JetClose X (X+Y) u (δ/16) := by
    unfold JetClose
    rw [Pi.add_apply,deriv_add hx hy]
    simpa only [sub_add_cancel_left,abs_neg] using And.intro h₁ h₂
  exact (hs.trans h).mono (by linarith)

theorem stable_window {T a : ℝ} (ha : 1 ≤ a) (hT : 16 ≤ T)
    {Q : ℕ} {x : Path} (hX : x ∉ jetTest a (gapMesh Q T) (fineError Q T))
    (hd : x ∉ gapNormBad a (T^2)) {f Y : ℝ → ℝ} (hf : Continuous f)
    (hy : Differentiable ℝ Y) (hw : weakOrStrong Y (transitionLevel Q T) a)
    (he : ∀ u ∈ clockWindow a, JetClose (clockProcess x + Y) f u (fineError Q T/16)) :
    {u | u ∈ clockWindow a ∧ f u = 0}.ncard ≤ gaussianIntervalZeroCount a (a+1) x := by
  have ht : 0 < T := by linarith
  have hδ : 0 < fineError Q T := by unfold fineError; positivity
  obtain ⟨_,h₁,h₂⟩ := transitionLevel_bounds (Q:=Q) hT
  rcases hw with hs|hs
  · apply le_of_eq
    refine gap_cell_stability ha ht hX hd hf ?_
    intro u hu
    exact small_residual_jet hδ (clockProcess_deriv _ _).differentiableAt (hy _) (he _ hu)
      ((hs _ hu).1.le.trans h₁) ((hs _ hu).2.le.trans h₁)
  have h₃ : fineError Q T ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ T))
  have hz : {u | u ∈ clockWindow a ∧ f u = 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu,hf'⟩
    have h₄ := (he u hu).1
    rw [hf',sub_zero,Pi.add_apply] at h₄
    have h₅ := (clockProcess_size (clockWindow_image (zero_le_one.trans ha) hu) hd).1
    have h₆ := abs_sub (clockProcess x u + Y u) (clockProcess x u)
    rw [add_sub_cancel_left] at h₆
    linarith only [hs u hu,h₂,h₃,h₄,h₅,h₆]
  rw [hz,ncard_empty]
  exact Nat.zero_le _

end KacChapterSeven
