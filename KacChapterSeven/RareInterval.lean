import KacChapterSeven.RareProfile

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem rare_interval_probability
    {m : ℕ} (hm : 0 < m) {a s η δ ε : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (htilt : deriv kacPressure s=a) (hJ : 1 < a*s-kacPressure s) (hJ' : a*s-kacPressure s < 2)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+a/m)+δ ≤ ε/8) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℤ,
      let J := a*s-kacPressure s
      (K:ℝ)^(1-J-3*ε)/lagCost J ≤
        gaussianBilateralMeasure.real (⋃ i : Fin K,
          centeredCountProfileEvent (gaussianDegreeCenteredZeroCount (n+(i.val:ℤ))) m
            (gaussianBlockWindow K) a η) := by
  filter_upwards [rare_profile_estimates hm ha hs htilt hJ' hη hδ hε hslack]
    with K hK n
  dsimp only at hK ⊢
  let J := a*s-kacPressure s
  let x : ℝ := Real.log (K:ℝ)
  let E (p : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount p) m (gaussianBlockWindow K) a η
  obtain ⟨hK,hmarg,hjoint⟩ := hK
  have hKp : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast hK)
  apply rare_block_success hK (fun i => E (n+(i.val:ℤ)))
    (fun i => measurableSet_centeredCountProfileEvent (measurable_gaussianDegreeCenteredZeroCount _) _ _ _ _)
      hJ
  · intro i
    rw [Real.rpow_def_of_pos hKp,mul_comm]
    exact (hmarg _).1
  · intro i
    rw [Real.rpow_def_of_pos hKp,mul_comm]
    apply (hmarg _).2.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hx
  · intro i j hij
    let h := j.val-i.val
    have hi : i.val < j.val := hij
    have hh : 0 < h := Nat.sub_pos_of_lt hi
    have hhK : h < K := (Nat.sub_le _ _).trans_lt j.isLt
    have he : (n+(i.val:ℤ))+(h:ℤ)=n+(j.val:ℤ) := by dsimp only [h]; omega
    have hb := hjoint (n+(i.val:ℤ)) h hh hhK
    rw [he] at hb
    apply hb.trans_eq
    rw [Real.rpow_def_of_pos hKp,Real.rpow_def_of_pos (Nat.cast_pos.mpr hh),←Real.exp_add]
    congr 1
    dsimp only [x,h,J]
    ring

end KacChapterSeven
