import Mathlib

/-! A closed interval grid controls a function from grid values and a
uniform derivative bound. The grid has k+1 points including both ends. -/
open Set

namespace KacLimitSet2611

noncomputable def intervalSampleGrid {k : ℕ} (a b : ℝ) (i : Fin (k+1)) : ℝ :=
  a+(b-a)*(i.val:ℝ)/(k:ℝ)

theorem intervalSampleGrid_mem {k : ℕ} (hk : 0 < k) {a b : ℝ} (hab : a≤b) (i : Fin (k+1)) :
    intervalSampleGrid a b i∈Icc a b := by
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hi : (i.val:ℝ)≤(k:ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  have h : (b-a)*(i.val:ℝ)/(k:ℝ)≤b-a := by
    apply (div_le_iff₀ hK).mpr
    exact mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab)
  have h₀ : 0≤(b-a)*(i.val:ℝ)/(k:ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) hK.le
  exact ⟨by dsimp [intervalSampleGrid]; linarith only [h₀],
    by dsimp [intervalSampleGrid]; linarith only [h]⟩

theorem exists_intervalSampleGrid_close {k : ℕ} (hk : 0 < k) {a b x : ℝ} (hab : a < b)
    (hx : x∈Icc a b) :
    ∃ i : Fin (k+1), |x-intervalSampleGrid a b i|≤(b-a)/(k:ℝ) := by
  let s := (x-a)*(k:ℝ)/(b-a)
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hB : 0 < b-a := sub_pos.mpr hab
  have hs₀ : 0 ≤ s :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hK.le) hB.le
  have hs₁ : s ≤ (k:ℝ) := by
    unfold s
    apply (div_le_iff₀ hB).mpr
    rw [mul_comm (k:ℝ) (b-a)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx.2]) hK.le
  let n := ⌊s⌋₊
  have hn : (n:ℝ) ≤ s := Nat.floor_le hs₀
  have hn' : s<(n:ℝ)+1 := Nat.lt_floor_add_one s
  have hnk : n ≤ k := Nat.cast_le.mp (hn.trans hs₁)
  let i : Fin (k+1) := ⟨n,Nat.lt_succ_of_le hnk⟩
  refine ⟨i,?_⟩
  have he : x-intervalSampleGrid a b i=((b-a)/(k:ℝ))*(s-(n:ℝ)) := by
    change x-(a+(b-a)*(n:ℝ)/(k:ℝ))=_
    unfold s
    field_simp [hK.ne',hB.ne']
    ring
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn))]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hn']) (by positivity)).trans_eq (mul_one _)

theorem abs_le_on_Icc_of_intervalSampleGrid {k : ℕ} (hk : 0 < k) {a b R B : ℝ}
    (hab : a < b) {f g : ℝ → ℝ} (hf : ∀ x∈Icc a b,HasDerivAt f (g x) x)
    (hB : 0 ≤ B) (hD : ∀ x∈Icc a b,|g x|≤ B)
    (hG : ∀ i : Fin (k+1),|f (intervalSampleGrid a b i)|≤ R) (x : ℝ) (hx : x∈Icc a b) :
    |f x|≤ R+B*((b-a)/(k:ℝ)) := by
  obtain ⟨i,hi⟩ := exists_intervalSampleGrid_close hk hab hx
  let y := intervalSampleGrid a b i
  have hy : y∈Icc a b := intervalSampleGrid_mem hk hab.le i
  have hdiff : |f x-f y|≤ B*|x-y| := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hf t ht).differentiableAt)
      (fun t ht => by rw [(hf t ht).deriv,Real.norm_eq_abs]; exact hD t ht) hy hx
    simpa only [Real.norm_eq_abs] using h
  have hR : |f y|≤ R := hG i
  calc
    _ = |f x-f y+f y| := by rw [sub_add_cancel]
    _ ≤ |f x-f y|+|f y| := abs_add_le _ _
    _ ≤ B*((b-a)/(k:ℝ))+R := add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hi hB)) hR
    _ = _ := add_comm _ _

end KacLimitSet2611

