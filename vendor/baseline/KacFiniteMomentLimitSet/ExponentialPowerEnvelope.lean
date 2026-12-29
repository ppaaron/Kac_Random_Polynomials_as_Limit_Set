import KacFiniteMomentLimitSet.GeometricRows
import KacFiniteMomentLimitSet.EnvelopeSampling

set_option autoImplicit false

/-! Appendix B.15, with an explicit absolute constant 32.
The rank proof even permits arbitrary real exponential rates. -/

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exponential_sum_power_envelope {k : ℕ} (c t : Fin k → ℝ)
    {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hαβ : α ≤ β)
    (hEnvelope : ∀ x ∈ Icc a b,
      α * x ^ (-(1 / 2 : ℝ)) ≤ |exponentialSum c t x| ∧
      |exponentialSum c t x| ≤ β * x ^ (-(1 / 2 : ℝ))) :
    Real.log (b / a) ≤ 32 * (k : ℝ) * (1 + Real.log (β / α)) := by
  let R := (α + 8 * β) / α
  let d := 4 * Real.log R
  let r := Real.exp (-d / 4)
  let s := Real.log (a / 2)
  let x (i : Fin (k + 1)) := envelopePoint s d i.val
  let w (i : Fin (k + 1)) := envelopeWeight s d i.val
  let L := exponentialSum c t
  have hβ : 0 < β := hα.trans_le hαβ
  have hB : 0 < α + 8 * β := by positivity
  have hR : 1 < R := (one_lt_div hα).mpr (by linarith)
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hd : 0 < d := mul_pos (by norm_num) (Real.log_pos hR)
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrEq : r = α / (α + 8 * β) := by
    have he : -d / 4 = -Real.log R := by dsimp [d]; ring
    change Real.exp (-d / 4) = α / (α + 8 * β)
    rw [he, Real.exp_neg, Real.exp_log hRpos]
    exact inv_div _ _
  have hRel : 2 * β * r = (α / 4) * (1 - r) := by
    rw [hrEq]
    field_simp [hB.ne']
    ring
  have hRadius : β * (2 * r / (1 - r)) = α / 4 := by
    rw [show β * (2 * r / (1 - r)) = (2 * β * r) / (1 - r) by ring]
    exact (div_eq_iff (sub_pos.mpr hr₁).ne').mpr hRel
  have hNot : ¬a * Real.exp (d * k) ≤ b := by
    intro hlong
    have hIn (i j : Fin (k + 1)) : x i + x j ∈ Icc a b :=
      envelope_sample_interval ha hd.le hlong i j
    have hUpper (i j : Fin (k + 1)) : |w i * w j * L (x i + x j)| ≤
        β * r ^ indexGap i.val j.val := by
      rcases le_total i.val j.val with hij | hji
      · have h := envelope_upper_ordered s d L i.val j.val hβ.le hij
          (hEnvelope (x i + x j) (hIn i j)).2
        simpa only [indexGap, max_eq_right hij, min_eq_left hij] using h
      · have h := envelope_upper_ordered s d L j.val i.val hβ.le hji
          (hEnvelope (x j + x i) (hIn j i)).2
        calc
          _ = |w j * w i * L (x j + x i)| := by
            congr 1
            rw [add_comm (x i) (x j)]
            ring
          _ ≤ β * r ^ (i.val - j.val) := h
          _ = _ := by simp only [indexGap, max_eq_left hji, min_eq_right hji]
    have hDiag (i : Fin (k + 1)) : α / 2 ≤ |w i * w i * L (x i + x i)| := by
      have h := (hEnvelope (x i + x i) (hIn i i)).1
      rw [show x i + x i = 2 * x i by ring] at h
      exact envelope_diagonal_lower s d L i.val hα.le h
    have hDom (i : Fin (k + 1)) :
        (∑ j ∈ Finset.univ.erase i, |w i * w j * L (x i + x j)|) <
          |w i * w i * L (x i + x i)| := by
      have hSum : (∑ j ∈ Finset.univ.erase i, |w i * w j * L (x i + x j)|) ≤ α / 4 := by
        calc
          _ ≤ ∑ j ∈ Finset.univ.erase i, β * r ^ indexGap i.val j.val :=
            Finset.sum_le_sum (fun j _ => hUpper i j)
          _ = β * ∑ j ∈ Finset.univ.erase i, r ^ indexGap i.val j.val :=
            (Finset.mul_sum _ _ _).symm
          _ ≤ β * (2 * r / (1 - r)) := mul_le_mul_of_nonneg_left
            (geometric_off_diagonal_row_sum i hr₀.le hr₁) hβ.le
          _ = _ := hRadius
      exact hSum.trans_lt ((show α / 4 < α / 2 by linarith).trans_le (hDiag i))
    exact exponential_sum_matrix_not_strictly_dominant c t x w hDom
  have hb : 0 < b := ha.trans_le hab
  have hRatio : b / a < Real.exp (d * k) :=
    (div_lt_iff₀ ha).mpr (by simpa only [mul_comm] using lt_of_not_ge hNot)
  have hLog : Real.log (b / a) < d * k := by
    have h := Real.log_lt_log (div_pos hb ha) hRatio
    rwa [Real.log_exp] at h
  have hQ : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hQpos : 0 < β / α := div_pos hβ hα
  have hRle : R ≤ 9 * (β / α) := by
    have he : R = 1 + 8 * (β / α) := by dsimp [R]; field_simp
    rw [he]
    linarith
  have hLogR : Real.log R ≤ Real.log 9 + Real.log (β / α) := by
    have h := Real.log_le_log hRpos hRle
    rwa [Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) hQpos.ne'] at h
  have hLog9 : Real.log 9 ≤ 8 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    norm_num at h ⊢
    exact h
  have hLogQ : 0 ≤ Real.log (β / α) := Real.log_nonneg hQ
  have hdBound : d ≤ 32 * (1 + Real.log (β / α)) := by
    dsimp [d]
    linarith
  have hFinal := mul_le_mul_of_nonneg_right hdBound (Nat.cast_nonneg (α := ℝ) k)
  exact hLog.le.trans (hFinal.trans_eq (by ring))

end KacFiniteMomentLimitSet
