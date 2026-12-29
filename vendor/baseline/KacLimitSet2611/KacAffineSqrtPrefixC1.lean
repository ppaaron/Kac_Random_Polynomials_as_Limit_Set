import KacLimitSet2611.KacSquareRootPrefixC1
import KacLimitSet2611.KacMainWindowComparison

/-! Clip the partial sums into a uniformly bounded part and a part with a
square-root envelope, then apply the two corresponding analytic estimates. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

private theorem sum_range_successive_diff (S : ℕ → ℝ) (k : ℕ) :
    ∑ i∈range k,(S (i+1)-S i)=S k-S 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; ring

theorem kacSechEval_value_and_deriv_le_of_affine_sqrt_prefix
    {ξ : ℕ → ℝ} {n : ℕ} {U E t : ℝ} (ht : 0≤t) (hU : 0≤U) (hE : 0≤E)
    (h : ∀ k ≤ n+1, |∑ i∈range k,ξ i| ≤ U+E*Real.sqrt ((k:ℝ)+1)) :
    |kacSechEval ξ n t| ≤ 14*U*Real.exp (-t)+280*E ∧
      |deriv (kacSechEval ξ n) t| ≤ 14*U*Real.exp (-t)+280*E := by
  let S (k : ℕ) := ∑ i∈range k,ξ i
  let A (k : ℕ) := max (-U) (min U (S k))
  let B (k : ℕ) := S k-A k
  have hS₀ : S 0=0 := Finset.sum_empty
  have hA₀ : A 0=0 := by simp [A,hS₀,hU,neg_nonpos.mpr hU]
  have hB₀ : B 0=0 := by simp [B,hS₀,hA₀]
  have hA (k : ℕ) : |A k|≤U := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith only [hU]) (min_le_left _ _)⟩
  have hB (k : ℕ) (hk : k≤n+1) : |B k|≤E*Real.sqrt ((k:ℝ)+1) := by
    let L := E*Real.sqrt ((k:ℝ)+1)
    have hL : 0≤L := mul_nonneg hE (Real.sqrt_nonneg _)
    have h' := abs_le.mp (h k hk)
    change -(U+L) ≤ S k ∧ S k ≤ U+L at h'
    rcases lt_or_ge (S k) (-U) with hs | hs
    · have he : A k = -U := by
        unfold A
        rw [min_eq_right (hs.le.trans (by linarith only [hU])),max_eq_left hs.le]
      change |S k-A k| ≤ L
      rw [he]
      exact abs_le.mpr ⟨by linarith only [h'.1],by linarith only [hs,hL]⟩
    · rcases le_or_gt (S k) U with ht | ht
      · have he : A k=S k := by unfold A; rw [min_eq_right ht,max_eq_right hs]
        change |S k-A k|≤L
        rwa [he,sub_self,abs_zero]
      · have he : A k=U := by unfold A; rw [min_eq_left ht.le,max_eq_right (by linarith only [hU])]
        change |S k-A k|≤L
        rw [he]
        exact abs_le.mpr ⟨by linarith only [ht,hL],by linarith only [h'.2]⟩
  let X (i : ℕ) := A (i+1)-A i
  let Y (i : ℕ) := B (i+1)-B i
  have hX (k : ℕ) (_hk : k≤n+1) : |∑ i∈range k,X i|≤U := by
    unfold X
    simpa only [sum_range_successive_diff,hA₀,sub_zero] using hA k
  have hY (k : ℕ) (hk : k≤n+1) : |∑ i∈range k,Y i|≤E*Real.sqrt ((k:ℝ)+1) := by
    unfold Y
    simpa only [sum_range_successive_diff,hB₀,sub_zero] using hB k hk
  have hξ (i : ℕ) : ξ i=X i+Y i := by
    have hi : S (i+1)=S i+ξ i := Finset.sum_range_succ _ _
    dsimp only [X,Y,B]
    linarith only [hi]
  have hsplit : kacSechEval ξ n = kacSechEval X n + kacSechEval Y n := by
    funext z
    simp only [Pi.add_apply,kacSechEval,kacEval,hξ,add_mul,Finset.sum_add_distrib,mul_add]
  obtain ⟨hvX,hdX⟩ := kacSechEval_value_and_deriv_le_of_abs_prefix ht hU hX
  obtain ⟨hvY,hdY⟩ := kacSechEval_value_and_deriv_le_of_sqrt_prefix ht hE hY
  rw [hsplit,deriv_add (differentiable_kacSechEval X n t) (differentiable_kacSechEval Y n t)]
  exact ⟨(abs_add_le _ _).trans ((add_le_add hvX hvY).trans
    (by nlinarith only [mul_nonneg hU (Real.exp_pos (-t)).le,hE])),
    (abs_add_le _ _).trans (add_le_add hdX hdY)⟩

theorem kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix
    {ξ g : ℕ → ℝ} {n : ℕ} {U E t : ℝ} (ht : 0≤t) (hU : 0≤U) (hE : 0≤E)
    (h : ∀ k ≤ n+1, |∑ i∈range k,(ξ i-g i)| ≤ U+E*Real.sqrt ((k:ℝ)+1)) :
    |kacSechEval ξ n t-kacSechEval g n t| ≤ 14*U*Real.exp (-t)+280*E ∧
      |deriv (kacSechEval ξ n) t-deriv (kacSechEval g n) t| ≤ 14*U*Real.exp (-t)+280*E := by
  have he : kacSechEval (fun i => ξ i-g i) n = kacSechEval ξ n-kacSechEval g n := by
    funext z
    simp only [Pi.sub_apply,kacSechEval,kacEval,sub_mul,Finset.sum_sub_distrib,mul_sub]
  have hval := kacSechEval_value_and_deriv_le_of_affine_sqrt_prefix ht hU hE h
  rw [he,deriv_sub (differentiable_kacSechEval ξ n t) (differentiable_kacSechEval g n t)] at hval
  exact hval

end KacLimitSet2611

