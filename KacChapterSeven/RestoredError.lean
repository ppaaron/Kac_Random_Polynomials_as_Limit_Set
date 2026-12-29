import KacChapterSeven.ClockHits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def rawBackground (a b : ℝ) (x : Path) : Path := fun i => a*x i+b

theorem restored_error {x u X : Path} {n : ℕ} {w m a b t H : ℝ}
    (hu : ∀ i, |u i|=1) (ht : |t| ≤ 1)
    (hY : ∀ i ≤ n, |rawBackground a b X i| ≤ H) :
    |kacEval (restored w m (rawBackground a b X) (x,u)) n t -
      kacEval (injected w (x,u)) n t - a*kacEval X n t| ≤
      ((n:ℝ)+1)*|b-m| + (H+1)*hitMass n w x := by
  let Y := rawBackground a b X
  let R := restored w m Y (x,u)
  let I := injected w (x,u)
  let f (i : ℕ) := R i*t^i-I i*t^i-a*(X i*t^i)
  have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      |f i| ≤ |b-m|+(H+1)*(if x i ≤ w then 1 else 0) := by
    have he : f i = (b-m+correction w Y (x,u) i)*t^i := by
      unfold f R I
      rw [restored_split,show Y i = a*X i+b from rfl]
      ring
    rw [he,abs_mul,abs_pow]
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)).trans
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    unfold correction
    dsimp only
    split_ifs
    · rw [abs_neg,mul_one]
      exact (abs_add_le _ _).trans (add_le_add (hY i (by simp at hi; omega)) (hu i).le)
    · simp
  unfold kacEval
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs f _).trans
  apply (Finset.sum_le_sum h).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  simp only [Nat.cast_add,Nat.cast_one,hitMass]

theorem restored_sign {n K : ℕ} {w m a b p z σ H B : ℝ} {X g : Path}
    (hm : gaussianMatch K n X g) (hg : signedRootPrefix n g)
    (hY : ∀ i ≤ n, |rawBackground a b X i| ≤ H) (hH : 0 ≤ H)
    (hw : 0 < w) (hp : 0 < p) (hp' : p < 1) (hσ : |σ|=1)
    (hz : z ≤ w)
    (hc : |a| * abelCost K n + Real.sqrt p*(((n:ℝ)+1)*|b-m|+(H+1)*B) <
      Real.sqrt p*(signReserve*markAmplitude w z)) :
    winnerGivesSign (n+1) p z σ {x | B ≤ hitMass n w x}
      (fun v => kacEval (restored w m (rawBackground a b X) v) n (σ*markPoint p)) := by
  intro x hB hx u hu j hj _ ht hmass
  let t := σ*markPoint p
  let R := kacEval (restored w m (rawBackground a b X) (x,u)) n t
  let I := kacEval (injected w (x,u)) n t
  let D := a*kacEval X n t
  let s := σ^j*u j
  have h₁ : signReserve*markAmplitude w z < I*s :=
    injected_dominance hx hu hw hp hp' hσ hz hj ht hmass
  have hs : |s|=1 := by unfold s; rw [abs_mul,abs_pow,hσ,one_pow,one_mul,hu]
  have ht' : |t| ≤ 1 := by
    obtain ⟨h₀,h,_⟩ := markPoint_bounds hp hp'
    unfold t
    rw [abs_mul,hσ,one_mul,abs_of_pos h₀]
    exact h.trans (sub_le_self _ hp.le)
  have h₂ : |R-I-D| ≤ ((n:ℝ)+1)*|b-m|+(H+1)*B :=
    (restored_error hu ht' hY).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_of_not_ge hB) (by positivity)))
  have h₃ : Real.sqrt p*|D| ≤ |a| * abelCost K n := by
    unfold D
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (match_eval hm hg hσ hp hp') (abs_nonneg _)
  have h₄ : |(R-I)*s| < signReserve*markAmplitude w z := by
    rw [abs_mul,hs,mul_one]
    apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg p)
    apply lt_of_le_of_lt _ hc
    have h₅ : |R-I| ≤ |D|+|R-I-D| := by
      linarith only [abs_sub_abs_le_abs_sub (R-I) D]
    apply (mul_le_mul_of_nonneg_left h₅ (Real.sqrt_nonneg _)).trans
    rw [mul_add]
    exact add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
  change 0 < R*s
  rw [sub_mul] at h₄
  linarith only [h₁,(abs_lt.mp h₄).1]

end KacChapterSeven
