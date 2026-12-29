import KacChapterSeven.RowAbel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

def rowPrice (L A H : ℝ) (n d : ℕ) :=
  (3+4*(d:ℝ)) * rowDecay L H * (2*rowFactor L A n)

theorem damped_row_block {m b : Path} {L A σ H t x : ℝ} {w : MarkTable} {n J a u : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hn : 3 ≤ n)
    (ht : 0 < t) (ht' : t ≤ 1) (hw : w ∉ localFailure L A n m b) (hσ : |σ| = 1)
    (hj : J-1 ≤ a) (hu : u < 2*J) (hn' : u ≤ n+1) {P : ℝ[X]}
    (hf : ∀ i ∈ Finset.Ico a u,
      √((i:ℝ)+1) * |dampedPolynomial P x i| ≤ 4*Real.exp (-H/2-t*i/16)) :
    |∑ i ∈ Finset.Ico a u, dampedPolynomial P x i * rowTerm m b σ w i| ≤
      rowPrice L A H n P.natDegree * scaleSD m b t⁻¹ := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b t⁻¹
  have hj' : 0 < J := by omega
  let D := scaleSD m b J * √(J:ℝ)
  have hd : 0 < D := mul_pos (scaleSD_pos hm _ _) (by positivity)
  have hdec : 0 < rowDecay L H := by unfold rowDecay; positivity
  have hfa := rowFactor_pos hn L hA
  have hallow : 0 ≤ localAllowance L A n m b J := by
    rw [localAllowance_eq]
    exact mul_nonneg hfa.le hd.le
  have h₁ : ∀ i ∈ Finset.Ico a u, |dampedPolynomial P x i| ≤ rowDecay L H * scaleSD m b t⁻¹ / D := by
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).1
    exact (le_div_iff₀ hd).mpr (damped_row_size hp hL ht ht' (by omega : J ≤ i+1) (hf i hi))
  apply (damped_abel (by positivity) (by positivity) h₁
    (fun k hk hk' => local_subinterval hw hσ hj hk.le (hk'.trans_lt hu) (hk'.trans hn') hallow)).trans
  rw [localAllowance_eq,rowPrice]
  change _ * (2*(rowFactor L A n*D)) ≤ _
  exact le_of_eq (by field_simp)

theorem dyadic_rows {f : Path} {a b N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hN : b < 2^N)
    (hf : ∀ J i j : ℕ, a ≤ i → j ≤ b → J-1 ≤ i → j < 2*J →
      |∑ l ∈ Finset.Ico i j, f l| ≤ B) :
    |∑ l ∈ Finset.Ico a b, f l| ≤ N*B := by
  suffices ∀ k : ℕ, |∑ l ∈ Finset.Ico a (min b (2^k-1)), f l| ≤ k*B by
    simpa only [min_eq_left (by omega : b ≤ 2^N-1)] using this N
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let r := min b (2^k-1)
    let s := min b (2^(k+1)-1)
    have hs : s < 2*2^k := by unfold s; rw [pow_succ]; have := Nat.two_pow_pos k; omega
    have he : |∑ i ∈ Finset.Ico (max a r) s, f i| ≤ B := by
      by_cases hb : b ≤ 2^k-1
      · rw [show r = b from min_eq_left hb,Finset.Ico_eq_empty_of_le
          ((min_le_left _ _).trans (le_max_right _ _)),Finset.sum_empty,abs_zero]
        exact hB
      exact hf (2^k) _ _ (le_max_left _ _) (min_le_left _ _)
        (by unfold r; omega) hs
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases ha : a ≤ r
    · rw [max_eq_right ha] at he
      have hrs : r ≤ s := by unfold r s; rw [pow_succ]; omega
      rw [←Finset.sum_Ico_consecutive f ha hrs]
      exact (abs_add_le _ _).trans (add_le_add ih he)
    rw [max_eq_left (not_le.mp ha).le] at he
    exact he.trans (le_add_of_nonneg_left (by positivity))

end KacChapterSeven
