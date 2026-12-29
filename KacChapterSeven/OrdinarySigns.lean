import KacChapterSeven.WitnessRoots

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def retainedPairs (L : ℝ) (d v : ℕ) := (Finset.range (lastCluster L v)).biUnion (retained d)

theorem retained_disjoint (d N : ℕ) :
    (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (retained d) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro t hi hj
  exact hij ((layerIn_cluster (retained_in_block _ _ _ hi).1).symm.trans
    (layerIn_cluster (retained_in_block _ _ _ hj).1))

theorem witnesses_eq_sum (L : ℝ) (G : ℕ → Set MarkColumns) (d v : ℕ) (w : MarkColumns) :
    witnesses L G d v w = ∑ i ∈ retainedPairs L d v, pairWitness G i w := by
  rw [retainedPairs,Finset.sum_biUnion (retained_disjoint _ _)]
  rfl

theorem pair_alternates {L : ℝ} {m b : Path} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {d v i : ℕ} (hi : i ∈ retainedPairs L d v) : b i * b (i+1) < 0 := by
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  let j := i - firstLayer k
  have he : firstLayer k + j = i := by unfold j; omega
  have hj : j+1 < k+1 := by unfold j; omega
  have hv := (hp.2 k).2.2.1
  have h₁ := hv j (by omega)
  have h₂ := hv (j+1) hj
  rw [he] at h₁
  rw [← add_assoc,he,pow_succ] at h₂
  have hr : b (i+1) = -(Real.exp L) * b i := by rw [h₁,h₂]; ring
  have hm := all_scales hp (by linarith)
  have hsd : 0 < prefixSD m b (firstLayer k) := zero_lt_one.trans_le (sd_large hm b k)
  have hq : 0 < m (firstLayer k) := by linarith [hm (firstLayer k)]
  have hn : b i ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr (Real.exp_pos _).ne')) (Real.exp_pos _).ne') hsd.ne')
        (Real.sqrt_pos.mpr hq).ne'
  rw [hr,show b i * (-Real.exp L * b i) = -Real.exp L * (b i)^2 by ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (sq_pos_of_ne_zero hn)

def PreservesSign (P : Polynomial ℝ) (b y : Path) (w : MarkColumns) (i : ℕ) :=
  ∃ j, w i ∈ firstHit j ∧ 0 < b i * P.eval (y i) ∧
    0 < ((-1:ℝ)^j*b i) * P.eval (-y i)

theorem sameHitParity {w : MarkColumns} {i j p q : ℕ} (hh : w ∈ likeParity i j)
    (hp : w i ∈ firstHit p) (hq : w j ∈ firstHit q) :
    (-1:ℝ)^p * (-1:ℝ)^q = 1 := by
  have h₁ : w ∈ parityEvent i ↔ Even p := firstEven_iff hp
  have h₂ : w ∈ parityEvent j ↔ Even q := firstEven_iff hq
  rcases hh with hh|hh
  · rw [(h₁.mp hh.1).neg_one_pow,(h₂.mp hh.2).neg_one_pow,one_mul]
  · have a := Nat.not_even_iff_odd.mp (mt h₁.mpr hh.1)
    have b := Nat.not_even_iff_odd.mp (mt h₂.mpr hh.2)
    rw [a.neg_one_pow,b.neg_one_pow]
    norm_num

theorem flip_of_preserves {P : Polynomial ℝ} {b y : Path} {w : MarkColumns} {i : ℕ}
    (ha : b i * b (i+1) < 0)
    (h₁ : PreservesSign P b y w i) (h₂ : PreservesSign P b y w (i+1)) :
    P.eval (y i) * P.eval (y (i+1)) < 0 ∧
      (w ∈ likeParity i (i+1) → P.eval (-y i) * P.eval (-y (i+1)) < 0) := by
  obtain ⟨p,hp,hp',hp''⟩ := h₁
  obtain ⟨q,hq,hq',hq''⟩ := h₂
  have h (x y : ℝ) (hc : 0 < b i * b (i+1) * (x*y)) : x*y < 0 := by
    by_contra! hh
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha.le hh) hc
  constructor
  · apply h
    rw [mul_mul_mul_comm]
    exact mul_pos hp' hq'
  intro hh
  have hv := mul_pos hp'' hq''
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((-1:ℝ)^p),sameHitParity hh hp hq,one_mul] at hv
  exact h _ _ hv

end KacChapterSeven
