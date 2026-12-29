import KacLimitSet2611.FiniteKacEndpointDisk
import Mathlib.Data.Set.Card.Arithmetic

/-! Geometric boxes covering the edge adjacent to 1, with sample
points uniformly separated on the scale of the smallest box. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def finiteKacEndpointScale (n j : ℕ) : ℝ :=
  (4/3:ℝ)^j/((n:ℝ)+1)

noncomputable def finiteKacEndpointWidth (n j : ℕ) : ℝ :=
  if j=0 then finiteKacEndpointScale n 0 else finiteKacEndpointScale n j/4

noncomputable def finiteKacEndpointBox (n j : ℕ) : Set ℝ :=
  Icc (1-finiteKacEndpointScale n j) (1-finiteKacEndpointScale n j+finiteKacEndpointWidth n j)

noncomputable def finiteKacEndpointSample (n j m : ℕ) (i : Fin m) : ℝ :=
  1-finiteKacEndpointScale n j+finiteKacEndpointWidth n j*((i.val:ℝ)/((m:ℝ)+1))

theorem finiteKacEndpointScale_pos (n j : ℕ) : 0 < finiteKacEndpointScale n j := by
  unfold finiteKacEndpointScale
  positivity

theorem finiteKacEndpointScale_mono (n : ℕ) : Monotone (finiteKacEndpointScale n) := by
  intro i j hij
  unfold finiteKacEndpointScale
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)

private theorem finiteKacEndpointWidth_lower (n j : ℕ) :
    1/(4*((n:ℝ)+1)) ≤ finiteKacEndpointWidth n j := by
  have h := finiteKacEndpointScale_mono n (Nat.zero_le j)
  have hzero : finiteKacEndpointScale n 0 = 1/((n:ℝ)+1) := by simp [finiteKacEndpointScale]
  rw [hzero] at h
  unfold finiteKacEndpointWidth
  split_ifs with hj
  · rw [hzero]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · calc
      _ = (1/((n:ℝ)+1))/4 := by rw [div_div,mul_comm (((n:ℝ)+1))]
      _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

theorem finiteKacEndpointSample_mem (n j m : ℕ) (i : Fin m) :
    finiteKacEndpointSample n j m i ∈ finiteKacEndpointBox n j := by
  have hw : 0 ≤ finiteKacEndpointWidth n j := (by positivity : 0≤1/(4*((n:ℝ)+1))).trans
    (finiteKacEndpointWidth_lower n j)
  have hi : (i.val:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by
    exact_mod_cast (show i.val ≤ m+1 by omega))
  refine ⟨?_,?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hw (by positivity))
  · exact add_le_add_right (mul_le_of_le_one_right hw hi) _

theorem finiteKacEndpointSample_gap (n j m : ℕ) {i k : Fin m} (hik : i < k) :
    1/(4*((n:ℝ)+1)*((m:ℝ)+1)) ≤ finiteKacEndpointSample n j m k-finiteKacEndpointSample n j m i := by
  have hd : (1:ℝ) ≤ (k.val:ℝ)-(i.val:ℝ) := by
    have h : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show i.val+1≤k.val from hik)
    linarith
  have hwidth := finiteKacEndpointWidth_lower n j
  have hw := (by positivity : 0≤1/(4*((n:ℝ)+1))).trans hwidth
  calc
    _ = (1/(4*((n:ℝ)+1)))*(1/((m:ℝ)+1)) := by rw [one_div_mul_one_div]
    _ ≤ finiteKacEndpointWidth n j*(((k.val:ℝ)-(i.val:ℝ))/((m:ℝ)+1)) :=
      mul_le_mul hwidth (div_le_div_of_nonneg_right hd (by positivity)) (by positivity) hw
    _ = _ := by unfold finiteKacEndpointSample; ring

theorem finiteKacEndpointBox_zero (n : ℕ) :
    finiteKacEndpointBox n 0 = Icc (1-1/((n:ℝ)+1)) 1 := by
  unfold finiteKacEndpointBox finiteKacEndpointWidth
  simp [finiteKacEndpointScale]

theorem finiteKacEndpointBox_succ (n j : ℕ) :
    finiteKacEndpointBox n (j+1) = Icc (1-finiteKacEndpointScale n (j+1)) (1-finiteKacEndpointScale n j) := by
  unfold finiteKacEndpointBox finiteKacEndpointWidth
  rw [if_neg (Nat.succ_ne_zero j)]
  congr 1
  unfold finiteKacEndpointScale
  rw [pow_succ]
  ring

theorem finiteKacEndpointBox_subset (n M j : ℕ) (hj : j ≤ M) :
    finiteKacEndpointBox n j ⊆ Icc (1-finiteKacEndpointScale n M) 1 := by
  cases j with
  | zero =>
    rw [finiteKacEndpointBox_zero]
    have h := finiteKacEndpointScale_mono n hj
    exact Icc_subset_Icc (sub_le_sub_left (by simpa only [finiteKacEndpointScale,pow_zero] using h) _) le_rfl
  | succ j =>
    rw [finiteKacEndpointBox_succ]
    exact Icc_subset_Icc (sub_le_sub_left (finiteKacEndpointScale_mono n hj) _)
      (sub_le_self _ (finiteKacEndpointScale_pos n j).le)

theorem finiteKacEndpointBox_cover {n M : ℕ} {x : ℝ} (hx : x ∈ Icc (1-finiteKacEndpointScale n M) 1) :
    ∃ j ≤ M, x ∈ finiteKacEndpointBox n j := by
  induction M with
  | zero => exact ⟨0,le_rfl,by simpa only [finiteKacEndpointBox_zero,finiteKacEndpointScale,pow_zero] using hx⟩
  | succ M ih =>
    by_cases h : 1-finiteKacEndpointScale n M ≤ x
    · obtain ⟨j,hj,hxj⟩ := ih ⟨h,hx.2⟩
      exact ⟨j,hj.trans (Nat.le_succ M),hxj⟩
    · exact ⟨M+1,le_rfl,by rw [finiteKacEndpointBox_succ]; exact ⟨hx.1,(lt_of_not_ge h).le⟩⟩

theorem finiteKacEndpoint_positive_count_le {n M : ℕ} {ξ : ℕ → ℝ} (hξ : ξ 0 ≠ 0) :
    {x | x ∈ Icc (1-finiteKacEndpointScale n M) 1 ∧ kacEval ξ n x=0}.ncard ≤
      ∑ j : Fin (M+1), {x | x ∈ finiteKacEndpointBox n j ∧ kacEval ξ n x=0}.ncard := by
  let S (j : Fin (M+1)) := {x | x ∈ finiteKacEndpointBox n j ∧ kacEval ξ n x=0}
  have hset : {x | x ∈ Icc (1-finiteKacEndpointScale n M) 1 ∧ kacEval ξ n x=0} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (M+1))), S j := by
    rintro x ⟨hx,hz⟩
    obtain ⟨j,hj,hj'⟩ := finiteKacEndpointBox_cover hx
    exact mem_iUnion₂.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,Finset.mem_univ _,hj',hz⟩
  have hf : (⋃ j ∈ (Finset.univ : Finset (Fin (M+1))), S j).Finite := by
    apply (Polynomial.finite_setOf_isRoot (kacPolynomial_ne_zero_of_constant (n := n) hξ)).subset
    intro x hx
    obtain ⟨j,_,h⟩ := mem_iUnion₂.mp hx
    change (kacPolynomial ξ n).eval x=0
    rw [kacPolynomial_eval]
    exact h.2
  exact (Set.ncard_le_ncard hset hf).trans (Finset.set_ncard_biUnion_le _ _)

theorem kacEval_small_of_finiteKacEndpointBox_roots {n j k : ℕ} {ξ : ℕ → ℝ} {H : ℝ}
    (hs : finiteKacEndpointScale n j ≤ 1) (hH : 0 ≤ H) (hξ : ξ 0 ≠ 0)
    (hpartial : ∀ l ≤ n+1, |∑ i ∈ Finset.range l, ξ i| ≤ H)
    (hk : k ≤ {x | x ∈ finiteKacEndpointBox n j ∧ kacEval ξ n x=0}.ncard)
    {y : ℝ} (hy : y ∈ finiteKacEndpointBox n j) :
    |kacEval ξ n y| ≤ (4*Real.exp 1*H)*(1/2:ℝ)^k := by
  cases j with
  | zero =>
    rw [finiteKacEndpointBox_zero] at hk hy
    exact kacEval_small_of_final_endpoint_box_roots hH hξ hpartial hk hy
  | succ j =>
    have he : finiteKacEndpointBox n (j+1) = Icc
        (1-finiteKacEndpointScale n (j+1)) (1-finiteKacEndpointScale n (j+1)+finiteKacEndpointScale n (j+1)/4) := by
      unfold finiteKacEndpointBox finiteKacEndpointWidth
      rw [if_neg (Nat.succ_ne_zero _)]
    rw [he] at hk hy
    exact kacEval_small_of_endpoint_box_roots (finiteKacEndpointScale_pos _ _) hs hH hξ hpartial hk hy

end KacLimitSet2611
