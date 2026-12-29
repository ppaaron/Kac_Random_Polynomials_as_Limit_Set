import KacChapterSeven.DeepTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem tail_after_cut {N n : ℕ} {u : Path} {A t r : ℝ}
    (hA : 1 < A) (hu : moderate A u n) (hr : r ∈ Icc 0 (slowRadius A))
    (ht : |t| ≤ r^2) :
    |kacEval u n t - (∑ j ∈ Finset.range (min (n+1) N), u j * t^j)| ≤ r^N * A^6 := by
  let S := Finset.range (n+1) \ Finset.range (min (n+1) N)
  rw [kacEval,← Finset.sum_sdiff_eq_sub (Finset.range_mono (min_le_left _ _))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h₁ := hr.1
  have h₂ : r ≤ 1 := hr.2.trans (sub_le_self _ (by positivity))
  have hsub (i : ℕ) (hi : i ∈ S) : i ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_disk_sum hA hu hr S hsub)
    (pow_nonneg h₁ N))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hil := Finset.mem_sdiff.mp hi
  have hn : N ≤ i := by
    have h := mt Finset.mem_range.mpr hil.2
    have h' := Finset.mem_range.mp hil.1
    omega
  rw [abs_mul,abs_pow]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) ht i
  rw [← pow_mul,two_mul,pow_add] at hpow
  calc
    _ ≤ |u i| * (r^i * r^i) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ ≤ ((i:ℝ)+1)*|u i| * (r^N * r^i) := mul_le_mul
      (le_mul_of_one_le_left (abs_nonneg _) (by simp))
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₁ h₂ hn) (by positivity))
      (by positivity) (by positivity)
    _ = _ := by ring

theorem mark_tail_small {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ i ∈ deep k, byLayer w ∈ ordinaryGood L m i →
      ∀ n : ℕ, ∀ t : ℝ, |t| = markSample L (byLayer w) i →
      |kacEval (byDegree b w) n t -
        (∑ j ∈ Finset.range (min (n+1) (horizon m k i)), byDegree b w j * t^j)| ≤ 1/10 := by
  have hl : 30 ≤ L := by linarith
  filter_upwards [deep_coefficient_envelope hp hl] with w hw
  filter_upwards [hw,horizon_power hp hl] with k hk hv
  intro i hi hg n t ht
  have hm := all_scales hp (by linarith) i
  have hh := deep_radius hL hm hg
  exact (tail_after_cut (N := horizon m k i) (by linarith) (hk i hi n) hh.2
    (ht.le.trans hh.1)).trans (hv i hi)

end KacChapterSeven
