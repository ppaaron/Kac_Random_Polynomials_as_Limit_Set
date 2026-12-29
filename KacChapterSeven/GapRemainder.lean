import KacChapterSeven.GapDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem disk_tail_bound {L γ : ℝ} (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) :
    ∀ᶠ k in atTop, slowRadius (gapDisk L γ k) ^ bandRight L γ k * gapDisk L γ k ^ 6 ≤ 1 := by
  have hl : 0 < L := by linarith
  have hsmall := (width_damped hγ).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/(300*L) by positivity))
  filter_upwards [hsmall] with k hk
  have hw := width_pos k
  have h₁ : 2*upperSite L γ k ≤ 20*L*width k^2 := by
    unfold upperSite
    have hv := (cluster_time_bounds hL k).2
    rw [show k+2=k+1+1 from rfl,cluster_time_next] at hv
    linarith only [hv,mul_pos hγ hw,mul_pos (show 0 < 4.1+4*L by linarith) (width_pos (k+1))]
  have h₂ : gapDisk L γ k ≤ Real.exp (10+20*L*width k^2) := by
    rw [gapDisk,Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp 10]) (Real.exp_le_exp.mpr h₁)
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hq := gap_site_lower hL hγ hg k
  let q := upperSite L γ k
  have hr : 0 ≤ slowRadius (gapDisk L γ k) :=
    (disk_inclusion (q := q) (u := 0) (by rw [abs_zero]; exact (hq.1.trans_le hq.2).le)).1.1
  have hu : slowRadius (gapDisk L γ k) ≤ Real.exp (-(Real.exp (-2*q)/2)) := by
    rw [gapDisk,slowRadius_exp]
    exact Real.one_sub_le_exp_neg _
  refine (mul_le_mul (pow_le_pow_left₀ hr hu _) (pow_le_pow_left₀
    (zero_lt_one.trans (disk_big hL hγ hg k)).le h₂ 6) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)] at hk
  push_cast
  have hh : 1 ≤ width k ^ 2 := one_le_pow₀ (width_ge k)
  unfold q
  linarith only [hk,band_decay L γ k,hh,mul_le_mul_of_nonneg_left hh hl.le,hL]

theorem degree_reaches {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hγ : 0 < γ) {k n : ℕ} (hn : m (firstLayer (k+1)) ≤ (n:ℝ)) : bandRight L γ k ≤ n := by
  rw [cluster_time_eq hp] at hn
  exact Nat.ceil_le.mpr ((Real.exp_le_exp.mpr
    (sub_le_self _ (mul_pos hγ (width_pos k)).le)).trans hn)

theorem band_remainder {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ n : ℕ, m (firstLayer (k+1)) ≤ n →
      ∀ u : ℝ, |u| ≤ upperSite L γ k →
        |kacEval (byDegree b w) n (Real.tanh u) - bandValue b L γ k w (Real.tanh u)| ≤
          1 + barrier L γ m b k := by
  filter_upwards [gapDisk_envelope hp hL hγ hg,band_success hp hL hγ hg] with w hw hs
  filter_upwards [hw,hs,disk_tail_bound hL hγ hg] with k hk hsk ht
  intro n hn u hu
  obtain ⟨hr,hx⟩ := disk_inclusion hu
  have he := (tail_after_cut (N := bandRight L γ k) (disk_big hL hγ hg k)
    (hk n) hr hx).trans ht
  rw [min_eq_right ((degree_reaches hp hγ hn).trans (Nat.le_succ n))] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he
    (band_cut hL hg hsk (Real.abs_tanh_lt_one u).le))

end KacChapterSeven
