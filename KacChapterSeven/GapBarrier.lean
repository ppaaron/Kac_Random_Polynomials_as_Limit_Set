import KacChapterSeven.GapAverage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem abel_before_cut {b : Path} {k N : ℕ} {w : MarkTable} {H : ℝ}
    (hw : w ∉ earlyCross b k N H 1 ∪ earlyCross b k N H (-1))
    {t : ℝ} (ht : |t| ≤ 1) :
    |∑ j ∈ Finset.range N, clusterPrefix b k (w j) * t^j| ≤ H := by
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |t| = t := by
    rcases le_total 0 t with h|h
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩
  let X := fun j => σ^j * clusterPrefix b k (w j)
  have hx (j : ℕ) (hj : j ≤ N) : |∑ l ∈ Finset.range j, X l| ≤ H := by
    by_contra! hh
    apply hw
    rcases hσ with h|h
    · subst σ; exact Or.inl ⟨j,hj,hh.le⟩
    · subst σ; exact Or.inr ⟨j,hj,hh.le⟩
  rcases Nat.eq_zero_or_pos N with h|h
  · subst N
    simpa using hx 0 le_rfl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hy := abs_kacEval_le_of_abs_prefix ⟨abs_nonneg t,ht⟩ hx
  apply le_trans _ hy
  apply le_of_eq
  congr 1
  unfold kacEval X
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (σ^j),mul_assoc,← mul_pow,he]

def barrier (L γ : ℝ) (m b : Path) (k : ℕ) :=
  sd m b (k+1) * Real.exp ((gapStart L k + γ*width k)/2)

theorem barrier_pos {m : Path} (hm : ∀ i, 2 ≤ m i) (L γ : ℝ) (b : Path) (k : ℕ) :
    0 < barrier L γ m b k :=
  mul_pos (zero_lt_one.trans_le (sd_large hm _ _)) (Real.exp_pos _)

theorem early_barrier {m b : Path} {L σ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (γ : ℝ) (k : ℕ) (hσ : |σ| = 1) :
    (tableLaw m).real (earlyCross b (k+1) (bandLeft L k) (barrier L γ m b k) σ) ≤
      2 * Real.exp (-(γ*width k)) := by
  have hd := barrier_pos (all_scales hp (by linarith)) L γ b k
  apply (earlyCross_prob hp hL (k+1) _ hd hσ).trans
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (bandLeft_size hL k) (sq_nonneg _))
  rw [barrier,mul_pow,← Real.exp_nat_mul]
  have he : Real.exp (-(γ*width k)) *
      Real.exp (↑(2:ℕ) * ((gapStart L k + γ*width k)/2)) = Real.exp (gapStart L k) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [← he]
  exact le_of_eq (by ring)

theorem late_barrier {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hg : γ < L) (k : ℕ) :
    (tableLaw m).real (laterMark k (bandRight L γ k)) ≤
      4 * Real.exp (-(γ*width k)) := by
  apply (laterMark_prob hp hL k _).trans
  rw [cluster_time_eq hp,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_right (bandRight_size hL hg k) (by norm_num))
  rw [sub_eq_add_neg,Real.exp_add]
  exact le_of_eq (by ring)

end KacChapterSeven
