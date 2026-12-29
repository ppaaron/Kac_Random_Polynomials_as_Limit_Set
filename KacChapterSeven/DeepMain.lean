import KacChapterSeven.DeepExceptional

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem before_earlier {m b : Path} {L : ℝ} {k i N : ℕ} {w : MarkTable}
    (hw : w ∉ deepFailure m b L k i) (hN : N ≤ horizon m k i)
    {t : ℝ} (ht : |t| ≤ 1) :
    |∑ j ∈ Finset.range N, clusterPrefix b k (w j) * t^j| ≤ layerLevel L b i / 10 := by
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |t| = t := by
    rcases le_total 0 t with h|h
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩
  let X := fun j => σ^j * clusterPrefix b k (w j)
  have hx (j : ℕ) (hj : j ≤ N) : |∑ l ∈ Finset.range j, X l| ≤ layerLevel L b i / 10 := by
    by_contra! hh
    apply hw
    right
    rcases hσ with h|h
    · subst σ; exact Or.inl ⟨j,hj.trans hN,hh.le⟩
    · subst σ; exact Or.inr ⟨j,hj.trans hN,hh.le⟩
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

theorem marked_approximation {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ i ∈ deep k, byLayer w ∈ ordinaryGood L m i →
      ∀ n : ℕ, 10000 * m i ≤ n → ∀ t : ℝ, |t| = markSample L (byLayer w) i →
      |kacEval (byDegree b w) n t - firstContribution b (byLayer w) i t| ≤ 0.6 * layerLevel L b i := by
  have hL' : 30 ≤ L := by linarith
  have hm := all_scales hp (by linarith)
  filter_upwards [deep_success hp hL,mark_tail_small hp hL,
    (byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with w hw ht hv
  filter_upwards [hw,ht,eventually_ge_atTop 5,
    (Real.tendsto_exp_atTop.comp width_growth).eventually (eventually_ge_atTop 10000)]
    with k hk ht' h₁ h₂
  intro i hi hg n hn t he
  let N := min (n+1) (horizon m k i)
  have hN : firstIndex (byLayer w i) < N := by
    have hj := (position_info hg.1).2.2
    apply lt_min
    · exact Nat.lt_succ_of_le (Nat.cast_le.mp (by linarith only [hj,hn] :
        (firstIndex (byLayer w i):ℝ) ≤ n))
    · have h : 10000*m i ≤ (horizon m k i:ℝ) :=
        (mul_le_mul_of_nonneg_right h₂ (zero_le_two.trans (hm i))).trans
          (by rw [mul_comm]; exact Nat.le_ceil _)
      exact Nat.cast_lt.mp (by linarith only [hj,h] :
        (firstIndex (byLayer w i):ℝ) < horizon m k i)
  have htail := ht' i hi hg n t he
  rw [before_later (hk i hi) (min_le_right _ _) t] at htail
  have hy : |t| ≤ 1 := he.le.trans (radMark_bounds (by linarith : 0 < L) _).2.le
  have hpre := before_earlier (hk i hi) (min_le_right (n+1) _) hy
  have hcluster := cluster_concentration hp hL hv (deep_ordinary hi)
    (deep_min_scale hp hL' h₁ hi) hg hN he
  have hl := deep_positive hp hL hi
  rw [abs_le] at htail hpre hcluster ⊢
  unfold N at hcluster
  constructor <;> linarith only [htail.1,htail.2,hpre.1,hpre.2,hcluster.1,hcluster.2,hl]

end KacChapterSeven
