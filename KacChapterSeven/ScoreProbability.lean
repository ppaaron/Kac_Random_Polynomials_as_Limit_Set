import KacChapterSeven.ScoreAverage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem score_positive_prob {f : Path × Path → ℝ} {J : ℕ}
    (hm : ScoreMean f (0.0019986*J)) (hb : ∀ z, f z ≤ 4*J) (hj : 0 < J) :
    0.0000001 ≤ restorations.real {z | 0.0019982*J < f z} := by
  let A := {z | 0.0019982*J < f z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm.1
  have h : ∀ z, f z ≤ 0.0019982*J + 4*J*A.indicator (1 : Path × Path → ℝ) z := by
    intro z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,Pi.one_apply,mul_one]
      exact (hb _).trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hz,mul_zero,add_zero]
      exact le_of_not_gt hz
  have hh := integral_mono hm.2.1 ((integrable_const _).add
    (((integrable_const _).indicator hA).const_mul _)) h
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (((integrable_const _).indicator hA).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator_one hA] at hh
  change _ ≤ restorations.real A
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by positivity)
  linarith only [hm.2.2,hh]

def ampleScore (u v : ℝ) (K n : ℕ) (w m a : ℝ) (Y : Path) :=
  {z | 0.0019982*gridSize u v K <
    totalScore (gridY u K) (gridSize u v K) n (scaledMarks w m a Y z)}

theorem ample_score {u v : ℝ} (hu : fraction < u) (huv : u < v) (hv : v < 1) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, K ≤ n → n < 2*K → ∀ m a b X g ε,
      Ambient K n m a b X → backgroundClose K X g → bothGuard ε n g →
      0.0000001 ≤ restorations.real (ampleScore u v K n w m a (rawBackground a b X)) := by
  filter_upwards [score_mean hu huv hv,(tendsto_log_natCast_atTop.const_mul_atTop
    (show 0 < 500*(v-u) by linarith)).eventually (eventually_ge_atTop 1)]
    with K h hk w hw n hn hn' m a b X g ε hX hm hg
  obtain ⟨hf,hb⟩ := hm.both hn'
  let Y := rawBackground a b X
  let Z := scaledMarks w m a Y
  have h₁ := h w hw n hn hn' m a b X _ hX hf hg.1.2 id (MeasurePreserving.id _)
    Z (fun _ _ _ => rfl)
  have hrev : Ambient K n m a b (reverseKacCoefficients n X) :=
    ⟨hX.1,hX.2.1,hX.2.2.1,fun i _ => hX.2.2.2 (n-i) (Nat.sub_le n i)⟩
  have h₂ := h w hw n hn hn' m a b _ _ hrev hb hg.2.2 _ (reverseMarks_preserving n)
    (fun z => reverseKacCoefficients n (Z z)) (fun z _ hi => reverseMarks_apply hi w m a Y z)
  have ht : ScoreMean (fun z => totalScore (gridY u K) (gridSize u v K) n (Z z))
      (0.0019986*gridSize u v K) := h₁.add h₂ (by linarith)
  exact score_positive_prob ht (fun z => (score_range _ _ _ (Z z)).2) (Nat.floor_pos.mpr hk)

theorem score_nonzero {y : Path} {J n : ℕ} {X : Path} (h : 0 < totalScore y J n X) :
    ∃ i ≤ n, X i ≠ 0 := by
  by_contra! hx
  have hz (Z : Path) (hZ : ∀ i ≤ n, Z i = 0) : score y J n Z = 0 := by
    have he (σ : ℝ) (t : ℝ) : (kacPolynomial (signedKacCoefficients σ Z) n).eval t = 0 := by
      rw [kacPolynomial_eval,kacEval]
      apply Finset.sum_eq_zero
      intro i hi
      rw [signedKacCoefficients,hZ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_zero,zero_mul]
    simp [score,sideScore,flipScore,he]
  rw [totalScore,hz X hx,hz (reverseKacCoefficients n X) (fun i _ => hx _ (Nat.sub_le n i)),add_zero] at h
  exact (lt_irrefl _ h)

end KacChapterSeven
