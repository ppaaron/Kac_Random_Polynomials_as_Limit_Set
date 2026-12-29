import KacChapterSeven.BudgetRecovery

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem recovered.congr {K n M : ℕ} {X Y Z : Path} (h : recovered K n M X Y)
    (hM : M ≤ n) (he : ∀ i ≤ n, Z i = Y i) : recovered K n M X Z := by
  refine ⟨fun i hi => by rw [he _ hi]; exact h.1 _ hi,?_⟩
  apply le_trans _ h.2
  apply Finset.sum_le_sum
  intro i hi
  rw [he i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hM)]

theorem clock_coin_regular : ∀ᵐ z ∂restorations, (∀ i, 0 < z.1 i) ∧ (∀ i, |z.2 i|=1) :=
  ((measurePreserving_fst (μ:=clocks) (ν:=coins)).quasiMeasurePreserving.ae clocks_positive).and
    ((measurePreserving_snd (μ:=clocks) (ν:=coins)).quasiMeasurePreserving.ae all_coin_abs)

theorem simultaneous_marks {r u v : ℝ} (hr : 0.99 < r) (hr' : r < fraction)
    (hu : fraction < u) (huv : u < v) (hv : v < 1) (m : ℝ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, K ≤ n → n < 2*K → ∀ a b X g ε,
      Ambient K n m a b X → backgroundClose K X g → bothGuard ε n g →
      0.00000008 ≤ restorations.real
        {z | z ∈ ampleScore u v K n w m a (rawBackground a b X) ∧
          fullyRecovered K n (powerCount r K) X (scaledMarks w m a (rawBackground a b X) z)} := by
  filter_upwards [ample_score hu huv hv,budget_recovery hr hr' m,
    budget_failure_small hr hr' (by norm_num : (0:ℝ)<0.00000001),
    short_cut_size (by linarith : 1/2 < r) (hr'.trans (by norm_num [fraction]))]
    with K h ha hb hc w hw n hn hn' a b X g ε hX hm hg
  let E := budgetFailure K n (powerCount r K) w
  let A := ampleScore u v K n w m a (rawBackground a b X)
  let F : Set (Path × Path) := Prod.fst ⁻¹' E
  let G := reverseMarks n ⁻¹' F
  have hf : MeasurePreserving Prod.fst restorations clocks := measurePreserving_fst
  have hE : MeasurableSet E := budgetFailure_meas _ _ _ _
  have hF : restorations.real F ≤ 0.00000001 := by
    rw [show restorations.real F = _ from hf.measureReal_preimage hE.nullMeasurableSet]
    exact hb w hw n hn'
  have hG : restorations.real G ≤ 0.00000001 :=
    ((reverseMarks_preserving n).measureReal_preimage
      (hf.measurable hE).nullMeasurableSet).trans_le hF
  have hl : 0.00000008 ≤ restorations.real (A \ (F ∪ G)) := by
    apply le_trans _ (difference_lower _ _)
    have ht : 0.0000001 ≤ restorations.real A := h w hw n hn hn' m a b X g ε hX hm hg
    linarith only [ht,hF,hG,measureReal_union_le (μ:=restorations) F G]
  apply hl.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clock_coin_regular,(reverseMarks_preserving n).quasiMeasurePreserving.ae
    clock_coin_regular] with z hz hz' hmem
  have ham := hmem.1
  have hne := score_nonzero (lt_of_le_of_lt (by positivity) (show
    0.0019982*gridSize u v K < totalScore (gridY u K) (gridSize u v K) n
      (scaledMarks w m a (rawBackground a b X) z) from ham))
  have hrev : Ambient K n m a b (reverseKacCoefficients n X) :=
    ⟨hX.1,hX.2.1,hX.2.2.1,fun i _ => hX.2.2.2 (n-i) (Nat.sub_le n i)⟩
  refine ⟨ham,hne,ha w hw n hn _ _ _ hX z hz.1 hz.2 (fun h => hmem.2 (Or.inl h)),?_⟩
  exact (ha w hw n hn _ _ _ hrev _ hz'.1 hz'.2 (fun h => hmem.2 (Or.inr h))).congr
    (hc.1.trans hn) (fun _ hi => reverseMarks_apply hi _ _ _ _ _)

end KacChapterSeven
