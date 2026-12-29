import KacChapterSeven.ScaledMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ScoreMean (f : Path × Path → ℝ) (c : ℝ) :=
  Measurable f ∧ Integrable f restorations ∧ c ≤ ∫ z, f z ∂restorations

theorem ScoreMean.add {f g : Path × Path → ℝ} {c d e : ℝ}
    (hf : ScoreMean f c) (hg : ScoreMean g d) (he : e ≤ c+d) :
    ScoreMean (fun z => f z + g z) e := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
  rw [integral_add hf.2.1 hg.2.1]
  exact he.trans (add_le_add hf.2.2 hg.2.2)

theorem side_mean {u σ w m a : ℝ} {K J n : ℕ} {Y : Path}
    {F : Path × Path → Path × Path} {Z : Path × Path → Path}
    (ha : 0 < a) (hF : MeasurePreserving F restorations restorations)
    (he : ∀ v i, i ≤ n → Z v i = scaledMarks w m a Y (F v) i)
    (hp : ∀ i ∈ Finset.range J, 0.00049965 ≤ restorations.real (markFlips w m Y n σ (gridP u K i))) :
    ScoreMean (fun v => sideScore (gridY u K) J σ n (Z v)) (0.00049965*J) := by
  let A (i : ℕ) := F ⁻¹' (markFlips w m Y n σ (gridP u K i))
  let f (i : ℕ) := (A i).indicator (1 : Path × Path → ℝ)
  have hm (i : ℕ) : MeasurableSet (A i) := hF.measurable (markFlips_meas _ _ _ _ _ _)
  have hi (i : ℕ) : Integrable (f i) restorations := (integrable_const (1:ℝ)).indicator (hm i)
  have hh : (fun v => sideScore (gridY u K) J σ n (Z v)) =
      fun v => ∑ i ∈ Finset.range J, f i v := by
    ext v
    rw [score_indicator ha (he v)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : F v ∈ markFlips w m Y n σ (gridP u K i)
    · rw [indicator_of_mem h]
      exact (indicator_of_mem (show v ∈ A i from h) (1 : Path × Path → ℝ)).symm
    · rw [indicator_of_notMem h]
      exact (indicator_of_notMem (show v ∉ A i from h) (1 : Path × Path → ℝ)).symm
  rw [hh]
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => measurable_one.indicator (hm i)),
    integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply le_trans (show 0.00049965*(J:ℝ) ≤ ∑ _i ∈ Finset.range J, (0.00049965:ℝ) by
    simp [mul_comm])
  apply Finset.sum_le_sum
  intro i hi'
  unfold f
  rw [integral_indicator_one (hm i)]
  unfold A
  rw [hF.measureReal_preimage (markFlips_meas _ _ _ _ _ _).nullMeasurableSet]
  exact hp _ hi'

theorem score_mean {u v : ℝ} (hu : fraction < u) (huv : u < v) (hv : v < 1) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, K ≤ n → n < 2*K → ∀ m a b X g,
      Ambient K n m a b X → gaussianMatch K n X g → signedRootPrefix n g →
      ∀ (F : Path × Path → Path × Path), MeasurePreserving F restorations restorations →
      ∀ Z : Path × Path → Path, (∀ z i, i ≤ n →
        Z z i = scaledMarks w m a (rawBackground a b X) (F z) i) →
      ScoreMean (fun z => score (gridY u K) (gridSize u v K) n (Z z)) (0.0009993*gridSize u v K) := by
  filter_upwards [restored_flip hu hv,eventually_gt_atTop 0]
    with K h hk w hw n hn hn' m a b X g hX hm hg F hF Z he
  have hh (σ : ℝ) (hσ : |σ| = 1) :
      ScoreMean (fun z => sideScore (gridY u K) (gridSize u v K) σ n (Z z))
        (0.00049965*gridSize u v K) := by
    apply side_mean (zero_lt_one.trans_le hX.1) hF he
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h₁ := (grid_bounds huv.le hk (Nat.succ_le_of_lt hi')).1
    rw [grid_step] at h₁
    exact h w hw n hn hn' _ _ _ _ _ hX hm hg σ hσ _ h₁ (grid_bounds huv.le hk hi'.le).2
  exact (hh 1 (by norm_num)).add (hh (-1) (by norm_num)) (by linarith)

end KacChapterSeven
