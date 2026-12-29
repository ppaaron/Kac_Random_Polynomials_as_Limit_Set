import KacChapterSeven.RatioSlice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def raceTime (w : Path) (j : ℕ) (x : Path) := x j / w j

def runner (D : ℕ) (w : Path) (j i : ℕ) (x : Path) :=
  ratioTerm D (w i * raceTime w j x) (x i)

def runnerMass (D : ℕ) (s : Finset ℕ) (w : Path) (j : ℕ) (x : Path) :=
  ∑ i ∈ s.erase j, runner D w j i x

def raceError (D : ℕ) (s : Finset ℕ) (w : Path) (L : ℝ) (j : ℕ) :=
  raceWin s w j ∩ {x | 1-L ≤ runnerMass D s w j x}

theorem raceError_meas (D : ℕ) (s : Finset ℕ) (w : Path) (L : ℝ) (j : ℕ) :
    MeasurableSet (raceError D s w L j) := by
  apply (raceWin_meas _ _ _).inter
  apply measurableSet_le measurable_const
  unfold runnerMass runner ratioTerm raceTime
  fun_prop

theorem runner_nonneg {w x : Path} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (D j i : ℕ) :
    0 ≤ runner D w j i x :=
  ratio_nonneg D (mul_nonneg (hw i).le (div_pos (hx j) (hw j)).le) (hx i).le

theorem runner_le {w x : Path} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i)
    {s : Finset ℕ} {j i : ℕ} (h : x ∈ raceWin s w j) (hi : i ∈ s.erase j) (D : ℕ) :
    runner D w j i x ≤ 1 :=
  ratio_le_one D (mul_nonneg (hw i).le (div_pos (hx j) (hw j)).le) (h i hi)

theorem time_integrable (w : Path) (j k : ℕ) :
    Integrable (fun x => raceTime w j x ^ k) clocks := by
  simpa only [raceTime,div_pow] using (race_clock_integrable j k).div_const (w j^k)

theorem runner_integrable {w : Path} (hw : ∀ i, 0 < w i) {s : Finset ℕ} {j i : ℕ}
    (hi : i ∈ s.erase j) (D k : ℕ) :
    IntegrableOn (fun x => raceTime w j x ^ k * runner D w j i x) (raceWin s w j) clocks := by
  apply (time_integrable w j k).integrableOn.mono'
  · apply Measurable.aestronglyMeasurable
    unfold runner ratioTerm raceTime
    fun_prop
  · filter_upwards [ae_restrict_of_ae clocks_positive,ae_restrict_mem (raceWin_meas s w j)]
      with x hx hg
    have ht : 0 < raceTime w j x := div_pos (hx j) (hw j)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _)
      (runner_nonneg hw hx _ _ _))]
    exact mul_le_of_le_one_right (by positivity) (runner_le hw hx hg hi D)

theorem mass_integrable {w : Path} (hw : ∀ i, 0 < w i) (s : Finset ℕ) (D j k : ℕ) :
    IntegrableOn (fun x => raceTime w j x ^ k * runnerMass D s w j x) (raceWin s w j) clocks := by
  simp only [runnerMass,Finset.mul_sum]
  exact integrable_finset_sum _ (fun i hi => runner_integrable hw hi D k)

end KacChapterSeven
