import KacChapterSeven.RaceBasic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem race_sum_pos {s : Finset ℕ} {w : Path} (hw : ∀ i, 0 < w i) {j : ℕ} (hj : j ∈ s) :
    0 < ∑ i ∈ s, w i :=
  Finset.sum_pos (fun i _ => hw i) ⟨j,hj⟩

theorem race_moment {s : Finset ℕ} {w : Path} (hw : ∀ i, 0 < w i) {j : ℕ} (hj : j ∈ s)
    (k : ℕ) :
    (∫ x in raceWin s w j, (x j / w j)^k ∂clocks) =
      w j / (∑ i ∈ s, w i) ^ (k+1) * k.factorial := by
  let f (x : Path) := (x j / w j)^k
  have hf : Integrable f clocks := by
    simpa only [f,div_pow] using (race_clock_integrable j k).div_const (w j ^ k)
  have hi := hf.indicator (raceWin_meas s w j)
  rw [← integral_indicator (raceWin_meas _ _ _)]
  apply (refresh_outer j (ν:=markExp) hi).trans
  let a := (∑ i ∈ s.erase j, w i) / w j
  have hp := hw j
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg (fun i _ => (hw i).le)) hp.le
  have he (z : ℝ) (hz : 0 < z) :
      (∫ x, (raceWin s w j).indicator f (Function.update x j z) ∂clocks) =
        (z^k * Real.exp (-(a*z))) / w j^k := by
    have hfun : (fun x => (raceWin s w j).indicator f (Function.update x j z)) =
        (raceTest (s.erase j) w (z/w j)).indicator (fun _ => (z/w j)^k) := by
      funext x
      by_cases hx : x ∈ raceTest (s.erase j) w (z/w j)
      · rw [Set.indicator_of_mem ((refresh_win s w x j z).mpr hx),Set.indicator_of_mem hx]
        simp only [f,Function.update_self]
      · rw [Set.indicator_of_notMem (mt (refresh_win s w x j z).mp hx),Set.indicator_of_notMem hx]
    rw [hfun,integral_indicator_const _ (raceTest_meas _ _ _),
      raceTest_law _ hw (by positivity),smul_eq_mul,div_pow,show
        (∑ i ∈ s.erase j, w i)*(z/w j)=a*z by unfold a; ring]
    ring
  apply (integral_congr_ae (μ:=markExp) (markExp_positive.mono he)).trans
  rw [integral_div,markExp_laplace k ha]
  have hs := race_sum_pos hw hj
  have heq : a+1=(∑ i ∈ s, w i)/w j := by
    unfold a
    rw [←Finset.sum_erase_add _ w hj,add_div,div_self hp.ne']
  rw [heq,one_div,inv_div,div_pow,pow_succ (w j)]
  field_simp

theorem win_prob {s : Finset ℕ} {w : Path} (hw : ∀ i, 0 < w i) {j : ℕ} (hj : j ∈ s) :
    clocks.real (raceWin s w j) = w j / ∑ i ∈ s, w i := by
  simpa using race_moment hw hj 0

end KacChapterSeven
