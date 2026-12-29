import KacChapterSeven.RunnerSlice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

set_option maxHeartbeats 600000 in
theorem compare_runner {D : ℕ} (hD : 0 < D) {w : Path} (hw : ∀ i, 0 < w i)
    {s : Finset ℕ} {j i : ℕ} (hi : i ∈ s.erase j) (k : ℕ)
    {E : Set Path} (hE : MeasurableSet E) (hsub : E ⊆ raceWin s w j)
    {L : Path → ℝ} (hL : IntegrableOn (fun x => raceTime w j x ^ (k+1) * L x)
      (raceWin s w j) clocks)
    (hparam : ∀ x : Path, (∀ k, 0 < x k) → ∃ l : ℝ, 0 ≤ l ∧
       ∀ y > 0, l ≤ L (Function.update x i y) ∧
       (Function.update x i y ∈ E → 1-l ≤ runner D w j i (Function.update x i y))) :
    (∫ x in E, raceTime w j x ^ k * runner D w j i x ∂clocks) ≤
      (w i / D) * ∫ x in raceWin s w j, raceTime w j x ^ (k+1) * L x ∂clocks := by
  let f (x : Path) := raceTime w j x ^ k * runner D w j i x
  let g (x : Path) := w i / D * (raceTime w j x ^ (k+1) * L x)
  have hf : IntegrableOn f E clocks := (runner_integrable hw hi _ _).mono_set hsub
  have hg : IntegrableOn g (raceWin s w j) clocks := hL.const_mul _
  rw [←integral_const_mul,← integral_indicator hE,←integral_indicator (raceWin_meas _ _ _)]
  apply refresh_compare i (hf.integrable_indicator hE) (hg.integrable_indicator (raceWin_meas _ _ _))
  intro x hx hint
  have ht : 0 < raceTime w j x := div_pos (hx j) (hw j)
  have ht' (y : ℝ) : raceTime w j (Function.update x i y) = raceTime w j x := by
    unfold raceTime
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1.symm]
  by_cases hh : x ∈ raceWin (s.erase i) w j
  · obtain ⟨l,hl,h⟩ := hparam x hx
    apply ratio_slice hD (mul_pos (hw i) ht) hl (pow_pos ht k) hint
    · intro y hy
      by_cases he : Function.update x i y ∈ E
      · have hu := (h y hy).2 he
        rw [refresh_runner hi] at hu
        refine Or.inr ⟨((refresh_opponent hi w x y).mp (hsub he)).2,hu,?_⟩
        dsimp only
        rw [Set.indicator_of_mem he]
        dsimp only [f]
        rw [ht',refresh_runner hi]
      · exact Or.inl (Set.indicator_of_notMem he _)
    · intro y hy
      by_cases he : w i*raceTime w j x < y
      · rw [Set.indicator_of_mem (show y ∈ Ioi (w i*raceTime w j x) from he),
          Set.indicator_of_mem ((refresh_opponent hi w x y).mpr ⟨hh,he⟩)]
        dsimp only [g]
        rw [ht']
        apply le_trans _ (mul_le_mul_of_nonneg_left (h y hy).1
          (show 0 ≤ w i / D * raceTime w j x ^ (k+1) from
            mul_nonneg (div_nonneg (hw i).le (by positivity)) (by positivity)) |>.trans_eq
              (mul_assoc _ _ _))
        rw [pow_succ]
        apply le_of_eq
        ring
      · rw [Set.indicator_of_notMem (show y ∉ Ioi (w i*raceTime w j x) from he),
          Set.indicator_of_notMem (mt (refresh_opponent hi w x y).mp (fun h => he h.2))]
  · apply le_of_eq
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have he : Function.update x i y ∉ raceWin s w j :=
      fun h => hh ((refresh_opponent hi w x y).mp h).1
    dsimp only
    rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (fun h => he (hsub h))]

end KacChapterSeven
