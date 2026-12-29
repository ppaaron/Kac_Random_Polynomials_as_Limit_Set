import KacChapterSeven.RunnerMass

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem refresh_positive {x : Path} (hx : ∀ i, 0 < x i) {y : ℝ} (hy : 0 < y)
    (i : ℕ) : ∀ j, 0 < Function.update x i y j := by
  intro j
  by_cases h : j=i
  · rw [h,Function.update_self]; exact hy
  · rw [Function.update_of_ne h]; exact hx j

theorem refresh_opponent {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s.erase j) (w x : Path) (y : ℝ) :
    Function.update x i y ∈ raceWin s w j ↔
      x ∈ raceWin (s.erase i) w j ∧ w i * raceTime w j x < y := by
  have hji := (Finset.mem_erase.mp hi).1.symm
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨hkj,hki,hk'⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ s by
        simpa only [Finset.mem_erase] using hk
      have hv := h k (Finset.mem_erase.mpr ⟨hkj,hk'⟩)
      rwa [Function.update_of_ne hji,Function.update_of_ne hki] at hv
    · have hv := h i hi
      rwa [Function.update_of_ne hji,Function.update_self] at hv
  · rintro ⟨hh,hy⟩ k hk
    rw [Function.update_of_ne hji]
    by_cases h : k=i
    · rw [h,Function.update_self]; exact hy
    · rw [Function.update_of_ne h]
      exact hh k (by simp only [Finset.mem_erase] at hk ⊢; exact ⟨hk.1,h,hk.2⟩)

theorem refresh_runner {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s.erase j)
    (D : ℕ) (w x : Path) (y : ℝ) :
    runner D w j i (Function.update x i y) = ratioTerm D (w i*raceTime w j x) y := by
  simp only [runner,raceTime,Function.update_self,Function.update_of_ne (Finset.mem_erase.mp hi).1.symm]

theorem refresh_mass {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s.erase j)
    (D : ℕ) (w x : Path) (y : ℝ) :
    runnerMass D s w j (Function.update x i y) = runnerMass D (s.erase i) w j x +
      runner D w j i (Function.update x i y) := by
  unfold runnerMass
  rw [←Finset.sum_erase_add _ _ hi,Finset.erase_right_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  simp only [runner,raceTime,Function.update_of_ne hki,Function.update_of_ne
    (Finset.mem_erase.mp hi).1.symm]

end KacChapterSeven
