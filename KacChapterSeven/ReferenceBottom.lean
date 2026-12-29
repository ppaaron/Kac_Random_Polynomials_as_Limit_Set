import KacChapterSeven.ReferenceFamily

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def bottomFailure (m : Path) (M i r₀ : ℕ) :=
  {w : MarkTable | refCount m M i (nearbyDepth r₀) w ≤ 2*r₀}

def baseDepth (M r₀ d u : ℕ) := min (referenceDepth M (d+u)) (nearbyDepth r₀)

variable {m b : Path} {M n k i r₀ : ℕ} {L : ℝ}

theorem bottom_flag (m : Path) (M i r₀ : ℕ) :
    FlagWindow (i-nearbyDepth r₀) (i+nearbyDepth r₀+1) (bottomFailure m M i r₀) := by
  refine ⟨referenceSites m M i (nearbyDepth r₀),?_,?_⟩
  · intro x y he
    simp only [bottomFailure,mem_setOf_eq,refCount,occupied_eq he]
  intro p hp
  rw [Finset.mem_Ico,(layerSites_mem.mp hp).1]
  omega

theorem bottom_tail (hp : InwardParameters L m b) (g : GroupScale L n i k r₀)
    (hc : 1/(r₀:ℝ)^1000 ≤ refPoint M) (hd : (M:ℝ) ≤ Real.log r₀) :
    (tableLaw m).real (bottomFailure m M i r₀) ≤ Real.exp (-((r₀:ℝ)^2)) := by
  let S := referenceSites m M i (nearbyDepth r₀)
  have hr : (3:ℝ) ≤ r₀ := by exact_mod_cast g.base
  have he : 256*(r₀:ℝ)^2 ≤ Real.exp (4.1*((nearbyDepth r₀:ℝ)-M)) := by
    have hu : 256 ≤ Real.exp 8 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1) 8
      rw [←Real.exp_nat_mul] at hh
      norm_num at hh
      exact hh
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg (r₀:ℝ))).trans ?_
    have h₀ : (0:ℝ) < r₀ := by linarith
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_exp,Nat.cast_ofNat]
    unfold nearbyDepth
    linarith only [Nat.le_ceil (100*Real.log r₀),g.log_base,hd]
  have hm : 4*(r₀:ℝ)^2 ≤ flagMass m S := by
    unfold S
    linarith only [he,g.refMass hp (le_refl (nearbyDepth r₀)) hc]
  have hs : 4*(2*(r₀:ℝ)) ≤ flagMass m S := by nlinarith
  have ha : bottomFailure m M i r₀ = {w | ((occupied S w).card:ℝ) ≤ 2*r₀} := by
    ext w
    simp only [bottomFailure,refCount,mem_setOf_eq,S]
    norm_cast
  rw [ha]
  exact (occupied_lower (all_scales hp (by linarith [g.large])) S hs).trans
    (Real.exp_le_exp.mpr (by linarith only [hm]))

theorem baseDepth_count {z : GapWorld} {d : ℕ} (hd : d ≤ r₀)
    (hb : z.2 ∉ bottomFailure m M i r₀) :
    2*d < refCount m M i (baseDepth M r₀ d (referenceCharge m M r₀ z i)) z.2 := by
  let u := referenceCharge m M r₀ z i
  by_cases hh : referenceDepth M (d+u) < nearbyDepth r₀
  · rw [baseDepth,min_eq_left hh.le]
    exact lt_of_le_of_lt (by omega : 2*d ≤ 2*(d+u)+2)
      (referenceCharge_count (Nat.le_add_left _ _) hh)
  rw [baseDepth,min_eq_right (le_of_not_gt hh)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hd) (lt_of_not_ge hb)

end KacChapterSeven
