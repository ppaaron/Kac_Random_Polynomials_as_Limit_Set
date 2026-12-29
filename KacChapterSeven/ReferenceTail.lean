import KacChapterSeven.ReferenceWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def referenceFailure (m : Path) (M i h : ℕ) :=
  {w : MarkTable | refCount m M i (referenceDepth M h) w ≤ 2*h+2}

theorem referenceFlag {m : Path} {M i h : ℕ} :
    FlagWindow (i-referenceDepth M (h+1)) (i+referenceDepth M (h+1)+1)
      (referenceFailure m M i h) := by
  refine ⟨referenceSites m M i (referenceDepth M h),?_,?_⟩
  · intro x y he
    simp only [referenceFailure,mem_setOf_eq,refCount,occupied_eq he]
  intro p hp
  have hh := (layerSites_mem.mp hp).1
  rw [Finset.mem_Ico,hh]
  unfold referenceDepth
  omega

theorem reference_mass_growth {y : ℝ} (hy : 10000 ≤ y) :
    512000000*(y+1)^2 ≤ Real.exp (4.1*y) := by
  have hv := Real.pow_div_factorial_le_exp (y+1) (by linarith) 6
  norm_num [Nat.factorial] at hv
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000)
    (by linarith : (10000:ℝ) ≤ y+1) 4
  refine le_trans ?_ (hv.trans (Real.exp_le_exp.mpr (by linarith)))
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (y+1)),sq_nonneg (y+1)]

theorem reference_tail {m b : Path} {M n k i h r₀ : ℕ} {L : ℝ}
    (hp : InwardParameters L m b) (g : GroupScale L n i k r₀)
    (hM : GroupSizes M r₀) (hc : 1/(r₀:ℝ)^1000 ≤ refPoint M)
    (hd : referenceDepth M h ≤ nearbyDepth r₀) :
    (tableLaw m).real (referenceFailure m M i h) ≤ (referenceRate M (h+1))^2 := by
  let S := referenceSites m M i (referenceDepth M h)
  let y := (groupPad M:ℝ)+h
  have hy : 10000 ≤ y := by
    unfold y groupPad
    linarith [Nat.le_ceil (10*Real.log M),hM.logSize,Nat.cast_nonneg (α:=ℝ) h]
  have hv := g.refMass hp hd hc
  have he : (referenceDepth M h:ℝ)-M = y := by unfold referenceDepth y; push_cast; ring
  rw [he] at hv
  have hl : 8000000*(y+1)^2 ≤ flagMass m S := by
    unfold S
    linarith only [hv,reference_mass_growth hy]
  have hj : (h:ℝ) ≤ y := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hh : 4*(2*(h:ℝ)+2) ≤ flagMass m S := by nlinarith
  have ht := occupied_lower (all_scales hp (by linarith [g.large])) S hh
  have ha : referenceFailure m M i h = {w | ((occupied S w).card:ℝ) ≤ 2*h+2} := by
    ext w
    simp only [referenceFailure,refCount,mem_setOf_eq,S]
    norm_cast
  rw [ha,referenceRate,←Real.exp_nat_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  unfold y at hl
  linarith only [hl]

end KacChapterSeven
