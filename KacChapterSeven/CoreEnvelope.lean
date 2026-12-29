import KacChapterSeven.CoreCut

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem tilted_envelope {n : ℕ} {x g : Path} {U E β : ℝ} (hn : 0 < n)
    (ht : 2 ≤ logHorizon n) (hu : U ≤ Real.sqrt n) (he : 0 ≤ E) (he' : E ≤ 2)
    (h : SignedIntervals n U E x g) (hb : |β| ≤ 1)
    (hg : RootPrefix n (alternatingKacCoefficients g)) :
    ∀ i ≤ n, |tiltedPath n β x i| ≤ 100*logHorizon n * Real.sqrt n := by
  let T := logHorizon n
  have ht' : 2 ≤ T := ht
  have hp : 0 ≤ T := by linarith
  have hs : 1 ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hv : Real.sqrt ((n:ℝ)+1) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (by positivity)]; linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]⟩
  have hg' := tapered_partial (x:=g) (H:=6*T*Real.sqrt ((n:ℝ)+1)) hn (by
    intro i hi
    apply (hg i (by omega)).trans
    dsimp [T]
    gcongr)
  have hh (j : ℕ) (hj : j ≤ n+1) :
      |∑ i ∈ Finset.range j, tiltedPath n β x i| ≤ 50*T*Real.sqrt n := by
    have hd := h.tapered_error hn he hb j hj
    rw [Finset.sum_sub_distrib] at hd
    have hw := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range j, tiltedPath n β x i)
      (∑ i ∈ Finset.range j, tapered n g i)
    linarith only [hw,hd,hg' j hj,mul_le_mul_of_nonneg_left hv hp,hu,hs,
      mul_le_mul_of_nonneg_right he' (Real.sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg (n:ℝ))]
  intro i hi
  have hv' := hh (i+1) (by omega)
  rw [Finset.sum_range_succ] at hv'
  have ht'' := hh i (by omega)
  change |tiltedPath n β x i| ≤ 100*T*Real.sqrt n
  rw [abs_le] at ht'' hv' ⊢
  constructor <;> linarith only [ht'',hv']

end KacChapterSeven
