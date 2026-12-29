import KacChapterSeven.TaperEnergy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gaussian_taper_formula {n : ℕ} (hn : 0 < n) (x : ℝ) (g : Path) :
    kacEval (tapered n g) n x =
      gaussianFiniteForm (fun i : Fin n => endWeight n x i) (alternatingKacCoefficients g) := by
  rw [kacEval,Finset.sum_range_succ,gaussianFiniteForm,
    Fin.sum_univ_eq_sum_range (fun i => endWeight n x i * alternatingKacCoefficients g i)]
  rw [show tapered n g n = 0 by
    simp [tapered,div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)],zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  unfold tapered endWeight alternatingKacCoefficients
  ring

theorem gaussian_taper_ball {n : ℕ} {A x : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hna : A ≤ n) (hx : x ∈ Icc (1-A/n) 1) :
    gaussianCoefficientMeasure.real {g | |kacEval (tapered n g) n x| ≤ 2*Real.sqrt n/A^3} ≤
      32/A^2 := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let a := fun i : Fin n => endWeight n x i
  let E := {g : Path | |gaussianFiniteForm a g| ≤ 2*Real.sqrt n/A^3}
  have he : {g | |kacEval (tapered n g) n x| ≤ 2*Real.sqrt n/A^3} =
      alternatingKacCoefficients ⁻¹' E := by
    ext g
    simp only [mem_setOf_eq,gaussian_taper_formula hn,mem_preimage,E,a]
  rw [he]
  apply (KacFiniteMomentLimitSet.measureReal_preimage_le_of_preserving
    alternating_gaussian E).trans
  apply (standard_interval_form a (by positivity : 0 < Real.sqrt n/(8*A))
    (by positivity : 0 ≤ 2*Real.sqrt n/A^3) (endWeight_energy hn ha hna hx)).trans_eq
  field_simp
  ring

def stripSite (A : ℝ) (n i : ℕ) := 1 - (3/4:ℝ)^i*(A/n)
def stripLoss (A : ℝ) (n : ℕ) :=
  ⋃ i ∈ Finset.range (sampleCount A + 1),
    {g : Path | |kacEval (tapered n g) n (stripSite A n i)| ≤ 2*Real.sqrt n/A^3}

theorem stripSite_range {A : ℝ} (ha : 0 ≤ A) (n i : ℕ) :
    stripSite A n i ∈ Icc (1-A/n) 1 := by
  exact ⟨sub_le_sub_left (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))) _,sub_le_self _ (by positivity)⟩

theorem stripLoss_bound {n : ℕ} {A : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hna : A ≤ n) :
    gaussianCoefficientMeasure.real (stripLoss A n) ≤ ((sampleCount A:ℝ)+1)*(32/A^2) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.range (sampleCount A+1)) (fun i _ =>
    gaussian_taper_ball hn ha hna (stripSite_range (zero_le_one.trans ha) n i)))

end KacChapterSeven
