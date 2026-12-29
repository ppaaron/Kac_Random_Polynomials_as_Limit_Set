import KacChapterSeven.BandIndependence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapPath (m b : Path) (k : ℕ) (w : MarkTable) : Path := fun i => gapVar m b k (w i)

theorem gapPath_preserving {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (k : ℕ) :
    MeasurePreserving (gapPath m b k) (tableLaw m) (iidCoefficientMeasure (gapLaw m b k)) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact ⟨measurable_pi_lambda _ (fun i => (gapVar_meas m b k).comp (measurable_pi_apply i)),
    Measure.infinitePi_map_pi (fun _ : ℕ => markSpaceLaw m)
      (f := fun _ => gapVar m b k) (fun _ => gapVar_meas m b k)⟩

def flips (S : Finset ℕ) (u v a : ℝ) : Path → ℝ :=
  (flipZone S u v a).indicator (fun _ => (1:ℝ))

theorem flips_meas (S : Finset ℕ) (u v a : ℝ) : Measurable (flips S u v a) :=
  measurable_const.indicator (flipZone_meas _ _ _ _)

theorem flips_bounds (S : Finset ℕ) (u v a : ℝ) (w : Path) :
    flips S u v a w ∈ Icc (0:ℝ) 1 := by
  by_cases h : w ∈ flipZone S u v a <;> simp [flips,h]

theorem flips_local {S : Finset ℕ} (u v a : ℝ) {x y : Path}
    (h : ∀ i ∈ S, x i = y i) : flips S u v a x = flips S u v a y := by
  have he (t : ℝ) : sampled S x t = sampled S y t :=
    Finset.sum_congr rfl (fun i hi => by rw [h i hi])
  have hi : x ∈ flipZone S u v a ↔ y ∈ flipZone S u v a := by
    simp only [flipZone,mem_setOf_eq,he]
  by_cases hx : x ∈ flipZone S u v a
  · simp [flips,hx,hi.mp hx]
  · simp [flips,hx,mt hi.mpr hx]

theorem flips_symm (S : Finset ℕ) (u v a : ℝ) :
    flips S u v a = flips S v u a := by
  have he : flipZone S u v a = flipZone S v u a := by
    ext w
    simp only [flipZone,margin,mem_setOf_eq,mul_comm (sampled S w u)]
    tauto
  rw [flips,flips,he]

theorem flips_mean {ν : Measure ℝ} [IsProbabilityMeasure ν] (S : Finset ℕ) (u v a : ℝ) :
    (∫ w, flips S u v a w ∂iidCoefficientMeasure ν) = (iidCoefficientMeasure ν).real
      (flipZone S u v a) := by
  rw [flips,integral_indicator (flipZone_meas _ _ _ _),setIntegral_const,smul_eq_mul,mul_one]

def tally (S : Finset ℕ) (a : ℝ) (t : Path) (J : ℕ) (w : Path) : ℝ :=
  ∑ j ∈ Finset.range J, flips S (t j) (t (j+1)) a w

theorem tally_meas (S : Finset ℕ) (a : ℝ) (t : Path) (J : ℕ) :
    Measurable (tally S a t J) :=
  Finset.measurable_sum _ (fun _ _ => flips_meas _ _ _ _)

theorem tally_bounds (S : Finset ℕ) (a : ℝ) (t : Path) (J : ℕ) (w : Path) :
    tally S a t J w ∈ Icc (0:ℝ) J := by
  exact ⟨Finset.sum_nonneg (fun _ _ => (flips_bounds _ _ _ _ _).1),
    by simpa using (Finset.sum_le_sum (s := Finset.range J) (fun j _ =>
      (flips_bounds S (t j) (t (j+1)) a w).2))⟩

theorem tally_local {S : Finset ℕ} (a : ℝ) (t : Path) (J : ℕ) {x y : Path}
    (h : ∀ i ∈ S, x i = y i) : tally S a t J x = tally S a t J y :=
  Finset.sum_congr rfl (fun _ _ => flips_local _ _ _ h)

end KacChapterSeven
