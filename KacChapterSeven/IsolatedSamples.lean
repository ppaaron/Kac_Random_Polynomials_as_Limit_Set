import KacChapterSeven.PrefixValue

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

structure PrefixPicks (m b : Path) (L : ℝ) (n T : ℕ) (w A : ℝ) (l : ℝ → ℝ)
    (V : Finset ℝ) (i : ℝ → ℕ × ℕ) (E : Set GapWorld) : Prop where
  live : ∀ y ∈ V, available m L (gapTrim n) n (i y)
  layer : ∀ y ∈ V, (i y).1 < T
  degree : ∀ y ∈ V, (i y).2 ≤ n
  position : ∀ y ∈ V, ((i y).2:ℝ)/w = y
  height : ∀ y ∈ V, |b (i y).1| = A * Real.exp (L*l y)
  present : ∀ y ∈ V, ∀ z ∈ E, flagAt (i y) z.2 = 1

variable {m b : Path} {L w A : ℝ} {n T : ℕ} {i : ℝ → ℕ × ℕ} {l : ℝ → ℝ}
  {V : Finset ℝ} {E : Set GapWorld}

theorem PrefixPicks.off_diagonal (h : PrefixPicks m b L n T w A l V i E)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    {y t : ℝ} (hy : y ∈ V) (he : y ≠ t) {z : GapWorld} (hz : z ∈ E) (u σ s : ℝ) (P : ℝ[X]) :
    prefixValue b L n T σ w s (isolatePoly P V t) (freshPair (i y) z u) =
      prefixValue b L n T σ w s (isolatePoly P V t) z := by
  apply sub_eq_zero.mp
  rw [prefixValue_change hp hL hh (h.live y hy) (h.layer y hy) (h.degree y hy)
    (h.present y hy z hz),h.position y hy,isolatePoly_zero hy he,zero_mul,zero_mul]

theorem PrefixPicks.increment (h : PrefixPicks m b L n T w A l V i E)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    {y : ℝ} (hy : y ∈ V) {z : GapWorld} (hz : z ∈ E) (u v : ℝ) {σ : ℝ} (hσ : |σ| = 1)
    (s : ℝ) (P : ℝ[X]) :
    |prefixValue b L n T σ w s P (freshPair (i y) z u) -
      prefixValue b L n T σ w s P (freshPair (i y) z v)| =
        A * peakTerm l L P s y * |u-v| := by
  rw [prefixValue_increment hp hL hh (h.live y hy) (h.layer y hy) (h.degree y hy)
    (h.present y hy z hz) u v hσ,h.position y hy,h.height y hy,mul_assoc A (Real.exp _)]
  rfl

def prefixEvent (b : Path) (L : ℝ) (n T : ℕ) (σ w s η : ℝ) (V : Finset ℝ) (P : ℝ[X]) :=
  ⋂ y ∈ V, {z | |prefixValue b L n T σ w s (isolatePoly P V y) z| ≤ η}

theorem prefixEvent_meas (b : Path) (L : ℝ) (n T : ℕ) (σ w s η : ℝ)
    (V : Finset ℝ) (P : ℝ[X]) : MeasurableSet (prefixEvent b L n T σ w s η V P) :=
  MeasurableSet.biInter V.countable_toSet (fun _ _ =>
    measurableSet_le (prefixValue_meas _ _ _ _ _ _ _ _).abs measurable_const)

theorem prefixEvent_later (b : Path) (L : ℝ) (n T : ℕ) (σ w s η : ℝ)
    (V : Finset ℝ) (P : ℝ[X]) {j : ℕ × ℕ} (hj : T ≤ j.1) :
    FreshStable j (prefixEvent b L n T σ w s η V P) := by
  intro z u
  simp only [prefixEvent,mem_iInter,mem_setOf_eq,prefixValue,samplePrefix_later b L n T σ hj]

end KacChapterSeven
