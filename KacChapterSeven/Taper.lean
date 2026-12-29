import KacChapterSeven.OffsetLaw
import KacLimitSet2611.KacEulerElimination
import KacFiniteMomentLimitSet.CompactSignedRootBudget
import KacLimitSet2611.ReciprocalCoreRootCounts
import KacLimitSet2611.KacOriginBandRootCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def tapered (n : ℕ) (u : Path) : Path :=
  fun j => (1-(j:ℝ)/n) * ((-1:ℝ)^j * u j)

def tiltedPath (n : ℕ) (β : ℝ) (u : Path) := tapered n (fun i => u i + β)

theorem tapered_zero (n : ℕ) (u : Path) : tapered n u 0 = u 0 := by simp [tapered]

theorem measurable_tapered (n : ℕ) : Measurable (tapered n) :=
  measurable_pi_lambda _ (fun _ => by unfold tapered; fun_prop)

theorem measurable_tiltedPath (n : ℕ) (β : ℝ) : Measurable (tiltedPath n β) :=
  (measurable_tapered n).comp (measurable_pi_lambda _ (fun i =>
    by fun_prop))

theorem tapered_prefix {x y : Path} {n : ℕ} (hn : 0 < n) (h : ∀ i < n, x i = y i) :
    kacPolynomial (tapered n x) n = kacPolynomial (tapered n y) n := by
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : tapered n x j = tapered n y j := by
    rcases hle.eq_or_lt with rfl|hl
    · simp [tapered,div_self (Nat.cast_ne_zero.mpr hn.ne' : (j:ℝ) ≠ 0)]
    · simp [tapered,h j hl]
  rw [he]

theorem scaled_root_count {x y : Path} {n : ℕ} {t : ℝ} (hx : x 0 ≠ 0) (ht : t ≠ 0)
    (he : ∀ j ≤ n, x j = t * y j) (D : Set ℝ) :
    realRootCount (kacPolynomial x n) D = realRootCount (kacPolynomial y n) D := by
  have hy : y 0 ≠ 0 := by
    intro h
    exact hx (by rw [he 0 (Nat.zero_le _),h,mul_zero])
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hx n),
    realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hy n)]
  have h (z : ℝ) : kacEval x n z = t * kacEval y n z := by
    rw [kacEval,kacEval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),mul_assoc]
  simp_rw [h,mul_eq_zero,or_iff_right ht]

theorem negative_euler {n : ℕ} (hn : 0 < n) {x : Path} (hx : x 0 ≠ 0) :
    realRootCount (kacPolynomial x n) (Icc (-1) 0) ≤
      realRootCount (kacPolynomial (tapered n x) n) (Icc 0 1) + 2 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let y := alternatingKacCoefficients x
  let z := kacEulerShift n y
  have hz : z 0 ≠ 0 := by simp [z,y,kacEulerShift,alternatingKacCoefficients,hn',hx]
  have he (i : ℕ) (_ : i ≤ n) : z i = -(n:ℝ) * tapered n x i := by
    unfold z y kacEulerShift alternatingKacCoefficients tapered
    field_simp
    ring
  have hneg : Icc (-1:ℝ) 0 = (fun x => -x) '' Icc (0:ℝ) 1 := by
    ext u
    simp
  rw [hneg,realRootCount_negImage_eq_alternating]
  have hl := realRootCount_le_eulerShift_add_one n y n 1 (kacPolynomial_ne_zero_of_constant hz n)
  have hu := realRootCount_mono (kacPolynomial z n) (Ioc_subset_Icc_self (a:=0) (b:=1))
  rw [scaled_root_count hz (neg_ne_zero.mpr hn') he (Icc 0 1)] at hu
  exact (realRootCount_Icc_zero_le_Ioc_add_one _ _).trans
    (Nat.add_le_add_right (hl.trans (Nat.add_le_add_right hu _)) _)

end KacChapterSeven
