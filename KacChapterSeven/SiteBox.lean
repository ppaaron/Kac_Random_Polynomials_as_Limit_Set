import KacChapterSeven.WeightedFlags

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sitePosition (w : ℝ) (p : MarkIndex) := (p.2:ℝ)/w

def siteBox (w X : ℝ) (I : Finset ℕ) := I ×ˢ Finset.range (⌊w*X⌋₊+1)

def siteIntensity (m : Path) (w : ℝ) (I : Finset ℕ) := ∑ l ∈ I, w/m l

variable {w X τ : ℝ} {I : Finset ℕ} {m : Path}

theorem siteBox_mem (hw : 0 < w) (hx : 0 ≤ X) {p : MarkIndex} :
    p ∈ siteBox w X I ↔ p.1 ∈ I ∧ sitePosition w p ≤ X := by
  rw [siteBox,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),
    sitePosition,div_le_iff₀ hw,mul_comm w X]

theorem rectangle_mass (m : Path) (I D : Finset ℕ) :
    flagMass m (I ×ˢ D) = ∑ l ∈ I, (D.card:ℝ)/m l := by
  rw [flagMass,Finset.sum_product]
  simp [div_eq_mul_inv]

theorem box_width (hw : 1 ≤ w) (hx : 0 ≤ X) :
    (↑(⌊w*X⌋₊+1 : ℕ):ℝ) ≤ (1+X)*w := by
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hw,Nat.floor_le (mul_nonneg (zero_le_one.trans hw) hx)]

theorem siteBox_mass (hm : ∀ i, 2 ≤ m i) (hw : 1 ≤ w) (hx : 0 ≤ X) (I : Finset ℕ) :
    flagMass m (siteBox w X I) ≤ (1+X)*siteIntensity m w I := by
  rw [siteBox,rectangle_mass,Finset.card_range,siteIntensity,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (box_width hw hx) (by linarith [hm i])

theorem siteBox_premium (hm : ∀ i, 2 ≤ m i) (hw : 1 ≤ w) (hx : 0 ≤ X)
    (ht : 0 < τ) {p : MarkIndex} (hp : p ∈ siteBox w X I) :
    ∑ q ∈ siteBox w X I, flagCost (1/2) (fun j => m j.1)
      (fun j => siteLoss w τ p.2 j.2) q ≤ 4*√(τ*(1+X))*siteIntensity m w I := by
  have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).2
  have hw' := zero_lt_one.trans_le hw
  have hu := premium_sum hw' ht hj
  have hh : √(τ*w*(↑(⌊w*X⌋₊+1:ℕ):ℝ)) ≤ √(τ*(1+X))*w := by
    have hb := mul_le_mul_of_nonneg_left (box_width hw hx) (mul_nonneg ht.le hw'.le)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hb]
  rw [siteBox,Finset.sum_product,siteIntensity,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (∑ j ∈ Finset.range (⌊w*X⌋₊+1), 1/m i*lossPremium w τ p.2 j) ≤ _
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 4))) (div_nonneg zero_le_one (by linarith [hm i]))).trans_eq ?_
  ring

end KacChapterSeven
