import KacChapterSeven.GroupAlignment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def pitchLoss (X x y : ℝ) := Real.log (4*(1+X)/|x-y|)

def SpacingBudget (S : Finset ℝ) (X H : ℝ) :=
  0 ≤ X ∧ 0 ≤ H ∧ (∀ x ∈ S, x ∈ Icc 0 X) ∧
  ∀ x ∈ S, (∑ y ∈ S.erase x, pitchLoss X x y) ≤ H

theorem pitch_symmetric (X x y : ℝ) : pitchLoss X x y = pitchLoss X y x := by
  unfold pitchLoss
  rw [abs_sub_comm]

theorem pitch_nonneg {x y X : ℝ} (hx : x ∈ Icc 0 X) (hy : y ∈ Icc 0 X) (he : x ≠ y) :
    0 ≤ pitchLoss X x y := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he)),one_mul]
  exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])

theorem pitch_exp {x y X : ℝ} (hX : 0 ≤ X) (he : x ≠ y) :
    Real.exp (-pitchLoss X x y) = |x-y| / (4*(1+X)) := by
  have hd := abs_pos.mpr (sub_ne_zero.mpr he)
  rw [pitchLoss,Real.exp_neg,Real.exp_log (by positivity),inv_div]

theorem nearest_factor {x y p X : ℝ} (hx : x ∈ Icc 0 X) (hy : y ∈ Icc 0 X)
    (he : x ≠ y) (hp : 0 ≤ p) (hn : |y-p| ≤ |x-p|) :
    Real.exp (-pitchLoss X x y) ≤ |lossFactor p x| := by
  have hX := hx.1.trans hx.2
  have h1 : |x-y| ≤ 2*|x-p| := by linarith only [hn,abs_sub_le x p y,abs_sub_comm p y]
  rw [pitch_exp hX he,lossFactor,abs_div,abs_of_pos (by positivity : 0 < 1+p)]
  rcases le_total p (2*X+1) with h|h
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x-y)),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ X+1 by linarith)]
  refine le_trans (b:=(1:ℝ)/2) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy : |x-y| ≤ X := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [hx.2,neg_le_abs (x-p)]

theorem factor_upper {p x X : ℝ} (hp : 0 ≤ p) (hx : x ∈ Icc 0 X) :
    |lossFactor p x| ≤ 1+X := by
  have hx' := hx.1.trans hx.2
  rw [lossFactor,abs_div,abs_of_pos (by positivity : 0 < 1+p),div_le_iff₀ (by positivity)]
  exact abs_le.mpr (by constructor <;> nlinarith [hx.1,hx.2])

theorem weight_upper {ι : Type} {U : Finset ι} {p : ι → ℝ} {x X : ℝ}
    (hp : ∀ i ∈ U, 0 ≤ p i) (hx : x ∈ Icc 0 X) :
    |groupWeight U p x| ≤ (1+X)^U.card := by
  rw [groupWeight,Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi =>
    factor_upper (hp i hi) hx)).trans_eq (Finset.prod_const _)

end KacChapterSeven
