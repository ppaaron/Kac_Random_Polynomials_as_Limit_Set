import KacChapterSeven.SlicePeak

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem margin_sum {x y P W A J : ℝ} {r : ℕ} (h : RateScale r) (ha : 0 ≤ A)
    (hw : 0 ≤ W) (hp : W*Real.exp (-J) ≤ P)
    (he : |x-y| ≤ errorScale A W J) (hs : |y| ≤ ratePower r 5000000 * (2*A*P)) :
    |x| ≤ A*Real.exp (1000*Real.log r)*P := by
  have hh : 0 ≤ P := le_trans (by positivity) hp
  have hz := mul_le_mul_of_nonneg_left hp ha
  have hv := mul_le_mul_of_nonneg_right h.peak_price (mul_nonneg ha hh)
  unfold errorScale at he
  linarith only [hz,hv,he,hs,abs_sub_abs_le_abs_sub x y]

theorem margin_prefix {x P W A J : ℝ} {r : ℕ} (ha : 0 ≤ A) (hw : 0 ≤ W)
    (hp : W*Real.exp (-J) ≤ P) (he : |x| ≤ errorScale A W (J+r)/4) :
    |x| ≤ A*Real.exp (-(r:ℝ))*P := by
  have hh : 0 ≤ P := le_trans (by positivity) hp
  have hz := mul_le_mul_of_nonneg_left hp (show 0 ≤ A*Real.exp (-(r:ℝ)) by positivity)
  rw [errorScale,neg_add,Real.exp_add] at he
  linarith only [hz,he,abs_nonneg x]

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.peak_margin {Y : ℝ} {S : Finset ℝ} {f : ℝ → ℝ}
    (ht : PeakMesh S f r L (3*groupLength M) Y (-(gridDepth r:ℝ)) (nearbyDepth r))
    (hd : P.natDegree ≤ r) (hne : P ≠ 0) (hs : s ∈ Icc (1/3) (3*groupLength M)) :
    weightedMax P L s*Real.exp (-(L*(20*Real.log r))) ≤ markPeak S f L P s := by
  obtain ⟨hw,hp,_⟩ := ht.maximum hd hne hs
  have ha : (gridDepth r:ℝ)+1 ≤ 20*Real.log r := by
    unfold gridDepth
    linarith only [h.size.level,Nat.ceil_lt_add_one (by linarith [h.size.level] :
      0 ≤ 5*Real.log r)]
  have hb : 2*Real.exp (-(L*(20*Real.log r))) ≤ Real.exp (L*(-(gridDepth r:ℝ))) := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9] :
      2 ≤ Real.exp 1) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [h.big,mul_le_mul_of_nonneg_left ha ht.pos.le]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hb hw.le]) hp

end KacChapterSeven
