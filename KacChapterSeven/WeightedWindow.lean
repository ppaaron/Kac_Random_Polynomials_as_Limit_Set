import KacChapterSeven.WeightedPlateau

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

theorem weighted_window {r : ℕ} (hr : 0 < r) {P : ℝ[X]} (hp : P.natDegree ≤ r)
    (hne : P ≠ 0) {L s Y : ℝ} (hL : 0 < L) (hs : 1/3 ≤ s) (hy : 0 < Y)
    (hc : (s+24)*r ≤ L*Y/12) (hl : L ≤ (r:ℝ)^2) (hr' : 32*Real.exp s ≤ r) :
    ∃ x ∈ Icc (0:ℝ) Y, ∀ y ∈ Icc x (x+1/(r:ℝ)^6),
      weightedMax P L s / 2 ≤ polyEnvelope P L s y := by
  obtain ⟨_,⟨x,hx,he⟩,ha,_⟩ := weighted_maximum hp hne hL hs hy hc
  refine ⟨x,hx, fun _ hh => weighted_plateau hr hp hL (by linarith) hx.1 he ha ?_ hh⟩
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = (32*Real.exp s)*(r:ℝ)^3*L := by ring
    _ ≤ (r:ℝ)*r^3*(r:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem weighted_shift {r : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ r) (hne : P ≠ 0)
    {L s t Y : ℝ} (hL : 0 < L) (hs : 1/3 ≤ s) (ht : 1/3 ≤ t) (hy : 0 < Y)
    (hc : (max s t+24)*r ≤ L*Y/12) :
    Real.log (weightedMax P L s) - Real.log (weightedMax P L t) ≤ L*Y* |s-t| := by
  obtain ⟨hs',⟨x,hx,he⟩,_⟩ := weighted_maximum hp hne hL hs hy
    ((mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left s t) _) (Nat.cast_nonneg r)).trans hc)
  obtain ⟨ht',_,hu,_⟩ := weighted_maximum hp hne hL ht hy
    ((mul_le_mul_of_nonneg_right (add_le_add_left (le_max_right s t) _) (Nat.cast_nonneg r)).trans hc)
  rw [sub_le_iff_le_add,←Real.exp_le_exp,Real.exp_log hs',Real.exp_add,Real.exp_log ht',←he]
  have hd := polyEnvelope_bound.mp (hu x hx.1)
  unfold polyEnvelope
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,←Real.exp_add,mul_comm (Real.exp (L*Y* |s-t|))]
  apply mul_le_mul_of_nonneg_left _ ht'.le
  apply Real.exp_le_exp.mpr
  have hj : t-s ≤ |s-t| := by rw [abs_sub_comm]; exact le_abs_self _
  have hx' := hx.1
  calc
    _ = L*x*(t-s) := by ring
    _ ≤ L*x* |s-t| := by gcongr
    _ ≤ _ := by gcongr; exact hx.2

end KacChapterSeven
