import KacChapterSeven.LayerPolicy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

structure KernelBound (P : ℝ[X]) (L s W Y : ℝ) (r e : ℕ) : Prop where
  degree : P.natDegree ≤ r
  nn : 0 ≤ W
  bound : ∀ x : ℝ, 0 ≤ x → polyEnvelope P L s x ≤ W
  tail : ∀ x : ℝ, 0 ≤ x → Y ≤ x ∨ e < nearbyDepth r →
      polyEnvelope P L s x ≤ W*Real.exp (-(L*x/6))

def kernelVal (P : ℝ[X]) (L s x : ℝ) := P.eval x * Real.exp (-(L*s*x))

theorem kernel_abs (P : ℝ[X]) (L s x : ℝ) :
    |kernelVal P L s x| = polyEnvelope P L s x := by
  rw [kernelVal,abs_mul,abs_of_pos (Real.exp_pos _),polyEnvelope]

variable {P : ℝ[X]} {L s W Y x : ℝ} {r e : ℕ}

theorem KernelBound.tilt (h : KernelBound P L s W Y r e) (hL : 30 ≤ L)
    (hy : 0 ≤ Y) (hx : 0 ≤ x) :
    polyEnvelope P L s x ≤ W*Real.exp (2-2*(x/(1+Y))) := by
  rcases le_total x Y with he|he
  · have ht : x/(1+Y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (h.bound x hx).trans (le_mul_of_one_le_right h.nn
      (Real.one_le_exp_iff.mpr (by linarith)))
  refine (h.tail x hx (Or.inl he)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.nn)
  linarith only [div_le_self hx (by linarith : 1 ≤ 1+Y),mul_le_mul_of_nonneg_right hL hx,hx]

theorem narrow_kernel {ι κ : Type} {D : Finset ι} {p : ι → ℝ} {U : Finset κ} {q : κ → ℝ}
    (hp : ∀ j ∈ D, 0 ≤ p j) (hq : ∀ j ∈ U, 0 ≤ q j) (hd : D.card+U.card ≤ r)
    (hr : RateScale r) (hl : ratePower r 10100 ≤ L) (hs : 1 ≤ s) :
    KernelBound (filterPoly D p*filterPoly U q) L s 1 Y r e := by
  have hL : 0 < L := by linarith only [hr.narrow_L hl,hr.r_ge]
  have ht (x : ℝ) (hx : 0 ≤ x) :
      polyEnvelope (filterPoly D p*filterPoly U q) L s x ≤ 1*Real.exp (-(L*x/6)) := by
    rw [polyEnvelope,eval_mul,abs_mul,one_mul]
    have hu := mul_le_mul (filterPoly_bound hp hx) (filterPoly_bound hq hx)
      (abs_nonneg _) (by positivity)
    rw [←pow_add] at hu
    refine (mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_right₀ (by linarith) hd))
      (Real.exp_pos _).le).trans ?_
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_mul (by positivity)
      (Real.exp_ne_zero _),Real.log_pow,Real.log_exp,Real.log_exp]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < 1+x by positivity)) (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right (hr.narrow_L hl) hx,mul_le_mul_of_nonneg_left hs
        (mul_nonneg hL.le hx),mul_nonneg hL.le hx]
  refine ⟨natDegree_mul_le.trans ((Nat.add_le_add (filterPoly_degree _ _)
    (filterPoly_degree _ _)).trans hd),zero_le_one,?_,fun x hx _ => ht x hx⟩
  intro x hx
  exact (ht x hx).trans (by rw [one_mul,Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity))

theorem wide_kernel {Q : ℝ} (hp : P.natDegree ≤ r) (hne : P ≠ 0) (hL : 0 < L)
    (hy : 0 < Y) (hs : s ∈ Icc (1/3) Q) (hc : (Q+24)*r ≤ L*Y/12) :
    KernelBound P L s (weightedMax P L s) Y r (nearbyDepth r) := by
  obtain ⟨hw,_,ha,hb⟩ := weighted_maximum hp hne hL hs.1 hy
    ((mul_le_mul_of_nonneg_right (add_le_add_left hs.2 _) (Nat.cast_nonneg _)).trans hc)
  exact ⟨hp,hw.le,ha,fun x _ hx => hb x (hx.resolve_right (lt_irrefl _))⟩

end KacChapterSeven
