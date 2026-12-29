import KacChapterSeven.PeakIsolation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611 KacFiniteMomentLimitSet

def polyPath (m : ℝ) (P : ℝ[X]) (x : Path) : Path :=
  fun j => P.eval (j/m)*x j

def groupJet (m L b s : ℝ) (x : Path) (n k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), x j * (b-L*(j/m))^k *
    Real.exp ((b-L*(j/m))*(t-s) - L*s*(j/m))

theorem groupJet_zero (m L b s : ℝ) (x : Path) (n : ℕ) (t : ℝ) :
    groupJet m L b s x n 0 t = Real.exp (b*(t-s))*groupEval m L x n t := by
  rw [groupJet,groupEval,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pow_zero,mul_one,show (b-L*(j/m))*(t-s) - L*s*(j/m) =
    b*(t-s) + -L*t*(j/m) by ring,Real.exp_add]
  ring

theorem groupJet_hasDerivAt (m L b s : ℝ) (x : Path) (n k : ℕ) (t : ℝ) :
    HasDerivAt (groupJet m L b s x n k) (groupJet m L b s x n (k+1) t) t := by
  apply HasDerivAt.fun_sum
  intro j _
  have hh := (((((hasDerivAt_id' t).sub_const s).const_mul (b-L*(j/m))).sub_const
    (L*s*(j/m))).exp).const_mul (x j*(b-L*(j/m))^k)
  convert hh using 1
  rw [pow_succ]
  ring

theorem groupJet_many_zeros {m L h b s B : ℝ} (hh : 0 < h) {x : Path} {n : ℕ}
    (S : Finset ℝ) (hs : ∀ t ∈ S, t ∈ Icc (s-h) (s+h))
    (hz : ∀ t ∈ S, groupEval m L x n t = 0) (hb : 0 ≤ B)
    (hu : ∀ t ∈ Icc (s-h) (s+h),
      |groupJet m L b s x n S.card t| * ((4*h)^S.card/S.card.factorial) ≤ B) :
    |groupEval m L x n s| ≤ B / (2:ℝ)^S.card := by
  have hy := local_root_finset_factorial_bound (groupJet m L b s x n) S
    (fun k _ t _ => groupJet_hasDerivAt _ _ _ _ _ _ k t)
    (show s ∈ Icc (s-h) (s+h) from ⟨by linarith,by linarith⟩) hs
    (fun t ht => by rw [groupJet_zero,hz t ht,mul_zero])
    (show 0 ≤ B/((4*h)^S.card/S.card.factorial) by positivity)
    (fun t ht => (le_div_iff₀ (by positivity)).mpr (hu t ht))
  rw [groupJet_zero,sub_self,mul_zero,Real.exp_zero,one_mul] at hy
  refine hy.trans_eq ?_
  rw [show s+h-(s-h) = 2*h by ring,show (4:ℝ)*h = 2*(2*h) by ring,mul_pow]
  field_simp

end KacChapterSeven
