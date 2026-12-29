import KacChapterSeven.GroupJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def jetFactor (L b s h : ℝ) (k : ℕ) (t : ℝ) : ℝ[X] :=
  C (Real.exp (b*(t-s)) * ((4*h)^k/k.factorial)) * (C b-C L*X)^k

theorem jetFactor_degree (L b s h : ℝ) (k : ℕ) (t : ℝ) :
    (jetFactor L b s h k t).natDegree ≤ k := by
  have hd : (C b-C L*X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X))
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; simpa using Nat.mul_le_mul_left k hd)

theorem jetFactor_eval (m L b s h : ℝ) (x : Path) (n k : ℕ) (t : ℝ) :
    groupEval m L (polyPath m (jetFactor L b s h k t) x) n t =
      groupJet m L b s x n k t * ((4*h)^k/k.factorial) := by
  rw [groupEval,groupJet,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [polyPath,jetFactor,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
  rw [show (b-L*(j/m))*(t-s)-L*s*(j/m) = b*(t-s) + -L*t*(j/m) by ring,Real.exp_add]
  ring

theorem jetFactor_weight {L b s h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc (s-h) (s+h)) (k : ℕ)
    (x : ℝ) :
    polyEnvelope (jetFactor L b s h k t) L t x ≤
      Real.exp (5*h* |b-L*x| - L*s*x) := by
  have ha := Real.pow_div_factorial_le_exp (4*h* |b-L*x|) (by positivity) k
  have hb : (b-L*x)*(t-s) ≤ |b-L*x| * h :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      gcongr
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  simp only [polyEnvelope,jetFactor,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
    abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg
      (by positivity : 0 ≤ (4*h)^k/(k.factorial:ℝ)),abs_pow]
  have he := mul_le_mul_of_nonneg_right ha (Real.exp_pos (b*(t-s) - L*t*x)).le
  rw [mul_pow] at he
  refine le_trans ?_ (he.trans ?_)
  · rw [Real.exp_sub,Real.exp_neg]
    exact le_of_eq (by ring)
  rw [←Real.exp_add, Real.exp_le_exp]
  linarith only [hb]

theorem many_zeros_small {m L b s h : ℝ} {x : Path} {n : ℕ} {B : ℝ} (hh : 0 < h)
    (S : Finset ℝ) (hs : ∀ t ∈ S, t ∈ Icc (s-h) (s+h))
    (hz : ∀ t ∈ S, groupEval m L x n t = 0) (hb : 0 ≤ B)
    (hu : ∀ t ∈ Icc (s-h) (s+h),
      |groupEval m L (polyPath m (jetFactor L b s h S.card t) x) n t| ≤ B) :
    |groupEval m L x n s| ≤ B / (2:ℝ)^S.card := by
  apply groupJet_many_zeros (b:=b) hh S hs hz hb
  intro t ht
  have ha := hu t ht
  rwa [jetFactor_eval,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (4*h)^S.card/(S.card.factorial:ℝ))] at ha

end KacChapterSeven
