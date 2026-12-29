import KacLimitSet2611.KacReciprocalTransfer
import KacLimitSet2611.TruncatedSeriesBounds

/-! Eliminating low nonzero coefficients using Euler operators costs at
most one positive zero per elimination. This works with zero coefficients
at any index, including consecutive zero coefficients at the origin. -/
open Finset Set
open scoped BigOperators

namespace KacLimitSet2611

def kacEulerShift (j : ℕ) (ξ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i:ℝ)-j)*ξ i

private theorem mul_natCast_mul_pow_pred (x : ℝ) (j : ℕ) :
    x*((j:ℝ)*x^(j-1)) = (j:ℝ)*x^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

theorem kacEval_eulerShift_eq (j : ℕ) (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    kacEval (kacEulerShift j ξ) n x = x*deriv (kacEval ξ n) x-(j:ℝ)*kacEval ξ n x := by
  simp only [(hasDerivAt_kacEval ξ n x).deriv, kacEval, mul_sum, ←sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  unfold kacEulerShift
  calc
    _ = ξ i*(x*((i:ℝ)*x^(i-1)))-(j:ℝ)*(ξ i*x^i) := by rw [mul_natCast_mul_pow_pred]; ring
    _ = _ := by ring

private theorem kacEval_eulerShift_eq_zero_of_div_deriv_zero
    {j : ℕ} {ξ : ℕ → ℝ} {n : ℕ} {x : ℝ} (hx : x ≠ 0)
    (h : deriv (fun t => kacEval ξ n t / t^j) x = 0) :
    kacEval (kacEulerShift j ξ) n x = 0 := by
  have hP := (hasDerivAt_kacEval ξ n x).differentiableAt.hasDerivAt
  have hp := pow_ne_zero j hx
  have hd := (hP.div (hasDerivAt_pow j x) hp).deriv
  change deriv (fun t => kacEval ξ n t / t^j) x = _ at hd
  rw [h] at hd
  have he : deriv (kacEval ξ n) x * x^j - kacEval ξ n x * ((j:ℝ)*x^(j-1)) = 0 :=
    (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 2 hp)
  rw [kacEval_eulerShift_eq]
  apply (mul_eq_zero.mp ?_).resolve_left hp
  calc
    x^j * (x*deriv (kacEval ξ n) x-(j:ℝ)*kacEval ξ n x) =
        x * (deriv (kacEval ξ n) x*x^j - kacEval ξ n x*((j:ℝ)*x^(j-1))) := by
      rw [mul_sub x, show x*(kacEval ξ n x*((j:ℝ)*x^(j-1))) =
        kacEval ξ n x*(x*((j:ℝ)*x^(j-1))) by ring,mul_natCast_mul_pow_pred]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem realRootCount_le_eulerShift_add_one
    (j : ℕ) (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hQ : kacPolynomial (kacEulerShift j ξ) n ≠ 0) :
    realRootCount (kacPolynomial ξ n) (Ioc 0 r) ≤
      realRootCount (kacPolynomial (kacEulerShift j ξ) n) (Ioc 0 r) + 1 := by
  classical
  have hP : kacPolynomial ξ n ≠ 0 := by
    intro hp
    apply hQ
    rw [kacPolynomial_eq_zero_iff] at hp ⊢
    intro i hi
    simp [kacEulerShift,hp i hi]
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP,
    realRootCount_eq_ncard_kacEval_of_ne_zero hQ]
  let F : Set ℝ := {x | x∈Ioc 0 r ∧ kacEval ξ n x=0}
  let G : Set ℝ := {x | x∈Ioc 0 r ∧ kacEval (kacEulerShift j ξ) n x=0}
  change F.ncard ≤ G.ncard+1
  have hF : F.Finite := (Polynomial.finite_setOf_isRoot hP).subset (fun x hx =>
    (kacPolynomial_eval ξ n x).trans hx.2)
  have hG : G.Finite := (Polynomial.finite_setOf_isRoot hQ).subset (fun x hx =>
    (kacPolynomial_eval (kacEulerShift j ξ) n x).trans hx.2)
  rw [Set.ncard_eq_toFinset_card F hF,Set.ncard_eq_toFinset_card G hG]
  cases hcard : hF.toFinset.card with
  | zero => omega
  | succ m =>
    let e := hF.toFinset.orderEmbOfFin hcard
    have he (i : Fin (m+1)) : e i ∈ F :=
      hF.mem_toFinset.mp (hF.toFinset.orderEmbOfFin_mem hcard i)
    let f (x : ℝ) := kacEval ξ n x / x^j
    have hc (i : Fin m) : ∃ c : ℝ, c∈Ioo (e i.castSucc) (e i.succ) ∧ c∈G := by
      have h₁ := he i.castSucc
      have h₂ := he i.succ
      have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
      have hf : ContinuousOn f (Icc (e i.castSucc) (e i.succ)) := by
        exact (contDiff_kacEval ξ n).continuous.continuousOn.div (continuous_pow j).continuousOn
          (fun x hx => pow_ne_zero _ (lt_of_lt_of_le h₁.1.1 hx.1).ne')
      have hz : f (e i.castSucc) = f (e i.succ) := by simp [f,h₁.2,h₂.2]
      obtain ⟨c,hc,hd⟩ := exists_deriv_eq_zero hlt hf hz
      have hc₀ := h₁.1.1.trans hc.1
      exact ⟨c,hc,⟨⟨hc₀,hc.2.le.trans h₂.1.2⟩,
        kacEval_eulerShift_eq_zero_of_div_deriv_zero hc₀.ne' hd⟩⟩
    choose c hc hGc using hc
    let d (i : Fin m) : hG.toFinset := ⟨c i,hG.mem_toFinset.mpr (hGc i)⟩
    have hd : Function.Injective d := by
      have hm : StrictMono c := by
        intro i k hik
        exact (hc i).2.trans_le ((e.monotone (Fin.succ_le_castSucc_iff.mpr hik)).trans (hc k).1.le)
      intro i k hik
      exact hm.injective (congrArg Subtype.val hik)
    have hh := Fintype.card_le_of_injective d hd
    rw [Fintype.card_fin,Fintype.card_coe] at hh
    omega

def kacEulerEliminate (S : Finset ℕ) (ξ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∏ j ∈ S, ((i:ℝ)-j))*ξ i

private theorem kacPolynomial_eulerEliminate_ne_zero
    {S : Finset ℕ} {ξ : ℕ → ℝ} {n J : ℕ}
    (hJ : J ≤ n) (hξ : ξ J ≠ 0) (hS : J ∉ S) :
    kacPolynomial (kacEulerEliminate S ξ) n ≠ 0 := by
  intro h
  have hz := (kacPolynomial_eq_zero_iff _ _).mp h J hJ
  apply mul_ne_zero _ hξ hz
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr ?_)
  intro h'
  apply hS
  rwa [show J=j by exact_mod_cast h']

theorem realRootCount_le_eulerEliminate_add_card
    (S : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ) {J : ℕ}
    (hJ : J ≤ n) (hξ : ξ J ≠ 0) (hS : J ∉ S) :
    realRootCount (kacPolynomial ξ n) (Ioc 0 r) ≤
      realRootCount (kacPolynomial (kacEulerEliminate S ξ) n) (Ioc 0 r) + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show kacEulerEliminate ∅ ξ=ξ by funext i; simp [kacEulerEliminate], Finset.card_empty,add_zero]
  | @insert j S hj ih =>
    have hS' : J ∉ S := fun h => hS (mem_insert_of_mem h)
    have he : kacEulerEliminate (insert j S) ξ = kacEulerShift j (kacEulerEliminate S ξ) := by
      funext i
      simp only [kacEulerEliminate,kacEulerShift, prod_insert hj,mul_assoc]
    have hQ := kacPolynomial_eulerEliminate_ne_zero hJ hξ hS
    rw [he] at hQ ⊢
    have hb := realRootCount_le_eulerShift_add_one j (kacEulerEliminate S ξ) n r hQ
    have ha := ih hS'
    rw [card_insert_of_notMem hj]
    omega

end KacLimitSet2611

