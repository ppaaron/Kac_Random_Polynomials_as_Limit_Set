import KacLimitSet2611.OrderedRolle

/-! A factorial gain in the derivative bound for functions with many
distinct real zeros in a closed interval. -/
open Set Finset Polynomial
open scoped BigOperators

namespace KacLimitSet2611

theorem abs_le_of_root_finset_derivative_bound
    (g : ℕ → ℝ → ℝ) (hD : ∀ k x, HasDerivAt (g k) (g (k+1) x) x)
    (S : Finset ℝ) {a b B x : ℝ} (hx : x∈Icc a b)
    (hS : ∀ r∈S,r∈Icc a b) (hz : ∀ r∈S,g 0 r=0)
    (hB : 0≤B) (hbnd : ∀ t∈Icc a b, |g S.card t|≤B) :
    |g 0 x| ≤ B*(b-a)^S.card/(S.card.factorial:ℝ) := by
  classical
  have hab : 0≤b-a := sub_nonneg.mpr (hx.1.trans hx.2)
  have hf : 0<(S.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_cases hxS : x∈S
  · rw [hz x hxS,abs_zero]
    positivity
  let P : ℝ[X] := ∏ r∈S,(X-C r)
  have hP (z : ℝ) : P.eval z = ∏ r∈S,(z-r) := by
    simp only [P,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have hP₀ : P.eval x ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun hh => hxS (hh ▸ hr)))
  let c := g 0 x/P.eval x
  let G (k : ℕ) (t : ℝ) := g k t-c*((Polynomial.derivative^[k]) P).eval t
  have hG (k : ℕ) (t : ℝ) : HasDerivAt (G k) (G (k+1) t) t := by
    have hd := (hD k t).sub ((((Polynomial.derivative^[k]) P).hasDerivAt t).const_mul c)
    simpa only [G,Function.iterate_succ_apply'] using hd
  have hxG : G 0 x=0 := by
    simp only [G,Function.iterate_zero_apply,c,div_mul_cancel₀ _ hP₀,sub_self]
  have hSG (z : ℝ) (h : z∈S) : G 0 z=0 := by
    have hp : P.eval z=0 := by rw [hP]; exact Finset.prod_eq_zero h (sub_self z)
    simp only [G,Function.iterate_zero_apply,hp,mul_zero,sub_zero,hz z h]
  let T := insert x S
  have hT : T.card=S.card+1 := Finset.card_insert_of_notMem hxS
  have ht (r : ℝ) (hr : r∈T) : r∈Icc a b := by
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hx
    · exact hS r h
  have htz (r : ℝ) (hr : r∈T) : G 0 r=0 := by
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hxG
    · exact hSG r h
  let z := T.orderEmbOfFin hT
  have hzT (i : Fin (S.card+1)) : z i∈T := T.orderEmbOfFin_mem hT i
  obtain ⟨w,_,hwi,hw0⟩ :=
    exists_ordered_derivative_ladder_zeros G hG z.strictMono
      (fun i => ht _ (hzT i)) (fun i => htz _ (hzT i)) (Nat.le_succ S.card)
  let t := w ⟨0,by omega⟩
  have htI : t∈Icc a b := hwi _
  have htZ : G S.card t=0 := hw0 _
  have hp : (Polynomial.derivative^[S.card]) P=(S.card.factorial:ℝ[X]) := by
    unfold P
    rw [Polynomial.iterate_derivative_prod_X_sub_C (le_refl S.card)]
    simp
  have hcD : g S.card t=c*(S.card.factorial:ℝ) := by
    change g S.card t-c*((Polynomial.derivative^[S.card]) P).eval t=0 at htZ
    rw [hp,Polynomial.eval_natCast,sub_eq_zero] at htZ
    exact htZ
  have hc : |c|≤B/(S.card.factorial:ℝ) := by
    apply (le_div_iff₀ hf).mpr
    have h := hbnd t htI
    rwa [hcD,abs_mul,abs_of_pos hf] at h
  have hprod : |P.eval x|≤(b-a)^S.card := by
    rw [hP,Finset.abs_prod]
    refine (Finset.prod_le_prod (s:=S) (f:=fun i : ℝ => |x-i|)
      (g:=fun _ => b-a) (fun i _ => abs_nonneg _) ?_).trans_eq ?_
    · intro i hi
      have h := hS i hi
      exact abs_le.mpr ⟨by linarith only [hx.1,h.2],by linarith only [hx.2,h.1]⟩
    · simp
  have hcx : g 0 x=c*P.eval x := (div_mul_cancel₀ _ hP₀).symm
  rw [hcx,abs_mul]
  exact (mul_le_mul hc hprod (abs_nonneg _) (div_nonneg hB hf.le)).trans_eq (by ring)

end KacLimitSet2611

