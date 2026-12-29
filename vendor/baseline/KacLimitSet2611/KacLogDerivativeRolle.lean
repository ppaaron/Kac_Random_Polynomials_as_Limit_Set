import KacLimitSet2611.RolleFactorialBound
import KacLimitSet2611.KacOriginJetSmallBox

/-! A finite root set forces the low-order logarithmic derivative jet to
be small whenever a common bound for the high derivative is available. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem hasDerivAt_iteratedDeriv_kacLogCoordinateEval
    (ξ : ℕ → ℝ) (n q : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv q (kacLogCoordinateEval ξ n))
      (iteratedDeriv (q+1) (kacLogCoordinateEval ξ n) x) x := by
  have hm : Differentiable ℝ (iteratedDeriv q (kacLogCoordinateEval ξ n)) := by
    rw [iteratedDeriv_kacLogCoordinateEval]
    unfold kacLogDerivativeWeight
    fun_prop
  simpa only [iteratedDeriv_succ] using (hm x).hasDerivAt

theorem abs_iteratedDeriv_kacLogCoordinateEval_le_of_roots
    (ξ : ℕ → ℝ) (n : ℕ) (S : Finset ℝ) {a b B : ℝ} (hab : a≤b)
    (hS : ∀ t∈S,t∈Icc a b) (hZ : ∀ t∈S,kacLogCoordinateEval ξ n t=0)
    {q : ℕ} (hq : q≤S.card) (hB : 0≤B)
    (hD : ∀ t∈Icc a b, |iteratedDeriv S.card (kacLogCoordinateEval ξ n) t|≤B) :
    |iteratedDeriv q (kacLogCoordinateEval ξ n) a| ≤
      B*(b-a)^(S.card-q)/((S.card-q).factorial:ℝ) := by
  classical
  let g (k : ℕ) := iteratedDeriv k (kacLogCoordinateEval ξ n)
  have hg (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g (k+1) t) t :=
    hasDerivAt_iteratedDeriv_kacLogCoordinateEval ξ n k t
  let z := S.orderEmbOfFin (k:=S.card) rfl
  have hz (i : Fin S.card) : z i∈S := S.orderEmbOfFin_mem rfl _
  obtain ⟨w,hw,hwi,hw0⟩ := exists_ordered_derivative_ladder_zeros g hg z.strictMono
    (fun i => hS (z i) (hz i)) (fun i => by simpa only [g,iteratedDeriv_zero] using hZ (z i) (hz i)) hq
  let U := (Finset.univ : Finset (Fin (S.card-q))).image w
  have hUC : U.card=S.card-q := by
    unfold U
    rw [Finset.card_image_of_injective _ hw.injective,Finset.card_univ,Fintype.card_fin]
  let G (k : ℕ) := g (q+k)
  have hG (k : ℕ) (t : ℝ) : HasDerivAt (G k) (G (k+1) t) t := by
    simpa only [G,Nat.add_assoc] using hg (q+k) t
  have hU (t : ℝ) (ht : t∈U) : t∈Icc a b := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hwi i
  have hZ' (t : ℝ) (ht : t∈U) : G 0 t=0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    simpa only [G,Nat.add_zero] using hw0 i
  have hB' (t : ℝ) (ht : t∈Icc a b) : |G U.card t|≤B := by
    simp only [G,hUC,Nat.add_sub_of_le hq,g]
    exact hD t ht
  simpa only [G,g,Nat.add_zero,hUC] using
    abs_le_of_root_finset_derivative_bound G hG U (left_mem_Icc.mpr hab) hU hZ' hB hB'

theorem abs_normalizedLogJet_eq_abs_iteratedDeriv_div {d : ℕ}
    (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) (q₀ : ℕ) (F : Finset ℕ) (j : Fin d) :
    |kacNormalizedLogJet t q₀ F (Finset.range (n+1)) ξ j| =
      |iteratedDeriv (q₀+j.val) (kacLogCoordinateEval ξ n) t| /
        kacLogDerivativeScale F t (q₀+j.val) := by
  let q := q₀+j.val
  let R := kacLogDerivativeScale F t q
  have hR : 0≤R := by unfold R kacLogDerivativeScale; positivity
  rw [iteratedDeriv_kacLogCoordinateEval]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  change |∑ i ∈ Finset.range (n+1),(kacLogDerivativeWeight t q i/R)*ξ i|=
    |∑ i ∈ Finset.range (n+1),ξ i*kacLogDerivativeWeight t q i|/R
  have he (i : ℕ) : (kacLogDerivativeWeight t q i/R)*ξ i =
      (ξ i*kacLogDerivativeWeight t q i)/R := by ring
  simp only [he,←Finset.sum_div,abs_div,abs_of_nonneg hR]

end KacLimitSet2611

