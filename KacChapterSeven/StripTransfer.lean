import KacChapterSeven.ShiftedControl

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem strip_transfer {x g : Path} {n : ℕ} {A U E β T : ℝ}
    (hn : 0 < n) (ht : 1 ≤ T) (he : 0 ≤ E) (ha : 10*T ≤ A)
    (hex : Real.exp 4 ≤ A) (hna : A ≤ n)
    (herr : 3*(U + E * Real.sqrt n + 1) ≤ Real.sqrt n / A^3)
    (h : SignedIntervals n U E x g) (hb : |β| ≤ 1)
    (hg : g ∉ alternatingLoss T n) (hg' : g ∉ stripLoss A n) :
    realRootCount (kacPolynomial (tiltedPath n β x) n) (Icc (1-A/n) 1) ≤
      (sampleCount A + 1)*sampleCount A := by
  have hp : 1 ≤ A := by linarith only [ht,ha]
  have hp' := zero_lt_one.trans_le hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv := tapered_partial (x := g) (H := T*Real.sqrt ((n:ℝ)+1)) hn (fun j hj =>
    (lt_of_not_ge (fun hge => hg ⟨j,hj,hge⟩)).le)
  apply strip_cover hn (by linarith) hex hna
  · intro j hj
    have hd := (h.tapered_error hn he hb j hj).trans herr
    rw [Finset.sum_sub_distrib] at hd
    have hs : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt n := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
    have hu := div_le_self (Real.sqrt_nonneg (n:ℝ)) (one_le_pow₀ hp (n:=3))
    have hw := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range j, tiltedPath n β x i)
      (∑ i ∈ Finset.range j, tapered n g i)
    linarith only [hd,hv j hj,hu,hw,mul_le_mul_of_nonneg_left hs (zero_le_one.trans ht),
      mul_le_mul_of_nonneg_right (show 6*T+1 ≤ A by linarith only [ha,ht]) (Real.sqrt_nonneg (n:ℝ))]
  · intro i hi
    let y := stripSite A n i
    have hy := stripSite_range hp'.le n i
    have hy' : y ∈ Icc 0 1 := ⟨(sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hna)).trans hy.1,hy.2⟩
    have hv' : 2*Real.sqrt n / A^3 < |kacEval (tapered n g) n y| :=
      lt_of_not_ge (fun hge => hg' (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi),hge⟩))
    have hd := (h.tapered_value hn he hb hy').trans herr
    rw [abs_sub_comm] at hd
    have hw := abs_sub_abs_le_abs_sub (kacEval (tapered n g) n y) (kacEval (tiltedPath n β x) n y)
    rw [mul_div_assoc] at hv'
    linarith only [hv',hd,hw]

end KacChapterSeven
