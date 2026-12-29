import KacLimitSet2611.KacLogJetInverseBound
import KacLimitSet2611.TransposeSquareNormLower

/-! Apply the coordinate inverse estimate to the Euclidean squared norm,
then transfer the bound from the transpose to the derivative block. -/
open Finset Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem kacLogJetBlock_sqNorm_lower
    {d q₀ : ℕ} (hd : 0 < d) (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (F : Finset ℕ) (hF : ∃ j∈F,0 < j) (v : Fin d → ℕ) (hv : Function.Injective v)
    {a step R H : ℝ} (hstep : 0 < step) 
    (hnode : ∀ j, t*(v j:ℝ)=a+step*(j.val:ℝ))
    (hZ : ∀ j, (q₀:ℝ) ≤ t*(v j:ℝ) ∧ t*(v j:ℝ) ≤ (q₀:ℝ)+H ∧ t*(v j:ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀+i.val:ℕ):ℝ) ≤ R) (z : Fin d → ℝ) :
    let s := fun i : Fin d => kacLogDerivativeScale F t (q₀+i.val)
    let A := kacLogJetBlock t q₀ v s
    let c := (Real.sqrt (d:ℝ)*kacLogJetInverseBound F q₀ d R step H)⁻¹
    c^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2 := by
  obtain ⟨j,hj,hj₀⟩ := hF
  let s (i : Fin d) := kacLogDerivativeScale F t (q₀+i.val)
  let A := kacLogJetBlock t q₀ v s
  let K := kacLogJetInverseBound F q₀ d R step H
  let c := (Real.sqrt (d:ℝ)*K)⁻¹
  have hs (i : Fin d) : 0 < s i := kacLogDerivativeScale_pos_of_mem hj hj₀
  have hR₀ : 0 < R :=
    (Nat.cast_pos.mpr (hq.trans_le (Nat.le_add_right _ _))).trans_le (hR ⟨0,hd⟩)
  have hFpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j,hj⟩)
  have hK : 0 < K := by unfold K kacLogJetInverseBound; positivity
  have hA : A.det≠0 := by
    have hv₀ (i : Fin d) : v i≠0 := by
      intro hh
      have hi := (hZ i).1
      rw [hh,Nat.cast_zero,mul_zero] at hi
      exact (not_le_of_gt (Nat.cast_pos.mpr hq)) hi
    exact kacLogJetBlock_det_ne_zero ht.ne' _ _ _ hv hv₀ (fun i => (hs i).ne')
  change c^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2
  apply sqNorm_lower_of_transpose_lower A hA _ z
  intro u
  let W := ∑ i : Fin d,((A.transpose *ᵥ u) i)^2
  let D := Real.sqrt W
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hbound (i : Fin d) : |((A.transpose *ᵥ u) i)|≤D := by
    apply (sq_le_sq₀ (abs_nonneg _) hD).mp
    rw [sq_abs,show D^2=W from Real.sq_sqrt hW]
    exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hcoord (i : Fin d) : (u i)^2≤W*K^2 := by
    have h := abs_coordinate_le_logJetInverseBound hq ht F v s u hs hstep hD hnode hZ hR
      (fun i => pow_mul_kacLogDerivativeScale_le F ht.le _) hbound i
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    change |u i|^2 ≤ (D*K)^2 at he
    rwa [sq_abs,mul_pow,show D^2=W from Real.sq_sqrt hW] at he
  have hsum : (∑ i : Fin d,(u i)^2) ≤ (d:ℝ)*(W*K^2) := by
    refine (Finset.sum_le_sum (fun i _ => hcoord i)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change c^2*(∑ i : Fin d,(u i)^2) ≤ W
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq ?_
  have hd₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  unfold c
  rw [inv_pow,mul_pow,Real.sq_sqrt hd₀.le]
  field_simp [hd₀.ne',hK.ne']

end KacLimitSet2611
