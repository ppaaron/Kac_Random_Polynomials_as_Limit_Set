import KacLimitSet2611.KacLogJetPeakBounds
import KacLimitSet2611.KacLogJetQuantitativeVandermonde

/-! Normalizing the log-derivative rows and comparing the column weights
to their peak gives an explicit bound for each coordinate of the inverse. -/
open Finset Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem kacLogDerivativeScale_pos_of_mem {F : Finset ℕ} {t : ℝ} {q j : ℕ}
    (hj : j∈F) (hj₀ : 0 < j) : 0 < kacLogDerivativeScale F t q := by
  unfold kacLogDerivativeScale
  apply Real.sqrt_pos.mpr
  have hpos : 0 < kacLogDerivativeWeight t q j :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hj₀) _) (Real.exp_pos _)
  exact (pow_pos hpos 2).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg _) hj)

noncomputable def kacLogJetInverseBound (F : Finset ℕ) (q₀ d : ℕ)
    (R step H : ℝ) : ℝ :=
  Real.sqrt (F.card:ℝ)*Real.exp (H^2/(q₀:ℝ))*(4:ℝ)^(d-1)*R^(d-1) /
    (step^(d-1)*((d-1).factorial:ℝ))

theorem abs_coordinate_le_logJetInverseBound
    {d q₀ : ℕ} (hq : 0 < q₀) {t : ℝ} (ht : 0 < t)
    (F : Finset ℕ) (v : Fin d → ℕ) (s u : Fin d → ℝ) (hs : ∀ i,0 < s i)
    {a step R H D : ℝ} (hstep : 0 < step) (hD : 0 ≤ D)
    (hnode : ∀ j, t*(v j:ℝ)=a+step*(j.val:ℝ))
    (hZ : ∀ j, (q₀:ℝ) ≤ t*(v j:ℝ) ∧ t*(v j:ℝ) ≤ (q₀:ℝ)+H ∧ t*(v j:ℝ) ≤ R)
    (hR : ∀ i : Fin d, ((q₀+i.val:ℕ):ℝ) ≤ R)
    (hsn : ∀ i : Fin d, t^(q₀+i.val)*s i ≤ Real.sqrt (F.card:ℝ)*kacLogDerivativePeak (q₀+i.val))
    (hbound : ∀ j, |((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j| ≤ D)
    (i : Fin d) :
    |u i| ≤ D*kacLogJetInverseBound F q₀ d R step H := by
  let P := kacLogDerivativePeak q₀
  let Q := Real.exp (H^2/(q₀:ℝ))
  let C := P/Q
  let W := t^(q₀+i.val)*s i
  let K := step^(d-1)*((d-1).factorial:ℝ)
  let U := (2:ℝ)^(d-1)*((d-1).choose i.val:ℝ)*R^(d-1-i.val)
  have hq₀ : 0 < (q₀:ℝ) := Nat.cast_pos.mpr hq
  have hP : 0 < P := kacLogDerivativePeak_pos q₀
  have hQ : 0 < Q := Real.exp_pos _
  have hC : 0 < C := div_pos hP hQ
  have hW : 0 < W := mul_pos (pow_pos ht _) (hs i)
  have hK : 0 < K := by unfold K; positivity
  have hR₀ : 0 ≤ R := le_trans (Nat.cast_nonneg _) (hR i)
  have hU : 0 ≤ U := by unfold U; positivity
  have hcol (j : Fin d) : C ≤ (t*(v j:ℝ))^q₀*Real.exp (-t*(v j:ℝ)) := by
    let x := t*(v j:ℝ)
    have hs' : (x-(q₀:ℝ))^2 ≤ H^2 := pow_le_pow_left₀ (sub_nonneg.mpr (hZ j).1)
      (by linarith only [(hZ j).2.1] : x-(q₀:ℝ)≤H) 2
    have he' := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hs' hq₀.le))
    have he : C=P*Real.exp (-(H^2/(q₀:ℝ))) := by unfold C Q; rw [div_eq_mul_inv,Real.exp_neg]
    rw [he]
    refine (mul_le_mul_of_nonneg_left he' hP.le).trans ?_
    simpa only [neg_mul] using logDerivativePeak_mul_exp_sq_le hq (hZ j).1
  have hn (j : Fin d) : |a+step*(j.val:ℝ)|≤R := by
    rw [←hnode,abs_of_nonneg (hq₀.le.trans (hZ j).1)]
    exact (hZ j).2.2
  have hscale : W ≤ Real.sqrt (F.card:ℝ)*R^i.val*P := by
    refine (hsn i).trans ?_
    calc
      _ ≤ Real.sqrt (F.card:ℝ)*(((q₀+i.val:ℕ):ℝ)^i.val*P) :=
        mul_le_mul_of_nonneg_left (kacLogDerivativePeak_add_le q₀ i.val) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (F.card:ℝ)*(R^i.val*P) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR i) _) hP.le)
        (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h := abs_logJetBlock_rowFactor_mul_le_of_transpose_mulVec_bound ht.ne' q₀ v s u
    hstep hD hC hnode hn hcol hbound i
  have he : (t⁻¹)^(q₀+i.val)/s i=W⁻¹ := by rw [inv_pow,div_eq_mul_inv,mul_inv]
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hW)] at h
  have hh : W⁻¹*|u i| ≤ ((D/C)*U)/K := by
    convert h using 1
    unfold U K
    ring
  have h' := mul_le_mul_of_nonneg_left hh hW.le
  rw [←mul_assoc,mul_inv_cancel₀ hW.ne',one_mul] at h'
  have hpow : R^i.val*R^(d-1-i.val)=R^(d-1) := by
    rw [←pow_add,show i.val+(d-1-i.val)=d-1 by have := i.isLt; omega]
  have hb : (2:ℝ)^(d-1)*((d-1).choose i.val:ℝ) ≤ (4:ℝ)^(d-1) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (Nat.choose_le_two_pow (d-1) i.val)
    push_cast at h
    calc
      _ ≤ (2:ℝ)^(d-1)*(2:ℝ)^(d-1) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [←mul_pow]; norm_num
  refine h'.trans ?_
  calc
    _ ≤ (Real.sqrt (F.card:ℝ)*R^i.val*P)*(((D/C)*U)/K) :=
      mul_le_mul_of_nonneg_right hscale (div_nonneg (mul_nonneg (div_nonneg hD hC.le) hU) hK.le)
    _ = (D*Real.sqrt (F.card:ℝ)*Q*R^(d-1)*((2:ℝ)^(d-1)*((d-1).choose i.val:ℝ)))/K := by
      unfold C U
      rw [div_div_eq_mul_div]
      calc
        _ = (D*Real.sqrt (F.card:ℝ)*Q*(R^i.val*R^(d-1-i.val))*
            ((2:ℝ)^(d-1)*((d-1).choose i.val:ℝ)))/K := by field_simp [hP.ne',hQ.ne']
        _ = _ := by rw [hpow]
    _ ≤ (D*Real.sqrt (F.card:ℝ)*Q*R^(d-1)*(4:ℝ)^(d-1))/K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hK.le
    _ = _ := by unfold kacLogJetInverseBound Q K; ring

end KacLimitSet2611
