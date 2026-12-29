import KacLimitSet2611.KacLogJetInverseBound
import KacLimitSet2611.KacOriginDimensionExponent

/-! The explicit inverse bound has the required exponential growth
in the derivative order when the selected dimension is a small fraction. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem sqrt_dim_mul_logJetInverseBound_le_of_scales
    {d q₀ : ℕ} (hd : 2≤d) (F : Finset ℕ)
    {t h η a C_F C_R R step H γ : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hη : 0 < η) (ha : 0 < a)
    (hF₀ : 0 ≤ C_F) (hR₀ : 0 ≤ R) (hstep : 1/2 ≤ step) (hH₀ : 0≤H)
    (hD : (d:ℝ)≤η*h) (hD₁ : η*h/2≤((d-1:ℕ):ℝ))
    (hq : a*h≤(q₀:ℝ)) (hF : (F.card:ℝ)≤C_F*h/t)
    (hR : R≤C_R*h) (hH : H≤3*η*h)
    (hbase : 1≤16*Real.exp 1*C_R/η)
    (hexp : η*Real.log (16*Real.exp 1*C_R/η)+9*η^2/a≤γ) :
    Real.sqrt (d:ℝ)*kacLogJetInverseBound F q₀ d R step H ≤
      (Real.sqrt (η*C_F)*h/Real.sqrt t)*Real.exp (γ*h) := by
  let n := d-1
  let B := 16*Real.exp 1*C_R/η
  have hn : 0 < n := by unfold n; omega
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnD : (n:ℝ)≤η*h :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hD
  have hs : 0 < step := by linarith only [hstep]
  have hq₀ : 0 < (q₀:ℝ) := (mul_pos ha hh).trans_le hq
  have hFO : 0 ≤ (C_F*h/t) := by positivity
  have hRoot : Real.sqrt (d:ℝ)*Real.sqrt (F.card:ℝ) ≤ Real.sqrt (η*C_F)*h/Real.sqrt t := by
    have hh' := mul_le_mul hD hF (Nat.cast_nonneg _) (by positivity : 0 ≤ η*h)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),div_pow,mul_pow,
      Real.sq_sqrt (by positivity : 0≤η*C_F),Real.sq_sqrt ht.le]
    exact hh'.trans_eq (by ring)
  have hA : H^2/(q₀:ℝ)≤(9*η^2/a)*h := by
    have h₁ : H^2≤(3*η*h)^2 := pow_le_pow_left₀ hH₀ hH _
    calc
      _ ≤ (3*η*h)^2/(q₀:ℝ) := div_le_div_of_nonneg_right h₁ hq₀.le
      _ ≤ (3*η*h)^2/(a*h) := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ha hh) hq
      _ = _ := by field_simp [ha.ne',hh.ne']; ring
  have hB₀ : 0 < B := zero_lt_one.trans_le hbase
  have hK : (4*R)^n/(step^n*(n.factorial:ℝ)) ≤
      Real.exp ((η*Real.log B)*h) := by
    let U := 4*Real.exp 1*R/(step*(n:ℝ))
    have hU : 0 ≤ U := by unfold U; positivity
    have hfac : ((n:ℝ)/Real.exp 1)^n≤(n.factorial:ℝ) := div_exp_pow_le_nat_factorial hn
    have hq : 0 < ((n:ℝ)/Real.exp 1)^n := by positivity
    have hDen : η*h/4 ≤ step*(n:ℝ) := by
      have h := mul_le_mul hstep hD₁ (by positivity : 0≤η*h/2) hs.le
      linarith only [h]
    have hNum := mul_le_mul_of_nonneg_left hR (show 0≤4*Real.exp 1 by positivity)
    have hcR : 0≤C_R := by
      by_contra! h
      have hn := mul_neg_of_neg_of_pos h hh
      linarith only [hR,hR₀,hn]
    have hUb : U≤B := by
      unfold U B
      calc
        _ ≤ 4*Real.exp 1*(C_R*h)/(step*(n:ℝ)) :=
          div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hNum) (by positivity)
        _ ≤ 4*Real.exp 1*(C_R*h)/(η*h/4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        _ = _ := by field_simp [hη.ne',hh.ne']; ring
    calc
      _ ≤ (4*R)^n/(step^n*(((n:ℝ)/Real.exp 1)^n)) :=
        div_le_div_of_nonneg_left (pow_nonneg (by positivity) _) (mul_pos (pow_pos hs _) hq)
          (mul_le_mul_of_nonneg_left hfac (pow_nonneg hs.le _))
      _ = U^n := by unfold U; rw [←mul_pow,←div_pow]; congr 1; field_simp [hs.ne',hn₀.ne']
      _ ≤ B^n := pow_le_pow_left₀ hU hUb _
      _ ≤ B^(η*h) := by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hbase hnD
      _ = _ := by rw [Real.rpow_def_of_pos hB₀]; congr 1; ring
  have hExp : Real.exp (H^2/(q₀:ℝ))*Real.exp ((η*Real.log B)*h)≤Real.exp (γ*h) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show η*Real.log B+9*η^2/a≤γ from hexp) hh.le
    nlinarith only [h,hA]
  unfold kacLogJetInverseBound
  calc
    _ = (Real.sqrt (d:ℝ)*Real.sqrt (F.card:ℝ))*
        (Real.exp (H^2/(q₀:ℝ))*((4*R)^n/(step^n*(n.factorial:ℝ)))) := by
      rw [mul_pow]
      unfold n
      ring
    _ ≤ (Real.sqrt (η*C_F)*h/Real.sqrt t)*
        (Real.exp (H^2/(q₀:ℝ))*Real.exp ((η*Real.log B)*h)) := by
      exact mul_le_mul hRoot (mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)

end KacLimitSet2611
