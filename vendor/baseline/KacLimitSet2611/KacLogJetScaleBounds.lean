import KacLimitSet2611.KacOriginJetGeometry
import KacLimitSet2611.KacLogJetPeakBounds
import Mathlib

/-! Elementary upper and lower estimates for the derivative scales.
The lower estimate uses a fixed-width neighborhood of the maximum. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem pow_mul_logDerivativeWeight {t : ℝ} (q i : ℕ) :
    t^q*kacLogDerivativeWeight t q i = (t*(i:ℝ))^q*Real.exp (-(t*(i:ℝ))) := by
  simp only [kacLogDerivativeWeight,mul_pow,mul_assoc,neg_mul]

theorem logDerivativeWeight_scaled_le_peak_mul_exp {q : ℕ} {x : ℝ}
    (hx : 4*(q:ℝ) ≤ x) :
    x^q*Real.exp (-x) ≤ kacLogDerivativePeak q*Real.exp (-x/4) := by
  have hx₀ : 0≤x := (by positivity : 0≤4*(q:ℝ)).trans hx
  have hPeak := pow_mul_exp_neg_le_logDerivativePeak (show 0≤x/2 by positivity) q
  have hExp : (2:ℝ)^q*Real.exp (-x/2) ≤ Real.exp (-x/4) := by
    have hle : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hle q)
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hx])
  calc
    _ = ((x/2)^q*Real.exp (-(x/2)))*((2:ℝ)^q*Real.exp (-x/2)) := by
      rw [show -(x/2)= -x/2 from by ring]
      rw [mul_mul_mul_comm,←mul_pow,←Real.exp_add]
      congr 1
      · congr 1
        ring
      · apply congrArg Real.exp
        ring
    _ ≤ _ := mul_le_mul hPeak hExp (by positivity) (kacLogDerivativePeak_pos _).le

theorem geometricDerivativeKernel_sum_le {t : ℝ} (ht : 0 < t) (ht₁ : t≤1) (F : Finset ℕ) :
    (∑ i ∈ F, Real.exp (-(t*(i:ℝ))/2)) ≤ 3/t := by
  let r := Real.exp (-t/2)
  have hr₀ : 0≤r := (Real.exp_pos _).le
  have hr₁ : r<1 := Real.exp_lt_one_iff.mpr (by linarith only [ht])
  have he (i : ℕ) : Real.exp (-(t*(i:ℝ))/2)=r^i := by
    change Real.exp (-(t*(i:ℝ))/2)=(Real.exp (-t/2))^i
    rw [←Real.exp_nat_mul]
    apply congrArg Real.exp
    ring
  simp only [he]
  refine ((summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum F (fun i _ => pow_nonneg hr₀ _)).trans ?_
  rw [tsum_geometric_of_lt_one hr₀ hr₁]
  have ht' : 0 < 1+t/2 := by linarith only [ht]
  have hExp' : 1+t/2 ≤ Real.exp (t/2) := by linarith only [Real.add_one_le_exp (t/2)]
  have hExp : r ≤ (1+t/2)⁻¹ := by
    simpa only [r,neg_div,Real.exp_neg] using
      (inv_le_inv₀ (Real.exp_pos _) ht').mpr hExp'
  have hden : (t/2)/(1+t/2) ≤ 1-r := by
    calc
      _ = 1-(1+t/2)⁻¹ := by field_simp [ht'.ne']; ring
      _ ≤ _ := sub_le_sub_left hExp _
  calc
    _ ≤ ((t/2)/(1+t/2))⁻¹ := (inv_le_inv₀ (sub_pos.mpr hr₁) (show 0<(t/2)/(1+t/2) by positivity)).mpr hden
    _ = 1+2/t := by field_simp [ht.ne',ht'.ne']; ring
    _ ≤ _ := by apply (le_div_iff₀ ht).mpr; field_simp [ht.ne']; linarith only [ht₁]

theorem pow_mul_kacLogDerivativeScale_le_sqrt_peak
    {t : ℝ} (ht : 0 < t) (ht₁ : t≤1) {q : ℕ} (hq : 0<q) (D : Finset ℕ) :
    t^q*kacLogDerivativeScale D t q ≤
      Real.sqrt (8*(q:ℝ)/t)*kacLogDerivativePeak q := by
  classical
  let P := kacLogDerivativePeak q
  let Q := ⌈4*(q:ℝ)/t⌉₊
  let DS := D.filter (fun i => i < Q)
  have hP : 0<P := kacLogDerivativePeak_pos _
  have hN : 1≤(q:ℝ) := by exact_mod_cast hq
  have hDS : (DS.card:ℝ)≤4*(q:ℝ)/t+1 := by
    have H : DS⊆Finset.range Q := fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card H
    rw [Finset.card_range] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hSmall (i : ℕ) (_hi : i∈DS) : (t^q*kacLogDerivativeWeight t q i)^2≤P^2 := by
    rw [pow_mul_logDerivativeWeight]
    have hx : 0 ≤ t*(i:ℝ) := by positivity
    exact pow_le_pow_left₀ (by positivity) (pow_mul_exp_neg_le_logDerivativePeak hx q) 2
  have hLarge (i : ℕ) (hi : i ∈ D\DS) :
      (t^q*kacLogDerivativeWeight t q i)^2≤P^2*Real.exp (-(t*(i:ℝ))/2) := by
    have hi' : Q ≤ i := by
      by_contra! he
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,he⟩)
    have hx : 4*(q:ℝ) ≤ t*(i:ℝ) := by
      have h : 4*(q:ℝ)/t ≤ (i:ℝ) := Nat.ceil_le.mp hi'
      exact (div_le_iff₀ ht).mp h |>.trans_eq (mul_comm (i:ℝ) t)
    rw [pow_mul_logDerivativeWeight]
    refine (pow_le_pow_left₀ (by positivity) (logDerivativeWeight_scaled_le_peak_mul_exp hx) 2).trans_eq ?_
    rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]
    congr 1
    apply congrArg Real.exp
    ring
  have hD : DS⊆D := Finset.filter_subset _ _
  apply (sq_le_sq₀ (by unfold kacLogDerivativeScale; positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤8*(q:ℝ)/t)]
  rw [kacLogDerivativeScale,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),Finset.mul_sum]
  simp only [←mul_pow]
  rw [←Finset.sum_sdiff hD]
  change ∑ i ∈ D\DS,(t^q*kacLogDerivativeWeight t q i)^2+
    ∑ i ∈ DS,(t^q*kacLogDerivativeWeight t q i)^2 ≤ (8*(q:ℝ)/t)*P^2
  calc
    _ ≤ (P^2*(3/t))+(4*(q:ℝ)/t+1)*P^2 := by
      apply add_le_add
      · refine (Finset.sum_le_sum hLarge).trans ?_
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geometricDerivativeKernel_sum_le ht ht₁ _) (sq_nonneg P)
      · refine (Finset.sum_le_sum hSmall).trans ?_
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hDS (sq_nonneg P)
    _ ≤ _ := by
      rw [mul_comm (P^2),←add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg P)
      apply (le_div_iff₀ ht).mpr
      rw [add_mul,add_mul,div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne',one_mul]
      linarith only [hN,ht₁]

theorem peak_div_sqrt_le_pow_mul_kacLogDerivativeScale
    {t : ℝ} (ht : 0 < t) (ht₁ : t≤1/2) (q : ℕ) (F : Finset ℕ)
    (hF : kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ F) :
    (kacLogDerivativePeak q*Real.exp (-1))/Real.sqrt (2*t) ≤
      t^q*kacLogDerivativeScale F t q := by
  let S := kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1
  have hP := kacLogDerivativePeak_pos q
  have htc : 0 < 2*t := by positivity
  have hS : (2*t)⁻¹≤(S.card:ℝ) := by
    simp only [S,kacOriginJetSupport,mul_one,Nat.card_Ico]
    rw [Nat.cast_sub (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) ht.le))]
    have h₁ := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg q) ht.le)
    have h₂ := Nat.le_ceil (((q:ℝ)+1)/t)
    have h₃ : (2*t)⁻¹≤1/t-1 := by
      have hh : (2*t)⁻¹=(1/2)/t := by field_simp [ht.ne']
      rw [hh]
      have hh : (1/2)/t + 1 ≤ 1/t := by
        apply (le_div_iff₀ ht).mpr
        rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul]
        linarith only [ht₁]
      linarith only [hh]
    have he : ((q:ℝ)+1)/t-(q:ℝ)/t=1/t := by rw [add_div]; ring
    linarith only [h₁,h₂,h₃,he]
  have hW (i : ℕ) (hi : i∈S) :
      (kacLogDerivativePeak q*Real.exp (-1))^2 ≤ (t^q*kacLogDerivativeWeight t q i)^2 := by
    have hi' := (mem_kacOriginJetSupport ht i).mp hi
    simp only [mul_one] at hi'
    rw [pow_mul_logDerivativeWeight]
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold kacLogDerivativePeak
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hi'.1 _)
      (Real.exp_le_exp.mpr (by linarith only [hi'.2])) (Real.exp_pos _).le (by positivity)
  apply (sq_le_sq₀ (by positivity) (by unfold kacLogDerivativeScale; positivity)).mp
  simp only [div_pow,Real.sq_sqrt htc.le,mul_pow,kacLogDerivativeScale,
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),Finset.mul_sum]
  simp only [←mul_pow]
  calc
    _ ≤ (S.card:ℝ)*(kacLogDerivativePeak q*Real.exp (-1))^2 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    _ = ∑ _i ∈ S,(kacLogDerivativePeak q*Real.exp (-1))^2 := by simp
    _ ≤ ∑ i ∈ S,(t^q*kacLogDerivativeWeight t q i)^2 := Finset.sum_le_sum hW
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hF (fun i _ _ => sq_nonneg _)

end KacLimitSet2611

