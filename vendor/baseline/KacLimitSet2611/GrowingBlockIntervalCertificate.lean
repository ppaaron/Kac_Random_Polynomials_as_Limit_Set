import KacLimitSet2611.GrowingBlockVarianceSums
import KacLimitSet2611.GrowingBlockIntervalTails

/-! Convert the whole-block deviation into a bound on a physical interval,
using the two endpoint block prefixes. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def growingBlockIntervalVariance (d : ℕ → ℕ) (r : ℝ) (N u x y : ℕ) : ℝ :=
  (if x < growingBlockStart d u then (growingBlockStart d u:ℝ) else 0) +
    ((y-x:ℕ)+(d N:ℝ))*(d u:ℝ)^(r-1)

theorem abs_interval_le_of_growingBlockDeviation
    {d : ℕ → ℕ} (hd : ∀ k, 0<d k) (hm : Monotone d)
    {A a r M : ℝ} (hA : 0≤A) (ha : 0<a) (hr : r≤1) (hM : 0≤M)
    (X : ∀ k,Fin (d k) → ℝ) {N x y u : ℕ} (hxy : x≤y) (hyN : y≤N)
    (hcap : ∀ i < N, |concatenateGrowingBlocks hd X i| ≤ M*Real.log ((N:ℝ)+2))
    (hdev : |∑ k∈Ico (growingBlockCoordinate hd x).1 (growingBlockCoordinate hd y).1,
      ∑ j : Fin (d k),X k j| ≤
      growingBlockDeviation d A a r N (growingBlockCoordinate hd x).1 (growingBlockCoordinate hd y).1) :
    |∑ i∈Ico x y,concatenateGrowingBlocks hd X i| ≤
      (2*M+16/a)*((d N:ℝ)*Real.log ((N:ℝ)+2)) +
        (2*Real.sqrt (8*A))*Real.sqrt (Real.log ((N:ℝ)+2)*growingBlockIntervalVariance d r N u x y) := by
  let L := Real.log ((N:ℝ)+2)
  let k := (growingBlockCoordinate hd x).1
  let l := (growingBlockCoordinate hd y).1
  have hL : 0≤L := Real.log_nonneg (by have h := Nat.cast_nonneg (α:=ℝ) N; linarith)
  have hnx : (growingBlockCoordinate hd x).1≤N :=
    (growingBlockCoordinate_le_self hd x).trans (hxy.trans hyN)
  have hny : (growingBlockCoordinate hd y).1≤N :=
    (growingBlockCoordinate_le_self hd y).trans hyN
  have hdx : (d k:ℝ)≤(d N:ℝ) := Nat.cast_le.mpr (hm hnx)
  have hdy : (d l:ℝ)≤(d N:ℝ) := Nat.cast_le.mpr (hm hny)
  have hscale : Real.sqrt (d N:ℝ)≤(d N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    have h : (1:ℝ) ≤ d N := Nat.one_le_cast.mpr (hd N)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α:=ℝ) (d N))]
  let S := Finset.Ico k l
  let V := growingBlockIntervalVariance d r N u x y
  have hcut : k<u ↔ x < growingBlockStart d u := by
    have h := growingBlockIndex_mem (growingBlockCoordinate hd x)
    rw [growingBlockCoordinate_spec] at h
    have hk : growingBlockStart d k≤x := h.1
    have hk' : x<growingBlockStart d (k+1) := h.2
    exact ⟨fun hku => hk'.trans_le ((growingBlockStart_strictMono hd).monotone (Nat.succ_le_of_lt hku)),
      fun hx => lt_of_not_ge (fun hu => (not_lt_of_ge
        (((growingBlockStart_strictMono hd).monotone hu).trans hk)) hx)⟩
  have hv : ∑ i∈S,(d i:ℝ)^r ≤ V := by
    have h := sum_rpow_growingBlockLength_le hd hm hr hxy hyN u
    change ∑ i∈S,(d i:ℝ)^r ≤ (if k<u then (growingBlockStart d u:ℝ) else 0)+_ at h
    unfold V growingBlockIntervalVariance
    simpa only [hcut] using h
  have hx : |growingBlockPrefix hd X x| ≤ (d N:ℝ)*(M*L) :=
    (abs_growingBlockPrefix_le hd X (mul_nonneg hM hL)
      (fun i hi => hcap i (hi.trans_le (hxy.trans hyN)))).trans
      (mul_le_mul_of_nonneg_right hdx (mul_nonneg hM hL))
  have hy : |growingBlockPrefix hd X y| ≤ (d N:ℝ)*(M*L) :=
    (abs_growingBlockPrefix_le hd X (mul_nonneg hM hL)
      (fun i hi => hcap i (hi.trans_le hyN))).trans
      (mul_le_mul_of_nonneg_right hdy (mul_nonneg hM hL))
  have h₁ : Real.sqrt ((A*(∑ i∈S,(d i:ℝ)^r))*(8*L)) ≤
      Real.sqrt (8*A)*Real.sqrt (L*V) := by
    rw [← Real.sqrt_mul (by positivity : 0≤8*A)]
    apply Real.sqrt_le_sqrt
    have he := mul_le_mul_of_nonneg_right hv (mul_nonneg (by positivity : 0≤8*A) hL)
    convert he using 1 <;> ring
  have h₂ : (8*L)/(a/Real.sqrt (d N:ℝ)) ≤ (8/a)*((d N:ℝ)*L) := by
    rw [div_div_eq_mul_div]
    have h := mul_le_mul_of_nonneg_right hscale (mul_nonneg (by norm_num : (0:ℝ)≤8) hL)
    apply (div_le_iff₀ ha).mpr
    rw [show 8/a*((d N:ℝ)*L)*a=8*L*(d N:ℝ) by field_simp [ha.ne']]
    nlinarith only [h]
  rw [sum_Ico_concatenateGrowingBlocks hd X hxy]
  apply (abs_add_le _ _).trans
  refine (add_le_add hdev ((abs_sub _ _).trans (add_le_add hy hx))).trans ?_
  change 2*(Real.sqrt ((A*(∑ i∈S,(d i:ℝ)^r))*(8*L))+
    (8*L)/(a/Real.sqrt (d N:ℝ)))+((d N:ℝ)*(M*L)+(d N:ℝ)*(M*L)) ≤ _
  change _ ≤ (2*M+16/a)*((d N:ℝ)*L)+(2*Real.sqrt (8*A))*Real.sqrt (L*V)
  linarith only [h₁,h₂,show (2*M+16/a)*((d N:ℝ)*L) =
    2*((d N:ℝ)*(M*L)) + 2*((8/a)*((d N:ℝ)*L)) by ring]

end KacLimitSet2611

