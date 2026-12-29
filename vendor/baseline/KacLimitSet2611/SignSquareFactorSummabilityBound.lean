import KacLimitSet2611.ModularSquareFactorBounds
import KacLimitSet2611.SignSquareFactorScales

/-! Combining the two modular estimates gives a summable probability
bound for a sign polynomial to possess a monic square factor of
degree at least two. -/
open Filter Polynomial Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def signMediumSquarePatterns (N : ℕ) : Finset (Fin N → Bool) :=
  (range (signSquareFactorCutoff N+1)).biUnion
    (fun d => if 2≤d then modularSquareFactorSignPatterns (signSquareFactorModulus N) d N else ∅)

noncomputable def signLargeSquarePatterns (N : ℕ) : Finset (Fin N → Bool) :=
  (range (N+1)).biUnion
    (fun d => if 2≤d ∧ signSquareFactorCutoff N<d ∧ 2*d≤N
      then modularSquareFactorSignPatterns 3 d N else ∅)

noncomputable def signSquarePatterns (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  exact signMediumSquarePatterns N ∪ signLargeSquarePatterns N

private theorem signPatterns_biUnion_fraction_le {ι : Type*} {N : ℕ} (S : Finset ι)
    (F : ι → Finset (Fin N → Bool)) {C : ℝ}
    (h : ∀ i∈S, ((F i).card:ℝ)/(2:ℝ)^N≤C) :
    ((S.biUnion F).card:ℝ)/(2:ℝ)^N≤(S.card:ℝ)*C := by
  classical
  calc
    _ ≤ ((∑ i ∈ S,(F i).card:ℕ):ℝ)/(2:ℝ)^N :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
    _ = ∑ i ∈ S,((F i).card:ℝ)/(2:ℝ)^N := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _i ∈ S,C := sum_le_sum h
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

private theorem large_cutoff_factor_bound {N d : ℕ} (hN : 1≤N)
    (hd : signSquareFactorCutoff N≤d) :
    (3/4:ℝ)^d≤((N:ℝ)^4)⁻¹ := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hcast : (signSquareFactorCutoff N:ℝ)≤d := Nat.cast_le.mpr hd
  have h := (Nat.le_ceil (16*Real.log (N:ℝ))).trans hcast
  have hlog : Real.log (3/4:ℝ)≤ -1/4 := by
    have hm := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
    norm_num at hm ⊢
    exact hm
  have he : (d:ℝ)*Real.log (3/4:ℝ)≤ -4*Real.log (N:ℝ) := by
    nlinarith only [h,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) d)]
  calc
    _ = Real.exp ((d:ℝ)*Real.log (3/4:ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    _ ≤ Real.exp (-4*Real.log (N:ℝ)) := Real.exp_le_exp.mpr he
    _ = _ := by rw [neg_mul,Real.exp_neg,show (4:ℝ)=(4:ℕ) by norm_num,
      Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hn)]

private theorem inv_product_monic_degree_le {q : ℝ} {d : ℕ}
    (hq : 1≤q) (hd : 2≤d) :
    q^(d-1)*(q^(2*d))⁻¹≤(q^3)⁻¹ := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have h : (d-1)+(d+1)=2*d := by omega
  have he : q^(2*d)=q^(d-1)*q^(d+1) := by rw [←pow_add,h]
  rw [he]
  have hc : q^(d-1)*(q^(d-1)*q^(d+1))⁻¹=(q^(d+1))⁻¹ := by
    field_simp [(pow_pos hq₀ _).ne']
  rw [hc]
  exact inv_anti₀ (pow_pos hq₀ _) (pow_le_pow_right₀ hq (by omega))

theorem eventually_card_signSquarePatterns_fraction_le :
    ∀ᶠ N : ℕ in atTop, ((signSquarePatterns N).card:ℝ)/(2:ℝ)^N ≤
      10*(N:ℝ)^(-23/20:ℝ) := by
  filter_upwards [eventually_signSquareFactor_scales,eventually_signSquareFactor_modular_error,
    eventually_ge_atTop (1:ℕ)] with N hS hErr hN
  classical
  let r := (N:ℝ)^(1/20:ℝ)
  let q := signSquareFactorModulus N
  let D := signSquareFactorCutoff N
  obtain ⟨hR,hD,hlog,hqlo,hqhi⟩ := hS
  change 1728≤r at hR
  change (D:ℝ)≤r at hD
  change r^8≤(q:ℝ) at hqlo
  have hr₁ : 1≤r := by linarith only [hR]
  have hr₀ : 0<r := zero_lt_one.trans_le hr₁
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hN₀ : (0:ℝ)<N := zero_lt_one.trans_le hN₁
  have hq₁ : (1:ℝ)≤q := (one_le_pow₀ hr₁).trans hqlo
  have hPow : r^20=(N:ℝ) := by
    unfold r
    rw [←Real.rpow_natCast,←Real.rpow_mul hN₀.le]
    norm_num
  have hNinv : (N:ℝ)⁻¹^3≤(r^24)⁻¹ := by
    rw [inv_pow,←hPow,←pow_mul]
    exact inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_right₀ hr₁ (by norm_num))
  have hNinv' : (N:ℝ)⁻¹^3≤(r^23)⁻¹ := hNinv.trans
    (inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_right₀ hr₁ (by norm_num)))
  have hQinv : ((q:ℝ)^3)⁻¹≤(r^24)⁻¹ := by
    apply inv_anti₀ (pow_pos hr₀ _)
    have hh := pow_le_pow_left₀ (pow_nonneg hr₀.le 8) hqlo 3
    rwa [←pow_mul] at hh
  have hM : ((signMediumSquarePatterns N).card:ℝ)/(2:ℝ)^N ≤
      ((D:ℝ)+1)*(4*(r^24)⁻¹) := by
    unfold signMediumSquarePatterns
    have hCard : ((range (D+1)).card:ℝ)=(D:ℝ)+1 := by simp
    rw [←hCard]
    apply signPatterns_biUnion_fraction_le
    intro d hdS
    have hdD : d≤D := Nat.le_of_lt_succ (mem_range.mp hdS)
    by_cases hd : 2≤d
    · rw [if_pos hd]
      letI : NeZero q := ⟨(signSquareFactorModulus_odd N).pos.ne'⟩
      have hh := card_modular_squareFactors_fraction_le (N:=N)
        (signSquareFactorModulus_odd N) (show 0<d by omega)
      apply hh.trans
      have hA := (inv_product_monic_degree_le hq₁ hd).trans hQinv
      have hB := (hErr d (show 0<d by omega) hdD).trans hNinv
      nlinarith only [hA,hB]
    · simp only [if_neg hd,card_empty,Nat.cast_zero,zero_div]
      positivity
  have hL : ((signLargeSquarePatterns N).card:ℝ)/(2:ℝ)^N≤((N:ℝ)+1)*((N:ℝ)^4)⁻¹ := by
    unfold signLargeSquarePatterns
    have hCard : ((range (N+1)).card:ℝ)=(N:ℝ)+1 := by simp
    rw [←hCard]
    apply signPatterns_biUnion_fraction_le
    intro d _
    by_cases hd : 2≤d ∧ signSquareFactorCutoff N<d ∧ 2*d≤N
    · rw [if_pos hd]
      exact (card_modThree_squareFactors_fraction_le (show 0<d by omega) hd.2.2).trans
        (large_cutoff_factor_bound hN hd.2.1.le)
    · simp only [if_neg hd,card_empty,Nat.cast_zero,zero_div]
      positivity
  have hMb : ((D:ℝ)+1)*(4*(r^24)⁻¹)≤8*(r^23)⁻¹ := calc
    _ ≤ (2*r)*(4*(r^24)⁻¹) := mul_le_mul_of_nonneg_right (by linarith only [hD,hr₁]) (by positivity)
    _ = _ := by field_simp [hr₀.ne']; ring
  have hLb : ((N:ℝ)+1)*((N:ℝ)^4)⁻¹≤2*(r^23)⁻¹ := calc
    _ ≤ (2*(N:ℝ))*((N:ℝ)^4)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [hN₁]) (by positivity)
    _ = 2*(N:ℝ)⁻¹^3 := by field_simp [hN₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hNinv' (by norm_num)
  have hu : ((signSquarePatterns N).card:ℝ)/(2:ℝ)^N≤
      ((signMediumSquarePatterns N).card:ℝ)/(2:ℝ)^N+
      ((signLargeSquarePatterns N).card:ℝ)/(2:ℝ)^N := by
    rw [←add_div,signSquarePatterns]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le _ _) (by positivity)
  have hInv : (r^23)⁻¹=(N:ℝ)^(-23/20:ℝ) := by
    unfold r
    rw [←Real.rpow_natCast,←Real.rpow_mul hN₀.le,←Real.rpow_neg hN₀.le]
    norm_num
  rw [←hInv]
  linarith only [hu,hM,hL,hMb,hLb]

end KacLimitSet2611
