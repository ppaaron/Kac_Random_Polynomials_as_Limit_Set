import KacLimitSet2611.GrowingBlockVarianceSums

/-! Two families of block lengths for the local and endpoint comparisons.
The cutoff lies before the square-root scale in physical indices. -/
open Filter Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

noncomputable def kacCouplingLog (n : ℕ) : ℝ := Real.log ((n:ℝ)+2)

noncomputable def kacCouplingCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/8:ℝ)⌋₊

noncomputable def kacSubpowerBlockLength (k : ℕ) : ℕ :=
  min (k+1) ⌈Real.exp ((kacCouplingLog k)^(7/8:ℝ))⌉₊

noncomputable def kacPowerBlockLength (k : ℕ) : ℕ :=
  ⌈((k:ℝ)+1)^(1/4:ℝ)⌉₊

theorem tendsto_kacCouplingLog_atTop : Tendsto kacCouplingLog atTop atTop := by
  unfold kacCouplingLog
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2))
    tendsto_natCast_atTop_atTop

theorem kacCouplingLog_pos (n : ℕ) : 0 < kacCouplingLog n := by
  apply Real.log_pos
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem tendsto_kacCouplingCutoff_atTop : Tendsto kacCouplingCutoff atTop atTop := by
  unfold kacCouplingCutoff
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)

theorem kacSubpowerBlockLength_pos (k : ℕ) : 0 < kacSubpowerBlockLength k := by
  exact lt_min (Nat.succ_pos _) (Nat.ceil_pos.mpr (Real.exp_pos _))

theorem monotone_kacSubpowerBlockLength : Monotone kacSubpowerBlockLength := by
  intro k l hkl
  unfold kacSubpowerBlockLength
  apply min_le_min (Nat.succ_le_succ hkl)
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  apply Real.rpow_le_rpow (kacCouplingLog_pos k).le _ (by norm_num)
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 2)

theorem kacPowerBlockLength_pos (k : ℕ) : 0 < kacPowerBlockLength k :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

theorem monotone_kacPowerBlockLength : Monotone kacPowerBlockLength := by
  intro i j hij
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1) (by norm_num)

theorem kacPowerBlockLength_le_succ (k : ℕ) : kacPowerBlockLength k≤k+1 := by
  apply Nat.ceil_le.mpr
  have h : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  simpa only [Nat.cast_add,Nat.cast_one,Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/4:ℝ)≤1))

theorem eventually_growingBlockStart_kacCouplingCutoff_le_sqrt
    {d : ℕ → ℕ} (hd : ∀ j,d j≤j+1) :
    ∀ᶠ n : ℕ in atTop, (growingBlockStart d (kacCouplingCutoff n):ℝ)≤Real.sqrt (n:ℝ) := by
  let R (n : ℕ) := (n:ℝ)^(1/8:ℝ)
  have ht : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ))] with n hR
  let j := kacCouplingCutoff n
  have hj : (j:ℝ)≤R n := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hstart : (growingBlockStart d j:ℝ) ≤ (j:ℝ)*((j:ℝ)+1) := by
    simp only [growingBlockStart,Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ range j, ((j:ℝ)+1) := Finset.sum_le_sum (fun i hi => by
        have hh := (hd i).trans (Nat.succ_le_succ (le_of_lt (mem_range.mp hi)))
        exact_mod_cast hh)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hR4 : (R n)^4= Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,show R n = (n:ℝ)^(1/8:ℝ) from rfl,
      ←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  refine hstart.trans ?_
  rw [←hR4]
  have h₁ := mul_le_mul hj (show (j:ℝ)+1≤R n+1 by linarith only [hj]) (by positivity) (by linarith only [hR])
  have h₂ : 2*(R n)^2≤(R n)^4 := by
    have hZ : 2≤(R n)^2 := by nlinarith only [hR,sq_nonneg (R n-1)]
    nlinarith only [mul_le_mul_of_nonneg_right hZ (sq_nonneg (R n))]
  nlinarith only [h₁,h₂,sq_nonneg (R n-1),mul_nonneg (sub_nonneg.mpr (show 1≤R n by linarith only [hR]))
    (show 0≤R n by linarith only [hR])]

theorem kacPowerBlockLength_bounds (n : ℕ) :
    (n:ℝ)^(1/32:ℝ) ≤ (kacPowerBlockLength (kacCouplingCutoff n):ℝ) ∧
    (kacPowerBlockLength n:ℝ) ≤ 2*((n:ℝ)+1)^(1/4:ℝ) := by
  let j := kacCouplingCutoff n
  have hj : (n:ℝ)^(1/8:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hbase : 1≤((n:ℝ)+1)^(1/4:ℝ) := by
    have hh : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact (Real.one_rpow (1/4:ℝ)).symm.trans_le
      (Real.rpow_le_rpow zero_le_one hh (by norm_num : (0:ℝ) ≤ 1/4))
  constructor
  · calc
      _ = ((n:ℝ)^(1/8:ℝ))^(1/4:ℝ) := by rw [←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (((j:ℝ)+1)^(1/4:ℝ)) := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hj.le (by norm_num)
      _ ≤ _ := Nat.le_ceil _
  · have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)+1) (1/4:ℝ))
    change (kacPowerBlockLength n:ℝ) < ((n:ℝ)+1)^(1/4:ℝ)+1 at h
    linarith only [h,hbase]

theorem eventually_kacCouplingLog_cutoff_lower :
    ∀ᶠ n : ℕ in atTop, kacCouplingLog n/16 ≤ kacCouplingLog (kacCouplingCutoff n) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [hn₂]
  have hpow : (n:ℝ)+2≤(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn₂) (show 0≤(n:ℝ)+1 by positivity)]
  have hl := Real.log_le_log (by positivity : 0<(n:ℝ)+2) hpow
  rw [Real.log_pow] at hl
  have hc : (n:ℝ)^(1/8:ℝ) < (kacCouplingCutoff n:ℝ)+1 := Nat.lt_floor_add_one _
  have h := Real.log_le_log (Real.rpow_pos_of_pos hp _) (show (n:ℝ)^(1/8:ℝ)≤
    (kacCouplingCutoff n:ℝ)+2 by linarith only [hc])
  rw [Real.log_rpow hp] at h
  unfold kacCouplingLog
  norm_num at hl
  linarith only [hl,h]

theorem eventually_kacSubpowerBlockLength_ge_exp :
    ∀ᶠ n : ℕ in atTop, Real.exp ((kacCouplingLog n)^(7/8:ℝ)) ≤ (kacSubpowerBlockLength n:ℝ) := by
  let L := kacCouplingLog
  have hp := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_kacCouplingLog_atTop).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n he hn
  have hL := (kacCouplingLog_pos n).le
  have hM : (L n)^(7/8:ℝ)*(L n)^(1/8:ℝ)=L n := by
    rw [←Real.rpow_add (kacCouplingLog_pos n),show (7/8:ℝ)+1/8=1 by norm_num,Real.rpow_one]
  have h₁ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hL (7/8:ℝ))
  change (L n)^(7/8:ℝ)*2 ≤ (L n)^(7/8:ℝ)*(L n)^(1/8:ℝ) at h₁
  rw [hM] at h₁
  have hL' : (L n)^(7/8:ℝ)≤L n/2 := by linarith only [h₁]
  have hexp : Real.exp (L n/2)=Real.sqrt ((n:ℝ)+2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity)]
    congr 1
    unfold L kacCouplingLog
    ring
  have hs : Real.sqrt ((n:ℝ)+2)≤(n:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [hn',sq_nonneg (n:ℝ)]
  simp only [kacSubpowerBlockLength,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  exact le_min (((Real.exp_le_exp.mpr hL').trans_eq hexp).trans hs) (Nat.le_ceil _)

theorem kacSubpowerBlockLength_le_exp (n : ℕ) :
    (kacSubpowerBlockLength n:ℝ) ≤ 2*Real.exp ((kacCouplingLog n)^(7/8:ℝ)) := by
  have h₀ : 1≤Real.exp ((kacCouplingLog n)^(7/8:ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (kacCouplingLog_pos n).le _)
  apply le_trans (Nat.cast_le.mpr (min_le_right _ _))
  have h := Nat.ceil_lt_add_one (Real.exp_pos ((kacCouplingLog n)^(7/8:ℝ))).le
  linarith only [h,h₀]

end KacLimitSet2611

