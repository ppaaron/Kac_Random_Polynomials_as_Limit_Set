import KacLimitSet2611.KacBlockVarianceRates

/-! A block schedule with arbitrarily small positive growth exponent. -/
open Filter Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def weakCouplingBlockLength (ρ : ℝ) (k : ℕ) : ℕ :=
  ⌈((k:ℝ)+1)^ρ⌉₊

theorem weakCouplingBlockLength_pos (ρ : ℝ) (k : ℕ) :
    0 < weakCouplingBlockLength ρ k := Nat.one_le_ceil_iff.mpr (by positivity)

theorem monotone_weakCouplingBlockLength {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Monotone (weakCouplingBlockLength ρ) := by
  intro i j hij
  exact Nat.ceil_mono (Real.rpow_le_rpow (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) 1) hρ)

theorem weakCouplingBlockLength_le_succ {ρ : ℝ} (hρ₁ : ρ ≤ 1) (k : ℕ) :
    weakCouplingBlockLength ρ k ≤ k+1 := by
  apply Nat.ceil_le.mpr
  simp only [Nat.cast_add,Nat.cast_one]
  have hk : 1 ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hρ₁

theorem weakCouplingBlockLength_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    ((k:ℝ)+1)^ρ ≤ (weakCouplingBlockLength ρ k:ℝ) ∧
    (weakCouplingBlockLength ρ k:ℝ) ≤ 2*((k:ℝ)+1)^ρ := by
  let x := ((k:ℝ)+1)^ρ
  have hx : 0 ≤ x := by positivity
  have hx₁ : 1 ≤ x := by
    have hk : 1 ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hk hρ
  refine ⟨Nat.le_ceil _,?_⟩
  change (⌈x⌉₊:ℝ) ≤ 2*x
  have h : (⌈x⌉₊:ℝ) ≤ ((⌊x⌋₊+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.ceil_le_floor_add_one x)
  push_cast at h
  linarith only [h,Nat.floor_le hx,hx₁]

theorem eventually_weakCouplingBlock_variance_sum_le {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i∈range (growingBlockCoordinate (weakCouplingBlockLength_pos ρ) n).1,
        (weakCouplingBlockLength ρ i:ℝ)^(1-s)) ≤ 4*(n:ℝ)^(1-ρ*s/8) := by
  let d := weakCouplingBlockLength ρ
  let hd := weakCouplingBlockLength_pos ρ
  let u := kacCouplingCutoff
  have hStart := eventually_growingBlockStart_kacCouplingCutoff_le_sqrt (d:=d)
    (weakCouplingBlockLength_le_succ hρ₁)
  have hzero : (growingBlockCoordinate hd 0).1=0 := by
    have he := growingBlockCoordinate_spec hd 0
    change growingBlockStart d (growingBlockCoordinate hd 0).1 + (growingBlockCoordinate hd 0).2.val = 0 at he
    have hle : growingBlockStart d (growingBlockCoordinate hd 0).1 ≤ 0 :=
      (Nat.le_add_right _ _).trans_eq he
    exact Nat.eq_zero_of_le_zero ((le_growingBlockStart hd _).trans hle)
  filter_upwards [hStart,eventually_ge_atTop (1:ℕ)] with n hsn hn
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hD : (d n:ℝ) ≤ 2*(n:ℝ) := by
    have h : (d n:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr (weakCouplingBlockLength_le_succ hρ₁ n)
    push_cast at h
    exact h.trans (by linarith)
  have hl : (n:ℝ)^(ρ/8) ≤ (d (u n):ℝ) := calc
    _ = ((n:ℝ)^(1/8:ℝ))^ρ := by rw [← Real.rpow_mul hn₀.le]; congr 1; ring
    _ ≤ (((u n:ℕ):ℝ)+1)^ρ := Real.rpow_le_rpow (by positivity)
      (Nat.lt_floor_add_one ((n:ℝ)^(1/8:ℝ))).le hρ
    _ ≤ _ := (weakCouplingBlockLength_bounds hρ (u n)).1
  have hQ : (d (u n):ℝ)^(-s) ≤ (n:ℝ)^(-(ρ*s/8)) := calc
    _ ≤ ((n:ℝ)^(ρ/8))^(-s) := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hn₀ _) hl (neg_nonpos.mpr hs)
    _ = _ := by rw [← Real.rpow_mul hn₀.le]; congr 1; ring
  have hR : Real.sqrt (n:ℝ) ≤ (n:ℝ)^(1-ρ*s/8) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have h := mul_le_mul_of_nonneg_right hρ₁ hs
    nlinarith only [h,hs₁]
  have hT := sum_rpow_growingBlockLength_le (a:=0) (b:=n) (N:=n)
    hd (monotone_weakCouplingBlockLength hρ) (sub_le_self (1:ℝ) hs) (Nat.zero_le n) le_rfl (u n)
  dsimp only at hT
  rw [hzero,Nat.Ico_zero_eq_range,Nat.sub_zero,show (1-s:ℝ)-1 = -s by ring] at hT
  have hEarly : (if 0 < u n then (growingBlockStart d (u n):ℝ) else 0) ≤ Real.sqrt (n:ℝ) := by
    split
    · exact hsn
    · exact Real.sqrt_nonneg _
  have hLate : ((n:ℝ)+(d n:ℝ))*(d (u n):ℝ)^(-s) ≤ 3*(n:ℝ)^(1-ρ*s/8) := calc
    _ ≤ (3*(n:ℝ))*(n:ℝ)^(-(ρ*s/8)) := mul_le_mul (by linarith only [hD]) hQ (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc]
      congr 1
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(ρ*s/8)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn₀]; congr 1
  exact hT.trans (by linarith only [hEarly,hLate,hR])

end KacLimitSet2611

