import KacLimitSet2611.KacOrdinaryPrefixCoupling

/-! Double-exponentially growing blocks preserve a logarithmic prefix
bound when finite strong approximation bounds are concatenated. -/
open Filter Set
open scoped Topology BigOperators

namespace KacLimitSet2611

def kacCouplingBlockStart (k : ℕ) : ℕ := 2^(2^k)-2

def kacCouplingBlockLength (k : ℕ) : ℕ :=
  kacCouplingBlockStart (k+1)-kacCouplingBlockStart k

private theorem two_le_double_pow (k : ℕ) : 2 ≤ (2:ℕ)^(2^k) := by
  have h : 1 ≤ (2:ℕ)^k := Nat.pow_pos (by decide)
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h

theorem kacCouplingBlockStart_add_two (k : ℕ) : kacCouplingBlockStart k+2=2^(2^k) :=
  Nat.sub_add_cancel (two_le_double_pow k)

theorem kacCouplingBlockStart_strictMono : StrictMono kacCouplingBlockStart := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hk : (2:ℕ)^k < 2^(k+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    omega
  have h := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hk
  have h₀ := two_le_double_pow k
  have h₁ := two_le_double_pow (k+1)
  unfold kacCouplingBlockStart
  omega

theorem kacCouplingBlockLength_pos (k : ℕ) : 0 < kacCouplingBlockLength k :=
  Nat.sub_pos_of_lt (kacCouplingBlockStart_strictMono (Nat.lt_succ_self k))

theorem exists_kacCouplingBlock_of_nat (n : ℕ) :
    ∃ k : ℕ, kacCouplingBlockStart k ≤ n ∧ n < kacCouplingBlockStart (k+1) := by
  have hi (k : ℕ) : k ≤ kacCouplingBlockStart k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (kacCouplingBlockStart_strictMono (Nat.lt_succ_self k)))
  have h : ∃ k : ℕ, n < kacCouplingBlockStart (k+1) :=
    ⟨n,(Nat.lt_succ_self n).trans_le (hi (n+1))⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  by_contra! hn
  have hp : 0 < Nat.find h := by
    by_contra! ht
    have he : Nat.find h=0 := by omega
    rw [he] at hn
    norm_num [kacCouplingBlockStart] at hn
  have hlt : Nat.find h-1 < Nat.find h := by omega
  have he : Nat.find h-1+1=Nat.find h := by omega
  exact Nat.find_min h hlt (by rwa [he])

theorem log_kacCouplingBlockStart_add_two (k : ℕ) :
    Real.log ((kacCouplingBlockStart k:ℝ)+2) = (2:ℝ)^k*Real.log 2 := by
  have h : (kacCouplingBlockStart k:ℝ)+2=(2:ℝ)^((2:ℕ)^k) := by
    exact_mod_cast kacCouplingBlockStart_add_two k
  rw [h,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem log_kacCouplingBlockLength_add_one_le (k : ℕ) :
    Real.log ((kacCouplingBlockLength k:ℝ)+1) ≤ (2:ℝ)^(k+1)*Real.log 2 := by
  rw [←log_kacCouplingBlockStart_add_two]
  apply Real.log_le_log (by positivity)
  have h : kacCouplingBlockLength k ≤ kacCouplingBlockStart (k+1) := Nat.sub_le _ _
  have h' : (kacCouplingBlockLength k:ℝ) ≤ (kacCouplingBlockStart (k+1):ℝ) := Nat.cast_le.mpr h
  linarith only [h']

theorem logarithmic_prefix_bound_of_coupling_blocks {S : ℕ → ℝ} (hS : S 0=0)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Icc (kacCouplingBlockStart k) (kacCouplingBlockStart (k+1)),
      |S n-S (kacCouplingBlockStart k)| ≤ C*(2:ℝ)^k) :
    ∃ D ≥ (0:ℝ), ∀ n : ℕ, |S n| ≤ D*Real.log ((n:ℝ)+2) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  let A := ∑ n ∈ Finset.range (kacCouplingBlockStart K+1), |S n|
  let B := C+2*A
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB : 0 ≤ B := add_nonneg hC (mul_nonneg (by norm_num) hA)
  have hbound (k : ℕ) (n : ℕ)
      (hn : n∈Icc (kacCouplingBlockStart k) (kacCouplingBlockStart (k+1))) :
      |S n-S (kacCouplingBlockStart k)| ≤ B*(2:ℝ)^k := by
    by_cases hk : K ≤ k
    · exact (hK k hk n hn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) hA)) (by positivity))
    · have hk' : k+1 ≤ K := Nat.succ_le_of_lt (lt_of_not_ge hk)
      have hNk : n ≤ kacCouplingBlockStart K := hn.2.trans (kacCouplingBlockStart_strictMono.monotone hk')
      have hSk : kacCouplingBlockStart k ≤ kacCouplingBlockStart K := hn.1.trans hNk
      have hle (j : ℕ) (hj : j ≤ kacCouplingBlockStart K) : |S j| ≤ A :=
        Finset.single_le_sum (fun n _ => abs_nonneg (S n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have h₁ : 2*A ≤ B := le_add_of_nonneg_left hC
      calc
        _ ≤ |S n|+|S (kacCouplingBlockStart k)| := abs_sub _ _
        _ ≤ 2*A := by linarith only [hle n hNk,hle _ hSk]
        _ ≤ B := h₁
        _ ≤ _ := le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num))
  have hprefix (k : ℕ) : |S (kacCouplingBlockStart k)| ≤ B*((2:ℝ)^k-1) := by
    induction k with
    | zero =>
      change |S 0| ≤ _
      simp only [hS,abs_zero,pow_zero,sub_self,mul_zero,le_refl]
    | succ k ih =>
      have hmono := (kacCouplingBlockStart_strictMono (Nat.lt_succ_self k)).le
      have hb := hbound k (kacCouplingBlockStart (k+1)) ⟨hmono,le_rfl⟩
      calc
        _ ≤ |S (kacCouplingBlockStart (k+1))-S (kacCouplingBlockStart k)|+|S (kacCouplingBlockStart k)| := by
          simpa only [sub_add_cancel] using
            abs_add_le (S (kacCouplingBlockStart (k+1))-S (kacCouplingBlockStart k)) (S (kacCouplingBlockStart k))
        _ ≤ B*(2:ℝ)^k+B*((2:ℝ)^k-1) := add_le_add hb ih
        _ = _ := by rw [pow_succ]; ring
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*B/Real.log 2,div_nonneg (mul_nonneg (by norm_num) hB) hlog₂.le,?_⟩
  intro n
  obtain ⟨k,hl,hu⟩ := exists_kacCouplingBlock_of_nat n
  have hb := hbound k n ⟨hl,hu.le⟩
  have h₂ : (2:ℝ)^k*Real.log 2 ≤ Real.log ((n:ℝ)+2) := by
    rw [←log_kacCouplingBlockStart_add_two]
    exact Real.log_le_log (by positivity) (by gcongr)
  have ht := (le_div_iff₀ hlog₂).mpr h₂
  calc
    _ ≤ |S n-S (kacCouplingBlockStart k)|+|S (kacCouplingBlockStart k)| := by
      simpa only [sub_add_cancel] using abs_add_le (S n-S (kacCouplingBlockStart k)) (S (kacCouplingBlockStart k))
    _ ≤ B*(2:ℝ)^k+B*((2:ℝ)^k-1) := add_le_add hb (hprefix k)
    _ ≤ (2*B)*(2:ℝ)^k := by nlinarith only [hB]
    _ ≤ (2*B)*(Real.log ((n:ℝ)+2)/Real.log 2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end KacLimitSet2611
