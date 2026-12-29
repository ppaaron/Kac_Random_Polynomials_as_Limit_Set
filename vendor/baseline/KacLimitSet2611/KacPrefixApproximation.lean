import KacLimitSet2611.KacReciprocalTransfer
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Signed prefix estimates on a single coupled sequence pass to every
reversed row by subtracting two prefixes. -/
open Filter Set
open scoped BigOperators

namespace KacLimitSet2611

def signedKacCoefficients (σ : ℝ) (ξ : ℕ → ℝ) (j : ℕ) : ℝ := σ^j*ξ j

def kacSignedPrefixDifference (ξ g : ℕ → ℝ) (σ : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, σ^j*(ξ j-g j)

def LogarithmicKacPrefixApproximation (ξ g : ℕ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ k : ℕ, ∀ σ : ℝ, |σ| = 1 →
    |kacSignedPrefixDifference ξ g σ k| ≤ C*Real.log ((k:ℝ)+2)

theorem kacSignedPrefixDifference_reverse_eq (ξ g : ℕ → ℝ) {σ : ℝ} (hσ : |σ|=1)
    {n k : ℕ} (hk : k ≤ n+1) :
    kacSignedPrefixDifference (reverseKacCoefficients n ξ) (reverseKacCoefficients n g) σ k =
      σ^n*(kacSignedPrefixDifference ξ g σ (n+1)-kacSignedPrefixDifference ξ g σ (n+1-k)) := by
  have hs : σ^2=1 := by
    have hs := congrArg (fun x : ℝ => x^2) hσ
    simpa only [sq_abs,one_pow] using hs
  let f (j : ℕ) := σ^j*(ξ j-g j)
  have hsign (j : ℕ) (hj : j≤n) : σ^j=σ^n*σ^(n-j) := by
    calc
      _ = σ^j*((σ^2)^(n-j)) := by rw [hs,one_pow,mul_one]
      _ = _ := by
        rw [←pow_mul,←pow_add,←pow_add]
        congr 1
        omega
  have he : (∑ j ∈ Finset.range k, f (n-j)) =
      kacSignedPrefixDifference ξ g σ (n+1)-kacSignedPrefixDifference ξ g σ (n+1-k) := by
    rw [←Nat.Ico_zero_eq_range,Finset.sum_Ico_reflect f 0 hk,Nat.sub_zero]
    unfold kacSignedPrefixDifference
    rw [Finset.sum_range_sub_sum_range (Nat.sub_le _ _)]
    have hset : Finset.Ico (n+1-k) (n+1) =
        (Finset.range (n+1)).filter (fun j => n+1-k≤j) := by
      ext j
      simp [Finset.mem_Ico,and_comm]
    rw [hset]
  rw [←he,Finset.mul_sum]
  unfold kacSignedPrefixDifference
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsign _ (Nat.le_of_lt_succ ((Finset.mem_range.mp hj).trans_le hk))]
  simp only [f,reverseKacCoefficients,mul_assoc]

theorem abs_kacSignedPrefixDifference_reverse_le {ξ g : ℕ → ℝ} {C : ℝ} (hC : 0≤C)
    (h : ∀ k : ℕ, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference ξ g σ k| ≤ C*Real.log ((k:ℝ)+2))
    {σ : ℝ} (hσ : |σ|=1) {n k : ℕ} (hk : k≤n+1) :
    |kacSignedPrefixDifference (reverseKacCoefficients n ξ) (reverseKacCoefficients n g) σ k| ≤
      2*C*Real.log ((n:ℝ)+3) := by
  rw [kacSignedPrefixDifference_reverse_eq ξ g hσ hk,abs_mul,abs_pow,hσ,one_pow,one_mul]
  have hlog : Real.log (((n+1-k:ℕ):ℝ)+2) ≤ Real.log ((n:ℝ)+3) :=
    Real.log_le_log (by positivity) (by
      have hcast : ((n+1-k:ℕ):ℝ)≤(n:ℝ)+1 := by exact_mod_cast Nat.sub_le (n+1) k
      linarith)
  have h₁ := h (n+1) σ hσ
  have h₂ := (h (n+1-k) σ hσ).trans (mul_le_mul_of_nonneg_left hlog hC)
  simp only [Nat.cast_add,Nat.cast_one] at h₁
  rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring] at h₁
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

private theorem eventually_logarithmic_prefix_le_quarter_power (C : ℝ) (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop, 2*C*Real.log ((n:ℝ)+3) ≤ (((n:ℝ)+1)^(1/4:ℝ)) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).const_mul_left (4*C)).bound
    (show (0:ℝ)<1 by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    linarith
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  let N := (n:ℝ)+1
  have hN : 0<N := by unfold N; positivity
  have h' : (n:ℝ)+3 ≤ N^2 := by
    have hle : (1:ℝ)≤n := by exact_mod_cast hn'
    unfold N
    nlinarith only [hle,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hle)]
  have hl := Real.log_le_log (show 0<(n:ℝ)+3 by positivity) h'
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hn₁ : 4*C*Real.log N ≤ N^(1/4:ℝ) := by
    change ‖4*C*Real.log N‖≤1*‖N^(1/4:ℝ)‖ at hn
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hN _),one_mul] using hn)
  calc
    _ ≤ (2*C)*(2*Real.log N) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 4*C*Real.log N := by ring
    _ ≤ _ := hn₁

theorem LogarithmicKacPrefixApproximation.eventually_forward_reverse_le {ξ g : ℕ → ℝ}
    (h : LogarithmicKacPrefixApproximation ξ g) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n+1, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference ξ g σ k| ≤ ((n:ℝ)+1)^(1/4:ℝ) ∧
      |kacSignedPrefixDifference (reverseKacCoefficients n ξ) (reverseKacCoefficients n g) σ k| ≤
        ((n:ℝ)+1)^(1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := h
  filter_upwards [eventually_logarithmic_prefix_le_quarter_power C hC] with n hn
  intro k hk σ hσ
  refine ⟨(h k σ hσ).trans (?_ : C*Real.log ((k:ℝ)+2) ≤ _),
    (abs_kacSignedPrefixDifference_reverse_le hC h hσ hk).trans hn⟩
  have hk' : (k:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hk
  have hlog := Real.log_le_log (show 0<(k:ℝ)+2 by positivity) (show (k:ℝ)+2≤(n:ℝ)+3 by linarith)
  have hl : 0≤Real.log ((n:ℝ)+3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (mul_le_mul_of_nonneg_left hlog hC).trans ((by nlinarith [mul_nonneg hC hl] :
    C*Real.log ((n:ℝ)+3) ≤ 2*C*Real.log ((n:ℝ)+3)).trans hn)

theorem kacEval_abel_eq (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    kacEval ξ n x=x^n*(∑ j ∈ Finset.range (n+1), ξ j)+
      (1-x)*(∑ j ∈ Finset.range n, x^j*(∑ i ∈ Finset.range (j+1), ξ i)) := by
  let S (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ξ j
  unfold kacEval
  rw [show (∑ j ∈ Finset.range (n+1), ξ j*x^j)=
    ∑ j ∈ Finset.range (n+1), x^j • ξ j by simp only [smul_eq_mul,mul_comm],
    Finset.sum_range_by_parts]
  change x^n*S (n+1) - (∑ j ∈ Finset.range n, (x^(j+1)-x^j)*S (j+1)) =
    x^n*S (n+1)+(1-x)*(∑ j ∈ Finset.range n, x^j*S (j+1))
  rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  have hmul : (1-x)*(∑ j ∈ Finset.range n,x^j*S (j+1)) =
      ∑ j ∈ Finset.range n,(1-x)*(x^j*S (j+1)) := Finset.mul_sum _ _ _
  rw [hmul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem abs_kacEval_le_of_abs_prefix {ξ : ℕ → ℝ} {n : ℕ} {H x : ℝ}
    (hx : x ∈ Icc 0 1) (h : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H) :
    |kacEval ξ n x| ≤ H := by
  let S (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ξ j
  have hsum : (1-x)*(∑ j ∈ Finset.range n, x^j)=1-x^n := by
    rw [←neg_sub x 1,neg_mul,mul_comm (x-1),geom_sum_mul,neg_sub]
  rw [kacEval_abel_eq]
  calc
    _ ≤ |x^n*S (n+1)|+|(1-x)*(∑ j ∈ Finset.range n,x^j*S (j+1))| := abs_add_le _ _
    _ ≤ x^n*H+(1-x)*(∑ j ∈ Finset.range n,x^j*H) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _),abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
      refine add_le_add (mul_le_mul_of_nonneg_left (h _ le_rfl) (pow_nonneg hx.1 _))
        (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sub_nonneg.mpr hx.2))
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_le_succ (Finset.mem_range.mp hj).le))
        (pow_nonneg hx.1 _)
    _ = _ := by
      rw [←Finset.sum_mul,←mul_assoc,hsum]
      ring

theorem abs_kacEval_sub_le_of_abs_prefix {ξ g : ℕ → ℝ} {n : ℕ} {H x : ℝ}
    (hx : x ∈ Icc 0 1) (h : ∀ k ≤ n+1, |kacSignedPrefixDifference ξ g 1 k| ≤ H) :
    |kacEval ξ n x-kacEval g n x| ≤ H := by
  have he : kacEval ξ n x-kacEval g n x=kacEval (fun j => ξ j-g j) n x := by
    simp only [kacEval,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  apply abs_kacEval_le_of_abs_prefix hx
  intro k hk
  simpa only [kacSignedPrefixDifference,one_pow,one_mul] using h k hk

end KacLimitSet2611
