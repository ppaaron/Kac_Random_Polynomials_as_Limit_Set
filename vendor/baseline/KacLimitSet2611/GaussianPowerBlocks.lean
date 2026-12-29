import KacLimitSet2611.GaussianBlockScales

/-! Polynomially growing blocks have disjoint reused coefficients and a
uniform logarithmic comparison between the block width and its degrees. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

def gaussianPowerBlockSize (p j : ℕ) : ℕ := (j+1)^p

def gaussianPowerBlockStart (p j : ℕ) : ℕ := 2*(j+1)^(p+1)

def gaussianPowerBlockEnd (p j : ℕ) : ℕ := gaussianPowerBlockStart p j+2*gaussianPowerBlockSize p j

def gaussianPowerBlockCandidate (p j : ℕ) (i : Fin (gaussianPowerBlockSize p j)) : ℕ :=
  gaussianPowerBlockStart p j+gaussianPowerBlockSize p j+i.val

theorem gaussianPowerBlockSize_pos (p j : ℕ) : 0 < gaussianPowerBlockSize p j :=
  pow_pos (Nat.succ_pos _) _

theorem gaussianPowerBlockStart_le_candidate (p j : ℕ) (i : Fin (gaussianPowerBlockSize p j)) :
    gaussianPowerBlockStart p j ≤ gaussianPowerBlockCandidate p j i := by
  unfold gaussianPowerBlockCandidate
  omega

theorem gaussianPowerBlockCandidate_le_end (p j : ℕ) (i : Fin (gaussianPowerBlockSize p j)) :
    gaussianPowerBlockCandidate p j i ≤ gaussianPowerBlockEnd p j := by
  have hi := i.isLt
  unfold gaussianPowerBlockCandidate gaussianPowerBlockEnd
  omega

theorem gaussianPowerBlockEnd_le_next (p j : ℕ) :
    gaussianPowerBlockEnd p j ≤ gaussianPowerBlockStart p (j+1) := by
  have h : (j+1)^p ≤ (j+1+1)^p := Nat.pow_le_pow_left (Nat.le_succ _) _
  unfold gaussianPowerBlockEnd gaussianPowerBlockStart gaussianPowerBlockSize
  rw [pow_succ,pow_succ]
  calc
    _ = 2*(((j+1)^p)*(j+1+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)

theorem gaussianPowerBlock_disjoint (p : ℕ) :
    Pairwise (fun j k : ℕ => Disjoint (Ioc (gaussianPowerBlockStart p j:ℤ)
      (gaussianPowerBlockEnd p j:ℤ)) (Ioc (gaussianPowerBlockStart p k:ℤ)
      (gaussianPowerBlockEnd p k:ℤ))) := by
  have hmono : Monotone (gaussianPowerBlockStart p) := by
    intro i j hij
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hij) _)
  have h (j k : ℕ) (hjk : j<k) : Disjoint (Ioc (gaussianPowerBlockStart p j:ℤ)
        (gaussianPowerBlockEnd p j:ℤ)) (Ioc (gaussianPowerBlockStart p k:ℤ)
        (gaussianPowerBlockEnd p k:ℤ)) := by
    apply Set.disjoint_left.mpr
    intro t ht hu
    have hjk' : (gaussianPowerBlockEnd p j:ℤ) ≤ (gaussianPowerBlockStart p k:ℤ) := by
      exact_mod_cast (gaussianPowerBlockEnd_le_next p j).trans (hmono (Nat.succ_le_of_lt hjk))
    exact (not_lt_of_ge (ht.2.trans hjk')) hu.1
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hl | hr
  · exact h j k hl
  · exact (h k j hr).symm

theorem gaussianPowerBlockSize_ge {p : ℕ} (hp : 0 < p) (j : ℕ) :
    j+1 ≤ gaussianPowerBlockSize p j := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  unfold gaussianPowerBlockSize
  rw [pow_succ]
  exact le_mul_of_one_le_left' (pow_pos (Nat.succ_pos _) _)

theorem gaussianPowerBlockStart_ge (p j : ℕ) : j+1 ≤ gaussianPowerBlockStart p j :=
  (gaussianPowerBlockSize_ge (Nat.succ_pos p) j).trans (by
    unfold gaussianPowerBlockSize gaussianPowerBlockStart
    rw [Nat.succ_eq_add_one]
    omega)

theorem tendsto_gaussianPowerBlockSize_atTop {p : ℕ} (hp : 0 < p) :
    Tendsto (gaussianPowerBlockSize p) atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (gaussianPowerBlockSize_ge hp j)) tendsto_id

theorem tendsto_gaussianPowerBlockStart_atTop (p : ℕ) :
    Tendsto (gaussianPowerBlockStart p) atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (gaussianPowerBlockStart_ge p j)) tendsto_id

theorem log_gaussianPowerBlockSize (p j : ℕ) :
    Real.log (gaussianPowerBlockSize p j:ℝ) = (p:ℝ)*Real.log ((j+1:ℕ):ℝ) := by
  rw [gaussianPowerBlockSize,Nat.cast_pow,Real.log_pow]

theorem log_gaussianPowerBlockCandidate_bounds (p j : ℕ) (i : Fin (gaussianPowerBlockSize p j)) :
    let x := Real.log ((j+1:ℕ):ℝ)
    let n := gaussianPowerBlockCandidate p j i
    ((p:ℝ)+1)*x ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ ((p:ℝ)+1)*x+Real.log 4 := by
  dsimp only
  let q := j+1
  let n := gaussianPowerBlockCandidate p j i
  have hq : 0 < q := Nat.succ_pos _
  have hN : q^(p+1) ≤ n := by
    unfold n gaussianPowerBlockCandidate gaussianPowerBlockStart
    change q^(p+1) ≤ 2*q^(p+1)+_+_
    omega
  have hkp : q^p ≤ q^(p+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right' hq
  have hN' : n ≤ 4*q^(p+1) := by
    have hi : i.val < q^p := i.isLt
    unfold n gaussianPowerBlockCandidate gaussianPowerBlockStart gaussianPowerBlockSize
    change 2*q^(p+1)+q^p+i.val ≤ _
    omega
  have hlog : Real.log (q^(p+1):ℕ) = ((p:ℝ)+1)*Real.log (q:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  have hn : 0 < n := (pow_pos hq _).trans_le hN
  constructor
  · rw [←hlog]
    exact Real.log_le_log (by exact_mod_cast pow_pos hq (p+1)) (by exact_mod_cast hN)
  · have h := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn)
      (show (n:ℝ)≤(4:ℝ)*((q^(p+1):ℕ):ℝ) by exact_mod_cast hN')
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (pow_pos hq (p+1)).ne'),hlog,add_comm] at h
    exact h

theorem tendsto_gaussianBlockWindow_div_log :
    Tendsto (fun K : ℕ => gaussianBlockWindow K/Real.log (K:ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0),
      eventually_gaussianBlockMargin_le_mul (show 0 < (1-r)/2 by linarith)] with K hK hmargin
    apply (lt_div_iff₀ hK).mpr
    unfold gaussianBlockWindow
    have h := mul_pos (show 0 < (1-r)/2 by linarith) hK
    linarith only [hmargin,h]
  · intro r hr
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with K hK
    apply (div_lt_iff₀ hK).mpr
    unfold gaussianBlockWindow
    have h := mul_pos (sub_pos.mpr hr) hK
    linarith only [show 0 ≤ gaussianBlockMargin K from Real.sqrt_nonneg _,h]

theorem tendsto_gaussianPowerBlockWindow_div_log {p : ℕ} (hp : 0 < p) :
    Tendsto (fun j : ℕ => gaussianBlockWindow (gaussianPowerBlockSize p j)/
      Real.log ((j+1:ℕ):ℝ)) atTop (𝓝 (p:ℝ)) := by
  have h := (tendsto_gaussianBlockWindow_div_log.comp (tendsto_gaussianPowerBlockSize_atTop hp)).mul_const (p:ℝ)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  have hj' : 0 < Real.log ((j+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < j+1 by omega))
  have hp' : (p:ℝ)≠0 := (Nat.cast_pos.mpr hp).ne'
  simp only [Function.comp_apply,log_gaussianPowerBlockSize]
  field_simp [hj'.ne',hp']

end KacLimitSet2611
