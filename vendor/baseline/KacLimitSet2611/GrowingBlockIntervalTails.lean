import KacLimitSet2611.IndependentLocalMGFTail
import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.GrowingBlockPrefixSums

/-! A Borel--Cantelli bound for all intervals of whole blocks at each horizon. -/
open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology

namespace KacLimitSet2611

noncomputable def growingBlockDeviation (d : ℕ → ℕ) (A a r : ℝ) (n i j : ℕ) : ℝ :=
  2*(Real.sqrt ((A*(∑ k∈Finset.Ico i j,(d k:ℝ)^r))*(8*Real.log ((n:ℝ)+2)))+
    (8*Real.log ((n:ℝ)+2))/(a/Real.sqrt (d n:ℝ)))

theorem ae_growingBlockInterval_deviation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℕ → Ω → ℝ} (hm : ∀ i,Measurable (D i)) (hi : iIndepFun D μ)
    {d : ℕ → ℕ} (hd : ∀ k,0<d k) (hmono : Monotone d)
    {A a r : ℝ} (hA : 0≤A) (ha : 0<a)
    (h : ∀ i t, |t|≤a/Real.sqrt (d i:ℝ) →
      Integrable (fun ω => Real.exp (t*D i ω)) μ ∧
      mgf (D i) μ t ≤ Real.exp (t^2*(A*(d i:ℝ)^r))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
      |∑ k∈Finset.Ico i j,D k ω| ≤ growingBlockDeviation d A a r n i j := by
  let E (n i j : ℕ) := {ω | growingBlockDeviation d A a r n i j < |∑ k∈Finset.Ico i j,D k ω|}
  let B (n : ℕ) := ⋃ p : Fin (n+1) × Fin (n+1), E n p.1 p.2
  have hB (n : ℕ) (i j : Fin (n+1)) : μ.real (E n i j) ≤ 2*((n:ℝ)+2)^(-8:ℝ) := by
    let S := Finset.Ico i.val j.val
    let u := 8*Real.log ((n:ℝ)+2)
    let V (k : ℕ) := A*(d k:ℝ)^r
    let v := A*(∑ k∈S,(d k:ℝ)^r)
    let R := a/Real.sqrt (d n:ℝ)
    have hRn (k : ℕ) : 0 < Real.sqrt (d k:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hd k))
    have hR : 0 < R := div_pos ha (hRn n)
    have hu : 0<u := by
      unfold u
      exact mul_pos (by norm_num) (Real.log_pos (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith))
    have hv : 0 ≤ v := mul_nonneg hA (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hV : ∑ k∈S,V k ≤ v := by unfold V v; rw [Finset.mul_sum]
    have hlocal (t : ℝ) (ht : |t|≤R) (k : ℕ) (hk : k∈S) :
        Integrable (fun ω => Real.exp (t*D k ω)) μ ∧
          mgf (D k) μ t ≤ Real.exp (t^2*V k) := by
      have hkn : k≤n := (Finset.mem_Ico.mp hk).2.le.trans (Nat.le_of_lt_succ j.isLt)
      apply h
      exact ht.trans (div_le_div_of_nonneg_left ha.le (hRn k)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hmono hkn))))
    have hbound := measureReal_abs_independent_sum_gt_le_of_local_mgf hm hi S V hR hu hv hV hlocal
    change μ.real (E n i j) ≤ 2*Real.exp (-u) at hbound
    rw [show -u = Real.log ((n:ℝ)+2)*(-8) by unfold u; ring,
      ←Real.rpow_def_of_pos (by positivity : 0<(n:ℝ)+2)] at hbound
    exact hbound
  have hs : Summable (fun n : ℕ => μ.real (B n)) := by
    have hmj : Summable (fun n : ℕ => 2*((n:ℝ)+2)^(-6:ℝ)) := by
      have hx : Summable (fun n : ℕ => (n:ℝ)^(-6:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
      simpa only [Nat.cast_add,Nat.cast_ofNat] using ((summable_nat_add_iff 2).mpr hx).mul_left (2:ℝ)
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun n => ?_) hmj
    calc
      _ ≤ ∑ p : Fin (n+1) × Fin (n+1), μ.real (E n p.1 p.2) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin (n+1) × Fin (n+1), 2*((n:ℝ)+2)^(-8:ℝ) :=
        Finset.sum_le_sum (fun p _ => hB n p.1 p.2)
      _ = ((n:ℝ)+1)^2*(2*((n:ℝ)+2)^(-8:ℝ)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_two]
      _ ≤ ((n:ℝ)+2)^2*(2*((n:ℝ)+2)^(-8:ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = 2*((n:ℝ)+2)^(-6:ℝ) := by
        rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add (by positivity : 0<(n:ℝ)+2)]
        norm_num
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with ω hω
  filter_upwards [hω] with n hn i hi j hj
  by_contra! h
  exact hn (Set.mem_iUnion.mpr ⟨(⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),h⟩)

end KacLimitSet2611

