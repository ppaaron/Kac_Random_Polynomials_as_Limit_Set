import KacLimitSet2611.AnalyticDiskZeroBound
import KacLimitSet2611.ReciprocalCoreRootCounts
import Mathlib.Algebra.BigOperators.Module

/-! Bound the complex polynomial on disks at the endpoint by signed
coefficient partial sums, then use its distinct roots on a real interval. -/
open Set Metric
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacComplexEval (ξ : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), (ξ j:ℂ)*z^j

theorem kacComplexEval_ofReal (ξ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    kacComplexEval ξ n (x:ℂ) = (kacEval ξ n x:ℂ) := by
  simp only [kacComplexEval,kacEval,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

private theorem kacComplexEval_abel_bound {ξ : ℕ → ℝ} {n : ℕ} {H : ℝ}
    (hpartial : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H) (q : ℂ) :
    ‖kacComplexEval ξ n q‖ ≤
      H*(‖q‖^n+‖q-1‖*(∑ j ∈ Finset.range n, ‖q‖^j)) := by
  let S (k : ℕ) : ℂ := ∑ j ∈ Finset.range k, (ξ j:ℂ)
  have hS (k : ℕ) (hk : k ≤ n+1) : ‖S k‖ ≤ H := by
    simpa only [S,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using hpartial k hk
  have he : kacComplexEval ξ n q =
      q^n*S (n+1)-(∑ j ∈ Finset.range n, (q^j*(q-1))*S (j+1)) := by
    unfold kacComplexEval
    rw [show (∑ j ∈ Finset.range (n+1), (ξ j:ℂ)*q^j)=
      ∑ j ∈ Finset.range (n+1), q^j • (ξ j:ℂ) by
        simp only [smul_eq_mul,mul_comm]]
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul,pow_succ,mul_sub,mul_one,S]
  rw [he]
  calc
    _ ≤ ‖q^n*S (n+1)‖+‖∑ j ∈ Finset.range n, (q^j*(q-1))*S (j+1)‖ := norm_sub_le _ _
    _ ≤ (‖q‖^n*H)+(∑ j ∈ Finset.range n, ‖q‖^j*(‖q-1‖*H)) := by
      apply add_le_add
      · rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left (hS _ le_rfl) (by positivity)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j+1 ≤ n+1 := Nat.succ_le_succ (Finset.mem_range.mp hj).le
        simp only [norm_mul,norm_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS _ hj') (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [←Finset.sum_mul]; ring

private theorem norm_kacEndpointDisk_le {ξ : ℕ → ℝ} {n : ℕ} {s H : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hH : 0 ≤ H)
    (hpartial : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ s/2) :
    ‖kacComplexEval ξ n ((↑(1-s):ℂ)+z)‖ ≤ 4*H := by
  let q : ℂ := (↑(1-s):ℂ)+z
  have hq : ‖q‖ ≤ 1-s/2 := by
    have h := norm_add_le (↑(1-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs₁)] at h
    linarith only [h,hz]
  have hq₁ : ‖q‖ < 1 := hq.trans_lt (by linarith)
  have hw : ‖q-1‖ ≤ (3/2)*s := by
    have he : q-1=(↑(-s):ℂ)+z := by simp only [q,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]; ring
    rw [he]
    have h := norm_add_le (↑(-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hs] at h
    linarith only [h,hz]
  have hsum : (∑ j ∈ Finset.range n, ‖q‖^j) ≤ (1-‖q‖)⁻¹ := by
    rw [←tsum_geometric_of_lt_one (norm_nonneg q) hq₁]
    exact (summable_geometric_of_lt_one (norm_nonneg q) hq₁).sum_le_tsum _
      (fun _ _ => by positivity)
  have hterm : ‖q-1‖*(∑ j ∈ Finset.range n, ‖q‖^j) ≤ 3 := by
    calc
      _ ≤ ((3/2)*s)*(1-‖q‖)⁻¹ :=
        mul_le_mul hw hsum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ _ := by
        rw [←div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hq₁)]
        linarith only [hq]
  have hpow := pow_le_one₀ (norm_nonneg q) hq₁.le (n := n)
  exact (kacComplexEval_abel_bound hpartial q).trans (by
    rw [mul_comm 4 H]
    exact mul_le_mul_of_nonneg_left (by linarith only [hterm,hpow]) hH)

private theorem norm_kacLastEndpointDisk_le {ξ : ℕ → ℝ} {n : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hpartial : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ 2/((n:ℝ)+1)) :
    ‖kacComplexEval ξ n ((↑(1-1/((n:ℝ)+1)):ℂ)+z)‖ ≤ 4*Real.exp 1*H := by
  let s := 1/((n:ℝ)+1)
  let q : ℂ := (↑(1-s):ℂ)+z
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ 1 := by unfold s; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hz' : ‖z‖ ≤ 2*s := by simpa only [s,mul_one_div] using hz
  have hq : ‖q‖ ≤ 1+s := by
    have h := norm_add_le (↑(1-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs₁)] at h
    linarith only [h,hz']
  have hw : ‖q-1‖ ≤ 3*s := by
    have he : q-1=(↑(-s):ℂ)+z := by simp only [q,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]; ring
    rw [he]
    have h := norm_add_le (↑(-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hs] at h
    linarith only [h,hz']
  have hpow (j : ℕ) (hj : j ≤ n) : ‖q‖^j ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp s)^j := pow_le_pow_left₀ (norm_nonneg q)
        (hq.trans (by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp s)) _
      _ = Real.exp ((j:ℝ)*s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        unfold s
        rw [mul_one_div,div_le_one (by positivity)]
        exact (Nat.cast_le.mpr hj).trans (by linarith))
  have hsum : (∑ j ∈ Finset.range n, ‖q‖^j) ≤ (n:ℝ)*Real.exp 1 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, Real.exp 1 := Finset.sum_le_sum (fun j hj => hpow _ (Finset.mem_range.mp hj).le)
      _ = _ := by simp
  have hterm : ‖q-1‖*(∑ j ∈ Finset.range n, ‖q‖^j) ≤ 3*Real.exp 1 := by
    calc
      _ ≤ (3*s)*((n:ℝ)*Real.exp 1) :=
        mul_le_mul hw hsum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ _ := by
        have h : (n:ℝ)*s ≤ 1 := by
          unfold s
          rw [mul_one_div,div_le_one (by positivity)]
          linarith
        nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le]
  exact (kacComplexEval_abel_bound hpartial q).trans (by
    rw [mul_comm (4*Real.exp 1) H]
    exact mul_le_mul_of_nonneg_left (by linarith only [hterm,hpow n le_rfl]) hH)

private theorem kacEval_small_of_interval_roots {ξ : ℕ → ℝ} {n k : ℕ} {a r R H : ℝ}
    (hξ : ξ 0 ≠ 0) (hr : 0 ≤ r) (hrR : r < R)
    (hM : ∀ z ∈ sphere (0:ℂ) R, ‖kacComplexEval ξ n ((a:ℂ)+z)‖ ≤ H)
    (hroots : k ≤ {x | x ∈ Icc a (a+r) ∧ kacEval ξ n x=0}.ncard) {y : ℝ} (hy : y ∈ Icc a (a+r)) :
    |kacEval ξ n y| ≤ H*(r/R)^k := by
  let f (z : ℂ) := kacComplexEval ξ n ((a:ℂ)+z)
  let S := {x | x ∈ Icc a (a+r) ∧ kacEval ξ n x=0}
  have hS : S.Finite := (Polynomial.finite_setOf_isRoot (kacPolynomial_ne_zero_of_constant (n := n) hξ)).subset
    (fun x hx => by change (kacPolynomial ξ n).eval x=0; rw [kacPolynomial_eval]; exact hx.2)
  have hk : k ≤ hS.toFinset.card := by rw [←Set.ncard_eq_toFinset_card S hS]; exact hroots
  obtain ⟨roots,hsub,hlen⟩ := Finset.exists_subset_card_eq hk
  let sites := (roots.sort (· ≤ ·)).map (fun x => x-a)
  have hnodup : sites.Nodup := (roots.sort_nodup _).map (fun _ _ h => by linarith)
  have hsites : ∀ x ∈ sites, x ∈ Icc 0 r ∧ f (x:ℂ)=0 := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hz : u ∈ S := hS.mem_toFinset.mp (hsub ((Finset.mem_sort _).mp hu))
    refine ⟨⟨sub_nonneg.mpr hz.1.1,by linarith [hz.1.2]⟩,?_⟩
    have hsum : (a:ℂ)+((u-a:ℝ):ℂ)=(u:ℂ) := by push_cast; ring
    simp only [f,hsum,kacComplexEval_ofReal,hz.2,Complex.ofReal_zero]
  have ha : AnalyticOnNhd ℂ f (closedBall 0 R) := by
    intro z _
    unfold f kacComplexEval
    exact Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).pow j))
  have hw : y-a ∈ Icc 0 r := ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  have h := analytic_disk_real_zero_list_bound hr hrR ha hM hnodup hsites hw
  have hlen' : sites.length=k := by simp [sites,hlen]
  have hsum : (a:ℂ)+((y-a:ℝ):ℂ)=(y:ℂ) := by push_cast; ring
  simpa only [f,hsum,kacComplexEval_ofReal,Complex.norm_real,Real.norm_eq_abs,hlen'] using h

theorem kacEval_small_of_endpoint_box_roots {ξ : ℕ → ℝ} {n k : ℕ} {s H : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hH : 0 ≤ H) (hξ : ξ 0 ≠ 0)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H)
    (hk : k ≤ {x | x ∈ Icc (1-s) (1-s+s/4) ∧ kacEval ξ n x=0}.ncard)
    {y : ℝ} (hy : y ∈ Icc (1-s) (1-s+s/4)) :
    |kacEval ξ n y| ≤ (4*Real.exp 1*H)*(1/2:ℝ)^k := by
  have h := kacEval_small_of_interval_roots (R := s/2) (H := 4*H) hξ
    (show 0 ≤ s/4 by positivity) (show s/4 < s/2 by linarith)
    (fun z hz => norm_kacEndpointDisk_le hs hs₁ hH hpartial
      (by simpa only [mem_sphere,dist_zero_right] using (mem_sphere.mp hz).le))
    hk hy
  have he : (s/4)/(s/2)=1/2 := by field_simp [hs.ne']; ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by
    have hl := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) hH
    linarith) (by positivity))

theorem kacEval_small_of_final_endpoint_box_roots {ξ : ℕ → ℝ} {n k : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hξ : ξ 0 ≠ 0)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H)
    (hk : k ≤ {x | x ∈ Icc (1-1/((n:ℝ)+1)) 1 ∧ kacEval ξ n x=0}.ncard)
    {y : ℝ} (hy : y ∈ Icc (1-1/((n:ℝ)+1)) 1) :
    |kacEval ξ n y| ≤ (4*Real.exp 1*H)*(1/2:ℝ)^k := by
  let s := 1/((n:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have he : 1-s+s=1 := by ring
  change k ≤ {x | x ∈ Icc (1-s) 1 ∧ kacEval ξ n x=0}.ncard at hk
  change y ∈ Icc (1-s) 1 at hy
  have hInt : Icc (1-s) 1=Icc (1-s) (1-s+s) := congrArg (Icc (1-s)) he.symm
  rw [hInt] at hk hy
  have h := kacEval_small_of_interval_roots (R := 2*s) (H := 4*Real.exp 1*H) hξ hs.le
    (show s < 2*s by linarith)
    (fun z hz => norm_kacLastEndpointDisk_le hH hpartial (by
      have hw := (mem_sphere.mp hz).le
      simpa only [dist_zero_right,s,mul_one_div] using hw)) hk hy
  have hh : s/(2*s)=1/2 := by field_simp [hs.ne']
  rwa [hh] at h

end KacLimitSet2611
