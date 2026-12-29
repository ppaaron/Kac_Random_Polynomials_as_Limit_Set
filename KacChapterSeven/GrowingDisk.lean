import KacChapterSeven.InwardStability
import KacLimitSet2611.FiniteKacEndpointDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Metric

/- The Abel estimate and analytic zero lemma are adapted from FiniteKacEndpointDisk.
The width s is allowed to exceed 1/n. -/
theorem complex_abel_envelope {ξ : ℕ → ℝ} {n : ℕ} {H : ℝ}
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

theorem endpoint_growing_disk {ξ : ℕ → ℝ} {n : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hpartial : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 2*s) :
    ‖kacComplexEval ξ n ((↑(1-s):ℂ)+z)‖ ≤ H * Real.exp (4 * n * s) := by
  let q : ℂ := (↑(1-s):ℂ)+z
  have hz' := hz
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
  have hpow (j : ℕ) (hj : j ≤ n) : ‖q‖^j ≤ Real.exp ((n:ℝ)*s) := by
    calc
      _ ≤ (Real.exp s)^j := pow_le_pow_left₀ (norm_nonneg q)
        (hq.trans (by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp s)) _
      _ = Real.exp ((j:ℝ)*s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hs.le)
  have hsum : (∑ j ∈ Finset.range n, ‖q‖^j) ≤ (n:ℝ)*Real.exp ((n:ℝ)*s) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, Real.exp ((n:ℝ)*s) := Finset.sum_le_sum (fun j hj => hpow _ (Finset.mem_range.mp hj).le)
      _ = _ := by simp
  have hterm := mul_le_mul hw hsum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  apply (complex_abel_envelope hpartial q).trans
  apply mul_le_mul_of_nonneg_left _ hH
  calc
    _ ≤ Real.exp ((n:ℝ)*s) + 3*s*((n:ℝ)*Real.exp ((n:ℝ)*s)) := add_le_add (hpow n le_rfl) hterm
    _ = (3*n*s+1)*Real.exp ((n:ℝ)*s) := by ring
    _ ≤ Real.exp (3*n*s)*Real.exp ((n:ℝ)*s) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem interval_value_bound {ξ : ℕ → ℝ} {n k : ℕ} {a r R H : ℝ}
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


theorem endpoint_value_bound {ξ : Path} {n k : ℕ} {H s : ℝ} (hH : 0 ≤ H)
    (hs : 0 < s) (hu : s ≤ 1) (hξ : ξ 0 ≠ 0)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H)
    (hk : k ≤ {x | x ∈ Icc (1-s) 1 ∧ kacEval ξ n x=0}.ncard) :
    |kacEval ξ n (1-s)| ≤ H * Real.exp (4*n*s) * (1/2:ℝ)^k := by
  rw [show Icc (1-s) 1 = Icc (1-s) (1-s+s) by rw [sub_add_cancel]] at hk
  have h := interval_value_bound (R := 2*s) (H := H*Real.exp (4*n*s)) hξ hs.le
    (show s < 2*s by linarith) (fun z hz => endpoint_growing_disk hH hpartial hs hu
      (by simpa only [dist_zero_right] using (mem_sphere.mp hz).le)) hk
    (show 1-s ∈ Icc (1-s) (1-s+s) from ⟨le_rfl,by linarith⟩)
  rwa [show s/(2*s)=1/2 by field_simp] at h

end KacChapterSeven
