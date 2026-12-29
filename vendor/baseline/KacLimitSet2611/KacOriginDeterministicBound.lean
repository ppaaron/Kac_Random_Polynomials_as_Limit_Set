import KacLimitSet2611.KacEulerElimination
import KacLimitSet2611.KacEndpointRootBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! The deterministic compact-origin estimate obtained by eliminating
all nonzero coefficients below a prescribed nonzero coefficient. -/
open Finset Set Metric
open scoped BigOperators

namespace KacLimitSet2611

private theorem choose_step_real (v k : ℕ) :
    (1+(v:ℝ)/((k:ℝ)+1))*((v+k).choose k:ℝ) = ((v+k+1).choose (k+1):ℝ) := by
  have h : ((v:ℝ)+k+1)*((v+k).choose k:ℝ) =
      ((v+k+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (v+k) k
  field_simp
  linarith only [h]

private theorem prod_one_add_div_le_choose (v : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j) :
    (∏ j ∈ S, (1+(v:ℝ)/j)) ≤ ((v+S.card).choose S.card:ℝ) := by
  revert hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases h₀ : S.Nonempty
    · let j := S.max' h₀
      let T := S.erase j
      have hj := S.max'_mem h₀
      have hj₀ := hS j hj
      have hsub : S ⊆ Finset.Ioc 0 j := fun i hi =>
        Finset.mem_Ioc.mpr ⟨hS i hi,S.le_max' i hi⟩
      have hcard : S.card ≤ j := by simpa only [Nat.card_Ioc,Nat.sub_zero] using Finset.card_le_card hsub
      have hT : T.card+1 = S.card := by
        dsimp only [T]
        rw [card_erase_of_mem hj]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr h₀)
      have hTI : T ⊂ S := Finset.erase_ssubset hj
      have ha := ih T hTI (fun i hi => hS i (Finset.mem_of_mem_erase hi))
      have hd : (T.card:ℝ)+1 ≤ j := by exact_mod_cast hT.trans_le hcard
      have hc : (1:ℝ)+(v:ℝ)/j ≤ 1+(v:ℝ)/((T.card:ℝ)+1) :=
        add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd) 1
      calc
        _ = (1+(v:ℝ)/j)*(∏ i ∈ T, (1+(v:ℝ)/i)) := (mul_prod_erase S _ hj).symm
        _ ≤ (1+(v:ℝ)/((T.card:ℝ)+1))*((v+T.card).choose T.card:ℝ) :=
          mul_le_mul hc ha (prod_nonneg (fun i _ => by positivity)) (by positivity)
        _ = _ := by
          rw [choose_step_real,Nat.add_assoc,hT]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h₀]

private theorem euler_weight_ratio_le_choose {S : Finset ℕ} {J : ℕ}
    (hS : ∀ j ∈ S, j < J) (v : ℕ) :
    (∏ j ∈ S, (((J+v:ℕ):ℝ)-j))/(∏ j ∈ S, ((J:ℝ)-j)) ≤ ((v+S.card).choose S.card:ℝ) := by
  rw [←Finset.prod_div_distrib]
  have he : (∏ j ∈ S, ((((J+v:ℕ):ℝ)-j)/((J:ℝ)-j))) =
      ∏ j ∈ S, (1+(v:ℝ)/((J-j:ℕ):ℝ)) := by
    apply prod_congr rfl
    intro j hj
    have h := hS j hj
    have hp : (J:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    rw [Nat.cast_sub h.le,Nat.cast_add,show (J:ℝ)+v-j = ((J:ℝ)-j)+v by ring,add_div,div_self hp]
  have hinj : Set.InjOn (fun j : ℕ => J-j) (S : Set ℕ) := by
    intro i hi j hj h
    have h₁ := hS i hi
    have h₂ := hS j hj
    change J-i=J-j at h
    omega
  rw [he, ←Finset.prod_image (f := fun i : ℕ => (1:ℝ)+(v:ℝ)/i) hinj,
    ←Finset.card_image_of_injOn hinj]
  exact prod_one_add_div_le_choose v _ (fun j hj => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.sub_pos_of_lt (hS i hi))

private theorem log_bound_of_normalized_compact_roots {ν : ℕ → ℝ} {n l : ℕ} {C r R : ℝ}
    (hν : ν 0 = 1) (hC : 0 < C) (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hcoeff : ∀ j ≤ n, |ν j| ≤ C*((j+l).choose l:ℝ)) :
    (realRootCount (kacPolynomial ν n) (Set.Ioc 0 r):ℝ) ≤
      (Real.log C+((l:ℝ)+1)*(-Real.log (1-R)))/(-Real.log (r/R)) := by
  classical
  have hR₀ : 0<R := hr.trans hrR
  have hP := kacPolynomial_ne_zero_of_constant (ξ := ν) (by rw [hν]; norm_num) n
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP]
  let S := {x | x ∈ Set.Ioc 0 r ∧ kacEval ν n x = 0}
  have hS : S.Finite := (Polynomial.finite_setOf_isRoot hP).subset
    (fun x hx => (kacPolynomial_eval ν n x).trans hx.2)
  change (S.ncard:ℝ) ≤ _
  let f := kacComplexEval ν n
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) := by
    intro z _
    unfold f kacComplexEval
    exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))
  have hM (z : ℂ) (hz : z ∈ Metric.sphere 0 R) : ‖f z‖ ≤ C / (1-R)^(l+1) := by
    have hzR : ‖z‖=R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hs := hasSum_choose_mul_geometric_of_norm_lt_one l
      (show ‖R‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos hR₀]; exact hR)
    unfold f kacComplexEval
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), ‖(ν j:ℂ)*z^j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n+1), C*(((j+l).choose l:ℝ)*R^j) := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,hzR,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcoeff j (Nat.le_of_lt_succ (mem_range.mp hj))) (pow_nonneg hR₀.le _)
      _ ≤ _ := by
        have hsum := (hs.mul_left C).summable.sum_le_tsum (Finset.range (n+1)) (fun _ _ => by positivity)
        rw [(hs.mul_left C).tsum_eq] at hsum
        simpa only [mul_one_div] using hsum
  let L := hS.toFinset.sort (· ≤ ·)
  have hL : ∀ x ∈ L, x∈Set.Icc 0 r ∧ f (x:ℂ)=0 := by
    intro x hx
    have h := hS.mem_toFinset.mp ((Finset.mem_sort _).mp hx)
    exact ⟨⟨h.1.1.le,h.1.2⟩,by simp only [f,kacComplexEval_ofReal,h.2,Complex.ofReal_zero]⟩
  have ht : (0:ℝ) ∈ Set.Icc 0 r := ⟨le_rfl,hr.le⟩
  have h := analytic_disk_real_zero_list_bound hr.le hrR ha hM (hS.toFinset.sort_nodup _) hL ht
  have hlen : L.length=S.ncard := by simp [L,Set.ncard_eq_toFinset_card S hS]
  have hf₀ : ‖f ((0:ℝ):ℂ)‖=1 := by
    have he : kacEval ν n 0=1 := by
      unfold kacEval
      rw [Finset.sum_eq_single 0]
      · simp [hν]
      · intro j _ hj
        simp [zero_pow (Nat.pos_of_ne_zero hj).ne']
      · simp
    simp only [f,kacComplexEval_ofReal,he,Complex.ofReal_one,norm_one]
  rw [hlen,hf₀] at h
  have hR₁ : 0<1-R := sub_pos.mpr hR
  have hx : 0<r/R := div_pos hr hR₀
  have hx' : r/R<1 := (div_lt_one hR₀).mpr hrR
  have hh := Real.log_le_log zero_lt_one h
  rw [Real.log_one,Real.log_mul (div_ne_zero hC.ne' (pow_ne_zero _ hR₁.ne')) (pow_ne_zero _ hx.ne'),
    Real.log_div hC.ne' (pow_ne_zero _ hR₁.ne'), Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
  exact (le_div_iff₀ (neg_pos.mpr (Real.log_neg hx hx'))).mpr (by linarith only [hh])

theorem realRootCount_compact_le_of_nonzero_coefficient
    {ξ : ℕ → ℝ} {n J : ℕ} {H r R : ℝ}
    (hJ : J ≤ n) (hξ : ξ J ≠ 0) (hH : ∀ j ≤ n, |ξ j| ≤ H)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) :
    let l := ((Finset.range J).filter (fun j => ξ j ≠ 0)).card
    (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ) ≤ (l:ℝ) +
      (Real.log (H/|ξ J|)+((l:ℝ)+1)*(-Real.log (1-R)))/(-Real.log (r/R)) := by
  classical
  let S := (Finset.range J).filter (fun j => ξ j ≠ 0)
  let η := kacEulerEliminate S ξ
  let ν (j : ℕ) := η (J+j)/η J
  have hs (j) (hj : j∈S) : j<J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hn : J ∉ S := fun h => (lt_irrefl J) (hs _ h)
  have hp (v : ℕ) : 0 < ∏ j ∈ S, (((J+v:ℕ):ℝ)-j) := by
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr (Nat.cast_lt.mpr ((hs j hj).trans_le (Nat.le_add_right _ _)))
  have hη : η J ≠ 0 := by
    have h := hp 0
    simp only [Nat.add_zero] at h
    exact mul_ne_zero h.ne' hξ
  have hν : ν 0=1 := by simp [ν,hη]
  have hzero (j : ℕ) (hj : j<J) : η j=0 := by
    by_cases hz : ξ j=0
    · simp [η,kacEulerEliminate,hz]
    have hjs : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hz⟩
    have hz' : (∏ i ∈ S, ((j:ℝ)-i))=0 := Finset.prod_eq_zero hjs (sub_self _)
    simp [η,kacEulerEliminate,hz']
  have hQ : kacPolynomial η n ≠ 0 := by
    intro h
    exact hη ((kacPolynomial_eq_zero_iff _ _).mp h J hJ)
  have hνP := kacPolynomial_ne_zero_of_constant (ξ := ν) (by rw [hν]; norm_num) (n-J)
  have hf (x : ℝ) : kacEval η n x=x^J*(η J*kacEval ν (n-J) x) := by
    rw [kacEval_factor_first_power hJ hzero]
    congr 1
    unfold kacEval
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←mul_assoc]
    congr 1
    dsimp only [ν]
    field_simp
  have hsame : realRootCount (kacPolynomial η n) (Set.Ioc 0 r) =
      realRootCount (kacPolynomial ν (n-J)) (Set.Ioc 0 r) := by
    rw [realRootCount_eq_ncard_kacEval_of_ne_zero hQ,realRootCount_eq_ncard_kacEval_of_ne_zero hνP]
    congr 1
    ext x
    change (x ∈ Set.Ioc 0 r ∧ kacEval η n x=0) ↔ _
    rw [hf]
    constructor
    · rintro ⟨hx,hz⟩
      exact ⟨hx,(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx.1.ne'))).resolve_left hη⟩
    · rintro ⟨hx,hz⟩
      simp [hx,hz]
  have hA : 0 < H/|ξ J| := div_pos ((abs_pos.mpr hξ).trans_le (hH J hJ)) (abs_pos.mpr hξ)
  have hcoeff (v : ℕ) (hv : v≤n-J) : |ν v| ≤ (H/|ξ J|)*((v+S.card).choose S.card:ℝ) := by
    have hd := hp 0
    simp only [Nat.add_zero] at hd
    simp only [ν,η,kacEulerEliminate,abs_div,abs_mul,abs_of_pos (hp v),abs_of_pos hd]
    rw [mul_div_mul_comm,mul_comm]
    exact mul_le_mul (div_le_div_of_nonneg_right (hH _ (by omega)) (abs_nonneg _))
      (euler_weight_ratio_le_choose hs v) (div_nonneg (prod_nonneg (fun j hj =>
        sub_nonneg.mpr (Nat.cast_le.mpr ((hs j hj).le.trans (Nat.le_add_right _ _))))) hd.le) hA.le
  have hl := log_bound_of_normalized_compact_roots hν hA hr hrR hR hcoeff
  have h := realRootCount_le_eulerEliminate_add_card S ξ n r hJ hξ hn
  rw [←hsame] at hl
  change (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ) ≤ _
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith only [hl])

end KacLimitSet2611

