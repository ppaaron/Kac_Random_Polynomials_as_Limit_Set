import KacChapterSeven.InitialSites

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def densityRate (r : ℕ) := 4*Real.exp (-((r:ℝ)^2)/2)

theorem density_tail {m : Path} (hm : ∀ i, 2 ≤ m i) (n l : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    (tableLaw m).real (densityEvent m n (l,r)) ≤ densityRate r := by
  letI := table_probability hm
  let A (k : ℕ) := {w : MarkTable |
    (r:ℝ)^2*(k+1) ≤ (occupied (initialSites m n l k) w).card}
  have h (k : ℕ) : (tableLaw m).real (A k) ≤
      2*Real.exp (-(k:ℝ))*Real.exp (-((r:ℝ)^2)/2) := by
    have hv := initialSites_mass hm n l (Nat.cast_nonneg (α:=ℝ) k)
    refine (occupied_upper hm _ (show (0:ℝ) ≤ 1 by norm_num) _).trans ?_
    rw [mul_assoc,←Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left
      (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    have ha : (9:ℝ) ≤ (r:ℝ)^2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_left (show Real.exp 1-1 ≤ 2 by
      linarith [Real.exp_one_lt_d9]) (flagMass_nn hm (initialSites m n l k))
    linarith only [hv,ha,hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  refine (measureReal_biUnion_finset_le (μ:=tableLaw m) (Finset.range (n+2)) A).trans
    ((Finset.sum_le_sum (fun k _ => h k)).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_budget _ _ (fun _ _ => le_rfl))
    (Real.exp_pos _).le

theorem density_good {m : Path} {n l r : ℕ} {w : MarkTable}
    (hm : ∀ i, 2 ≤ m i) (hr : 1 ≤ r) (hw : w ∉ densityEvent m n (l,r))
    {u : ℝ} (hu : 0 ≤ u) :
    ((occupied (initialSites m n l u) w).card:ℝ) ≤ 2*(r:ℝ)^2*(1+u) := by
  have hi : 0 < m l := by linarith [hm l]
  have hsmall : (occupied (initialSites m n l u) w).card ≤ n+1 := by
    unfold occupied initialSites layerSites
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : 1 ≤ (r:ℝ)^2 := one_le_pow₀ hr'
  by_cases hk : ⌈u⌉₊ < n+2
  · have hsub : occupied (initialSites m n l u) w ⊆ occupied (initialSites m n l ⌈u⌉₊) w := by
      apply Finset.filter_subset_filter
      intro j hj
      obtain ⟨ha,hb,hc⟩ := initialSites_mem.mp hj
      exact initialSites_mem.mpr ⟨ha,hb,hc.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hi.le)⟩
    have hb : ((occupied (initialSites m n l ⌈u⌉₊) w).card:ℝ) < (r:ℝ)^2*(⌈u⌉₊+1) :=
      lt_of_not_ge (fun he => hw (mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr hk,he⟩))
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hb.le.trans ?_)
    linarith [mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hu).le (sq_nonneg (r:ℝ)),
      mul_nonneg (sq_nonneg (r:ℝ)) hu]
  have he : (n:ℝ)+2 ≤ (⌈u⌉₊:ℝ) := by exact_mod_cast (le_of_not_gt hk)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hsmall
  push_cast at hc
  linarith [Nat.ceil_lt_add_one hu,mul_le_mul_of_nonneg_right hr2 hu]

end KacChapterSeven
