import KacChapterSeven.OutwardAbel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem drift_one_root {u : Path} {n m : ℕ} {d B b : ℝ} (hd : 0 < d)
    (hm : 2*m ≤ n) (hb : 0 ≤ b) (hb' : m*(1-b) ≤ 1/2) (hB : B < d*m/4)
    (hu : ∀ j ≤ n, (∑ i ∈ Finset.range j, (u i + d)) ≤ B) :
    realRootCount (kacPolynomial u n) (Icc b 1) ≤ 1 := by
  let S := {t | t ∈ Icc b 1 ∧ kacEval u n t = 0}
  have h (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hb.trans hx.1.1,hx.1.2⟩
    have hy' := hx'.1.trans_lt hxy
    have hpx : 0 < x := by
      rcases hx'.1.eq_or_lt with hz|hp
      · have hh := (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1.1 1)
          (Nat.cast_nonneg m)).trans hb'
        rw [← hz,sub_zero,mul_one] at hh
        have hmp : 0 < m := by
          by_contra! h0
          have hzero : m = 0 := by omega
          have h₀ := hu 0 (Nat.zero_le _)
          simp [hzero] at hB
          simp at h₀
          linarith
        have : (1:ℝ) ≤ m := by exact_mod_cast hmp
        linarith
      · exact hp
    let r := x/y
    have hr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos hpx hy',(div_lt_one hy').mpr hxy⟩
    have hn : 0 < n := by
      by_contra! h0
      have hm0 : m = 0 := by omega
      have h₀ := hu 0 (Nat.zero_le _)
      simp [hm0] at hB
      simp at h₀
      linarith
    have hw0 : 0 < gapWeight x r n 0 := by
      rw [gapWeight,pow_zero,one_mul,Nat.sub_zero]
      exact sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 hn.ne')
    have ht := abel_bound (gapWeight_decreasing hx' hr n) (by simp [gapWeight]) hu
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at ht
    have hz := two_root_identity hy' hx.2 hy.2
    change (∑ i ∈ Finset.range (n+1), gapWeight x r n i * u i) = 0 at hz
    rw [hz,zero_add] at ht
    have hg := gapWeight_lower hx' hr
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1.1 1) (Nat.cast_nonneg m)).trans hb') hm
    linarith only [ht,mul_le_mul_of_nonneg_right hg hd.le,mul_lt_mul_of_pos_left hB hw0]
  rw [realRootCount,Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have h₁ := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
  have h₂ := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  rw [kacPolynomial_eval] at h₁ h₂
  exact le_antisymm (le_of_not_gt (h y x ⟨hy',h₂⟩ ⟨hx',h₁⟩))
    (le_of_not_gt (h x y ⟨hx',h₁⟩ ⟨hy',h₂⟩))

def nearCut (k : ℕ) := 1 - 1 / scale k^10

theorem edge_budget : ∀ᶠ k in atTop, let a := scale k
    let m := ⌈a^9⌉₊
    0 ≤ nearCut k ∧ (m:ℝ)*(1-nearCut k) ≤ 1/2 ∧ 2*(m:ℝ) ≤ height k ∧
    3*a*startLength k < slope / a * m / 4 := by
  have hd := slope_pos
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop 4),
    scale_tendsto.eventually (eventually_gt_atTop (24/slope)),
    scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 9).eventually
      (eventually_ge_atTop 4))] with k h₁ h₂ h₃
  let a := scale k
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' := zero_lt_one.trans_le ha
  have hc (j : ℕ) : (⌈a^j⌉₊:ℝ) ≤ 2*a^j := by
    linarith only [one_le_pow₀ ha (n := j),Nat.ceil_lt_add_one (pow_nonneg ha'.le j)]
  change 4 ≤ height k / a^9 at h₃
  change 4 ≤ a at h₁
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < a^10)).mpr (one_le_pow₀ ha)),?_,?_,?_⟩
  · rw [nearCut,sub_sub_cancel,mul_one_div,div_le_iff₀ (by positivity : 0 < a^10)]
    change (⌈a^9⌉₊:ℝ) ≤ 1/2*a^10
    nlinarith only [hc 9,mul_le_mul_of_nonneg_right h₁ (pow_nonneg ha'.le 9)]
  · linarith only [hc 9,(le_div_iff₀ (by positivity : 0 < a^9)).mp h₃]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc 6) (by positivity : 0 ≤ 3*a))
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.le_ceil (a^9)) (by positivity : 0 ≤ slope/a)) (by norm_num))
    change 24 / slope < a at h₂
    field_simp
    linarith only [(div_lt_iff₀ hd).mp h₂]

theorem outward_near_root : ∀ᵐ u ∂outP, ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n →
    u ∈ safeBefore k n → realRootCount (kacPolynomial u n) (Icc (nearCut k) 1) ≤ 1 := by
  filter_upwards [negative_sum] with u hu
  filter_upwards [hu,edge_budget,scale_tendsto.eventually (eventually_ge_atTop |shift|),
    scale_tendsto.eventually (eventually_ge_atTop slope)] with k hk he h₁ h₂
  intro n hn hs
  have ha := scale_one_le k
  have ha' := zero_lt_one.trans_le ha
  have hd := slope_pos
  have hm : 2*⌈scale k^9⌉₊ ≤ n := by exact_mod_cast he.2.2.1.trans hn
  apply drift_one_root (by positivity) hm he.1 he.2.1 he.2.2.2
  intro j hj
  rcases le_total (startLength k) j with h|h
  · rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc]
    have hz : 0 ≤ 3*scale k*(startLength k:ℝ) := by positivity
    linarith only [hk n hs j h hj,hz]
  · have hh (i : ℕ) (hi : i ∈ Finset.range j) : u i + slope / scale k ≤ 3*scale k := by
      have ht := (abs_le.mp (hs i ((Finset.mem_range.mp hi).trans_le hj))).2
      linarith only [ht,(abs_le.mp h₁).1,(div_le_one ha').mpr h₂,ha]
    apply (Finset.sum_le_sum hh).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)

end KacChapterSeven
