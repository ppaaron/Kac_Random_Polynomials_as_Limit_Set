import KacChapterSeven.ErrorGoal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

structure SparseMass {α : Type} (S : Finset α) (x : α → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  pos : ∀ p ∈ S, 0 ≤ x p
  count : ∀ t : ℝ, 0 ≤ t → ((S.filter (fun p => x p ≤ t)).card:ℝ) ≤ C*Real.exp t

variable {α : Type} {S T : Finset α} {x : α → ℝ} {C A : ℝ}

theorem SparseMass.subset (h : SparseMass S x C) (hs : T ⊆ S) : SparseMass T x C :=
  ⟨h.nn,fun p hp => h.pos p (hs hp),fun t ht =>
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hs)))
      (h.count t ht)⟩

theorem SparseMass.sum (h : SparseMass S x C) :
    (∑ p ∈ S, Real.exp (-2*x p)) ≤ 6*C := by
  let a (p) := ⌊x p⌋₊
  let I := Finset.range (S.sup a+1)
  have hm (p) (hp : p ∈ S) : a p ∈ I :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  have hc := h.nn
  have hh (j) (_ : j ∈ I) :
      (∑ p ∈ S with a p = j, Real.exp (-2*x p)) ≤ C*Real.exp 1 * (1/2:ℝ)^j := by
    have hu : S.filter (fun p => a p = j) ⊆ S.filter (fun p => x p ≤ (j:ℝ)+1) := by
      intro p hp
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp',(Nat.lt_floor_add_one _).le⟩
    have hk := le_trans (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card hu))
      (h.count _ (by positivity))
    have hv (p) (hp : p ∈ S.filter (fun p => a p = j)) :
        Real.exp (-2*x p) ≤ Real.exp (-2*j) := by
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Nat.floor_le (h.pos p hp')) (by norm_num))
    refine (Finset.sum_le_sum hv).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,←Real.exp_add,show (j:ℝ)+1+ -2*j = 1+ -(j:ℝ) by ring,Real.exp_add,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (half_geometric _) (by positivity)
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum hh).trans ?_
  rw [←Finset.mul_sum, mul_assoc,mul_comm 6]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have he : (∑ j ∈ I, (1/2:ℝ)^j) ≤ 2 := by
    rw [show I = Finset.range (S.sup a+1) by rfl,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
    linarith only [show 0 ≤ (1/2:ℝ)^(S.sup a+1) by positivity]
  exact (mul_le_mul (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) he
    (by positivity) (by norm_num)).trans_eq (by norm_num)

theorem SparseMass.bound (h : SparseMass S x C) (ha : 0 ≤ A) {f : α → ℝ}
    (hf : ∀ p ∈ S, |f p| ≤ A*Real.exp (-2*x p)) : |∑ p ∈ S, f p| ≤ A*(6*C) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.sum ha

end KacChapterSeven
