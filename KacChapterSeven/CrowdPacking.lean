import KacChapterSeven.LossTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem SeparatedCost.packing {S : Finset ℝ} {τ H δ R : ℝ} {k : ℕ}
    (h : SeparatedCost S τ H) (hd : Real.exp R*δ ≤ τ) (hr : 0 ≤ R)
    (hk : H ≤ k*R) : LocalPacking S δ k := by
  intro x hx
  let T := S.filter fun y => |y-x| ≤ δ
  have hu (y) (hy : y ∈ T.erase x) : R ≤ distanceCost τ x y := by
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
    have hh := (Finset.mem_filter.mp hy').2
    rw [abs_sub_comm] at hh
    exact distanceCost_large hne.symm ((mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans hd)
  have hs : T.erase x ⊆ S := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hh := (Finset.sum_le_sum hu).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_left _ _))
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  by_contra! hc
  change k < T.card at hc
  have ht : k ≤ (T.erase x).card := by
    by_cases hm : x ∈ T
    · rw [Finset.card_erase_of_mem hm]; omega
    rw [Finset.erase_eq_of_notMem hm]
    exact hc.le
  exact (h x hx).not_ge (hk.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hr).trans hh))

theorem spacing_and_number {m : Path} {w X τ H C : ℝ} {I : Finset ℕ}
    (hm : ∀ i, 2 ≤ m i) (hw : 1 ≤ w) (hx : 0 ≤ X) (ht : 0 < τ)
    (hc : (1+X)*siteIntensity m w I ≤ C/8)
    (hl : 4*√(τ*(1+X))*siteIntensity m w I ≤ H/4) :
    (tableLaw m).real
      (spacingFailure w τ H (siteBox w X I) ∪
        {z | C ≤ ((occupied (siteBox w X I) z).card:ℝ)}) ≤
      C/8 * Real.exp (-H/4) + Real.exp (-C/2) := by
  letI := table_probability hm
  have h := (siteBox_mass hm hw hx I).trans hc
  have h₀ := flagMass_nn hm (siteBox w X I)
  refine (measureReal_union_le _ _).trans (add_le_add ((spacing_tail hm hw hx ht H).trans ?_)
    ((occupied_upper hm _ (by norm_num : (0:ℝ) ≤ 1) C).trans ?_))
  · exact mul_le_mul hc (Real.exp_le_exp.mpr (by linarith only [hl]))
      (Real.exp_pos _).le (h₀.trans h)
  apply Real.exp_le_exp.mpr
  linarith only [h,h₀,mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le h₀]

end KacChapterSeven
