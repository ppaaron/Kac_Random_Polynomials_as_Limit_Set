import KacChapterSeven.SparseCells

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sparseSets (X δ : ℝ) (K : ℕ) :=
  (sparseCells X δ).powerset.filter (fun J => J.card ≤ K)

def sparseFailure (w X δ : ℝ) (I : Finset ℕ) (r : ℕ) :=
  ⋃ J ∈ sparseSets X δ I.card,
    {z : MarkTable | (r:ℝ)/4 ≤ (occupied (I ×ˢ meshWindow w δ J) z).card}

theorem mesh_mass {w δ : ℝ} {I J : Finset ℕ} {m : Path} (hm : ∀ i, 2 ≤ m i)
    (hw : 0 < w) (hd : 0 < δ) (hj : J.card ≤ I.card) :
    flagMass m (I ×ˢ meshWindow w δ J) ≤ I.card*(3*δ+1/w)*siteIntensity m w I := by
  rw [rectangle_mass,siteIntensity,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith [hm i])
  refine (meshWindow_card hw hd J).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hj) (by positivity : 0 ≤ w*(3*δ)+1)).trans_eq ?_)
  field_simp

theorem sparse_tail {w X δ t : ℝ} {I : Finset ℕ} {m : Path} (hm : ∀ i, 2 ≤ m i)
    (hw : 0 < w) (hd : 0 < δ) (ht : 0 ≤ t) (r : ℕ) :
    (tableLaw m).real (sparseFailure w X δ I r) ≤
      Real.exp ((sparseCells X δ).card - t*(r/4) +
        I.card*(3*δ+1/w)*siteIntensity m w I * Real.exp t) := by
  letI := table_probability hm
  let J := sparseSets X δ I.card
  let A := I.card*(3*δ+1/w)*siteIntensity m w I
  have hJ : (J.card:ℝ) ≤ Real.exp (sparseCells X δ).card := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
    rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,←mul_one ((↑(sparseCells X δ).card):ℝ),
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  let E (U : Finset ℕ) := {z : MarkTable | (r:ℝ)/4 ≤ (occupied (I ×ˢ meshWindow w δ U) z).card}
  have hh (U) (hu : U ∈ J) : (tableLaw m).real (E U) ≤ Real.exp (-t*(r/4)+A*Real.exp t) := by
    refine (occupied_upper hm _ ht _).trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
    exact mul_le_mul (mesh_mass hm hw hd (Finset.mem_filter.mp hu).2)
      (by linarith) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))
      ((flagMass_nn hm _).trans (mesh_mass hm hw hd (Finset.mem_filter.mp hu).2))
  refine (measureReal_biUnion_finset_le J E).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  unfold A
  congr 1
  ring

end KacChapterSeven
