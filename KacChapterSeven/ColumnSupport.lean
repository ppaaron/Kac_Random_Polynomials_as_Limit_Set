import KacChapterSeven.ClusterResidual

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def validMarks (w : MarkColumns) :=
  ∀ i j : ℕ, ((w i j).1 = 0 ∨ (w i j).1 = 1) ∧ (w i j).2 ∈ Icc (1:ℝ) 2

theorem validMarks_ae {m : Path} (hm : ∀ i, 2 ≤ m i) :
    ∀ᵐ w ∂columns m, validMarks w := by
  apply ae_all_iff.mpr
  intro i
  let V := fun z : ℝ × ℝ => (z.1 = 0 ∨ z.1 = 1) ∧ z.2 ∈ Icc (1:ℝ) 2
  apply (column_map hm i).quasiMeasurePreserving.ae (p := fun x => ∀ j, V (x j))
  apply ae_all_iff.mpr
  intro j
  apply (marks_eval (m := fun _ => m i) (fun _ => hm i) j).quasiMeasurePreserving.ae (p := V)
  letI := mark_prob (hm i)
  letI := uniform_prob
  letI := activation_prob (hm i)
  have h : activation (m i) ({0,1} : Set ℝ) = 1 := by
    have hu := measure_univ (μ := activation (m i))
    simpa [activation] using hu
  have hu : intervalUniform (Icc 1 2) = 1 := by norm_num [intervalUniform,Real.volume_Icc]
  let S := ({0,1} : Set ℝ) ×ˢ Icc (1:ℝ) 2
  have hs : MeasurableSet S := (Set.toFinite _).measurableSet.prod measurableSet_Icc
  have he : markLaw (m i) S = 1 := by
    change (activation (m i) |>.prod intervalUniform) (_ ×ˢ _) = _
    rw [Measure.prod_prod,h,hu,one_mul]
  have hh : ∀ᵐ z ∂markLaw (m i), z ∈ S := by
    rw [ae_iff]
    change markLaw (m i) Sᶜ = 0
    rw [prob_compl_eq_one_sub hs,he,tsub_self]
  exact hh

theorem no_intervening_hits {m : Path} {w : MarkColumns} {k i l : ℕ}
    (hv : validMarks w) (hi : i ∈ block k) (hl : l ∈ block k)
    (hg : w ∈ positionGood m i) (h : i < l)
    (p : ℕ) (hsmall : p < tailStart i l (firstIndex (w i))) : (w l p).1 = 0 := by
  by_contra hp
  have hex : {a | a ≤ p ∧ (w l a).1 ≠ 0}.Nonempty := ⟨p,le_rfl,hp⟩
  let j := sInf {a | a ≤ p ∧ (w l a).1 ≠ 0}
  have hj : j ≤ p ∧ (w l j).1 ≠ 0 := Nat.sInf_mem hex
  have hhit : w l ∈ firstHit j := by
    refine ⟨fun a ha => ?_,(hv l j).1.resolve_left hj.2⟩
    by_contra hn
    exact (not_le.mpr ha) (Nat.sInf_le (s := {a | a ≤ p ∧ (w l a).1 ≠ 0}) ⟨ha.le.trans hj.1,hn⟩)
  rw [tailStart,if_neg h.not_gt,if_neg h.ne'] at hsmall
  apply hg.2
  refine mem_iUnion.mpr ⟨l-i-1,?_⟩
  rw [show i+(l-i-1+1) = l by omega]
  refine ⟨mem_iUnion.mpr ⟨firstIndex (w i),(position_info hg).1,?_⟩,?_⟩
  · exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (hj.1.trans_lt hsmall),hhit⟩
  · change l ∈ block (clusterIndex i)
    rwa [layerIn_cluster hi]

end KacChapterSeven
