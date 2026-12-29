import KacChapterSeven.GridJoint
import KacFiniteMomentLimitSet.AdmissibleCountJointTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem grid_excess {m b a c : Path} {L A B Λ κ y : ℝ} {n H C : ℕ}
    {S : Finset RowIndex} {σ : Bool → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hΛ : 0 < Λ)
    (h : LayerThreshold m b L A B Λ κ n H) (ho : RowOffsets m b a c B n)
    (hg : RowGrid n C S y) (hC : κ*Real.log n ≤ C) (hh : H ≤ C) :
    (tableLaw m).real {w | w ∉ localFailure L A n m b ∧
      C+H*S.card ≤ ∑ s ∈ S, gridRoots m b a σ n y s w / 2} ≤
      Real.exp (-(Λ/2*((C/2:ℕ):ℝ))) * ((1-Real.exp (-(Λ/2)))⁻¹)^S.card := by
  classical
  letI := table_probability (all_scales hp (by linarith))
  let G := (localFailure L A n m b)ᶜ
  let X (s : S) (w : MarkTable) := gridRoots m b a σ n y s.val w/2
  let P (s : S) (u : ℕ) (_ : MarkTable) := gridPass n c y s.val u
  have hb (w : MarkTable) (_ : w ∈ G) (v : S → Fin (C+1))
      (hv : ∀ s, v s = 0 ∨ H ≤ (v s).val) :
      ∑ s ∈ Finset.univ.filter (fun s : S => ¬P s (v s).val w),
        ((v s).val:ℝ) ≤ (C:ℝ)/2 := by
    have h' := h.filter y (zero_lt_one.trans_le hg.lo) c ho.cost ho.total S C v hv
    exact h'.trans (by linarith only [hC])
  have h' := measureReal_count_excess_le_of_admissible_thresholds
    (P:=tableLaw m) (fun _ : S => H) (fun _ => hh) X G P hΛ hb
    (grid_joint hσ hp hL hA h ho hg)
  have he (w : MarkTable) : (∑ s : S, X s w) =
      ∑ s ∈ S, gridRoots m b a σ n y s w / 2 :=
    Finset.sum_coe_sort S (fun s => gridRoots m b a σ n y s w / 2)
  simp_rw [he] at h'
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,Nat.mul_comm H,
    G,Set.inter_def,mem_compl_iff,mem_setOf_eq] using h'

end KacChapterSeven
