import KacChapterSeven.LayerDecay

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem dist_sum_bound (i : ℕ) (S : Finset ℕ) :
    (∑ l ∈ S, (1/2:ℝ)^Nat.dist i l) ≤ 4 := by
  have hh (T : Finset ℕ) (hT : InjOn (Nat.dist i) T) :
      (∑ l ∈ T, (1/2:ℝ)^Nat.dist i l) ≤ 2 := by
    rw [← Finset.sum_image (f := fun t => (1/2:ℝ)^t) hT]
    have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    exact (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
      (hs.tsum_eq.trans_le (by norm_num))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => i ≤ l)]
  apply le_trans _ (show (2:ℝ)+2 ≤ 4 by norm_num)
  apply add_le_add <;> apply hh <;> intro x hx y hy hxy <;>
    simp only [Finset.mem_coe,Finset.mem_filter,Nat.dist] at hx hy hxy <;> omega

def layerLevel (L : ℝ) (b : Path) (i : ℕ) := |b i| * Real.exp (-(0.99*L))

def layerResidual (L : ℝ) (b : Path) (w : MarkColumns) (i l N : ℕ) :=
  let s := tailStart i l (firstIndex (w i))
  |b l| * (markSample L w i)^s * discounted (markSample L w i) N (afterMark s (w l))

theorem residual_bound {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) {w : MarkColumns} {i l k : ℕ}
    (hi : i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1))) (hl : l ∈ block k)
    (hc : 10^8 ≤ m i) (hg : w ∈ ordinaryGood L m i) (N : ℕ) :
    layerResidual L b w i l N ≤ layerLevel L b i * (1/10 * (1/2)^Nat.dist i l) := by
  let j := firstIndex (w i)
  let y := markSample L w i
  let s := tailStart i l j
  have hL' : 30 ≤ L := by linarith
  have hm := all_scales hp (by linarith)
  have h_i : 0 < m i := by linarith [hm i]
  have h_l : 0 < m l := by linarith [hm l]
  have hr : y ∈ Ioo 0 1 := radMark_bounds (by linarith) _
  have hy := hr.1
  have h₁ := sub_pos.mpr hr.2
  have hmem : i ∈ block k := by
    unfold block
    rw [firstLayer]
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans
      (Nat.lt_succ_self _)⟩
  have hu : 0 ≤ layerWeight m b i := div_nonneg (abs_nonneg _) h_i.le
  have hd := mark_geometric_budget hL hc (position_info hg.1).2.2
  have hb : 0 < massBudget i l := by unfold massBudget; positivity
  calc
    _ ≤ |b l| * y^s * (massBudget i l / (m l*(1-y))) :=
      mul_le_mul_of_nonneg_left (good_discounted hmem hl hg N) (by positivity)
    _ = layerWeight m b l * (y^s * massBudget i l / (1-y)) := by
      unfold layerWeight; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ layerWeight m b i * Real.exp ((L-4.1)*((l:ℝ)-i)) * (y^s * massBudget i l/(1-y)) :=
      mul_le_mul_of_nonneg_right (relativeWeight hp hL' hi hl) (by positivity)
    _ = (layerWeight m b i / (1-y)) *
        (Real.exp ((L-4.1)*((l:ℝ)-i)) * (radMark L j)^s * massBudget i l) := by
      change _ = (layerWeight m b i / (1-y)) *
        (Real.exp ((L-4.1)*((l:ℝ)-i)) * y^s * massBudget i l)
      ring
    _ ≤ (layerWeight m b i / (1-y)) *
        (Real.exp (-(0.99*L)) * (100000 * (1/2)^Nat.dist i l)) :=
      mul_le_mul_of_nonneg_left (mass_decay (by linarith) i l j) (by positivity)
    _ = layerLevel L b i * ((100000 / (m i*(1-y))) * (1/2)^Nat.dist i l) := by
      unfold layerLevel layerWeight; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (by unfold layerLevel; positivity)

theorem cluster_residual {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) {w : MarkColumns} {i k : ℕ}
    (hi : i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1))) (hc : 10^8 ≤ m i)
    (hg : w ∈ ordinaryGood L m i) (N : ℕ) :
    (∑ l ∈ block k, layerResidual L b w i l N) ≤ 0.4 * layerLevel L b i := by
  apply (Finset.sum_le_sum fun l hl => residual_bound hp hL hi hl hc hg N).trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (dist_sum_bound i (block k))
    (show 0 ≤ layerLevel L b i by unfold layerLevel; positivity)
  linarith only [h]

end KacChapterSeven
