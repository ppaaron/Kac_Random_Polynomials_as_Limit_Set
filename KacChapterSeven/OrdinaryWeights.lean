import KacChapterSeven.OrdinaryGood

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def layerWeight (m b : Path) (i : ℕ) := |b i| / m i

theorem ordinary_weight {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {k j : ℕ} (hj : j < k+1) :
    layerWeight m b (firstLayer k+j) =
      layerWeight m b (firstLayer k) * Real.exp ((L-4.1)*j) := by
  let r := firstLayer k
  have h₀ := (hp.2 k).2.2.1 0 (by omega)
  simp only [Nat.add_zero,pow_zero,one_mul] at h₀
  have hm := base_scale hp (by linarith) k
  have hh : 0 < m (firstLayer k) := by linarith
  unfold layerWeight
  rw [(hp.2 k).1 _ hj.le,(hp.2 k).2.2.1 _ hj,h₀,
    show (-Real.exp L)^j * Real.exp L * prefixSD m b (firstLayer k) *
        Real.sqrt (m (firstLayer k)) =
      (-Real.exp L)^j * (Real.exp L * prefixSD m b (firstLayer k) *
        Real.sqrt (m (firstLayer k))) by ring,
    abs_mul,abs_pow,abs_neg,abs_of_pos (Real.exp_pos L),← Real.exp_nat_mul,
    sub_mul,Real.exp_sub,mul_comm (j:ℝ) L]
  field_simp

theorem weight_sum {k : ℕ} {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (j : ℕ) (hj : j ≤ k+1) :
    (∑ i ∈ Finset.Ico (firstLayer k) (firstLayer k+j), layerWeight m b i) ≤
      layerWeight m b (firstLayer k) * Real.exp ((L-4.1)*j) := by
  have hq : 0 ≤ layerWeight m b (firstLayer k) := div_nonneg (abs_nonneg _)
    (zero_le_two.trans (base_scale hp (by linarith) _))
  induction j with
  | zero => simp [hq]
  | succ j ih =>
    rw [← Nat.add_assoc,Finset.sum_Ico_succ_top (Nat.le_add_right _ _),
      ordinary_weight hp hL (Nat.lt_of_succ_le hj),Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      Real.exp_add,← mul_assoc]
    apply (add_le_add (ih (by omega)) le_rfl).trans
    have hstep : 2 ≤ Real.exp (L-4.1) := by linarith only [hL,Real.add_one_le_exp (L-4.1)]
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

theorem blockWeight_upper {k j : ℕ} {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hj : j ≤ k+1) :
    layerWeight m b (firstLayer k+j) ≤
      layerWeight m b (firstLayer k) * Real.exp ((L-4.1)*j) := by
  rcases hj.eq_or_lt with h|h
  · subst j
    let t := firstLayer k + (k+1)
    have hm := all_scales hp (by linarith)
    have ht : 0 < m t := by linarith [hm t]
    apply le_trans _ (weight_sum hp hL _ le_rfl)
    change |b t| / m t ≤ _
    have he : b t = -(m t) * ∑ i ∈ Finset.Ico (firstLayer k) t, b i / m i := (hp.2 k).2.2.2
    rw [he,abs_mul,abs_neg,abs_of_pos ht,mul_div_cancel_left₀ _ ht.ne']
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_div,abs_of_pos (by linarith [hm i] : 0 < m i)]; exact le_rfl
  · exact (ordinary_weight hp hL h).le

theorem relativeWeight {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {k i l : ℕ} (hi : i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1))) (hl : l ∈ block k) :
    layerWeight m b l ≤ layerWeight m b i * Real.exp ((L-4.1)*((l:ℝ)-i)) := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hc,hd⟩ := Finset.mem_Ico.mp hl
  rw [firstLayer] at hd
  have hx := ordinary_weight hp hL (k := k) (j := i-firstLayer k) (by omega)
  have hy := blockWeight_upper hp hL (k := k) (j := l-firstLayer k) (by omega)
  rw [Nat.add_sub_of_le ha,Nat.cast_sub ha] at hx
  rw [Nat.add_sub_of_le hc,Nat.cast_sub hc] at hy
  rw [hx,mul_assoc,← Real.exp_add,show (L-4.1)*((i:ℝ)-firstLayer k) +
    (L-4.1)*((l:ℝ)-i) = (L-4.1)*((l:ℝ)-firstLayer k) by ring]
  exact hy

end KacChapterSeven
