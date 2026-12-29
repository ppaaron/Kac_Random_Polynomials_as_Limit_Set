import KacChapterSeven.MarkWitness
import KacChapterSeven.InwardOscillation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611
open scoped NNReal

theorem cluster_exp_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun v : ℕ => Real.exp (-(c * Real.sqrt v))) := by
  have h : Tendsto (fun v : ℕ => c * Real.sqrt v) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  apply Summable.of_norm_bounded_eventually (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually ((Real.tendsto_exp_div_pow_atTop 4).eventually
    (eventually_ge_atTop (1/c^4))),eventually_ge_atTop (1:ℕ)] with v hv h₁
  have hp : 0 < (v:ℝ) := Nat.cast_pos.mpr h₁
  change 1/c^4 ≤ Real.exp (c * Real.sqrt v) / (c * Real.sqrt v)^4 at hv
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,
    show (4:ℕ)=2*2 from rfl,pow_mul (Real.sqrt _),Real.sq_sqrt hp.le] at hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,← one_div,
    one_div_le_one_div (by positivity) (by positivity)]
  norm_num only [show (2:ℕ)*2=4 from rfl] at hv
  exact le_of_mul_le_mul_right (a := c^4) (by linarith only [hv]) (by positivity)

theorem bounded_sum_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    {H : ℕ} (hb : ∀ k < H, ∀ w, X k w ∈ Icc (0:ℝ) (2*H))
    {t μ : ℝ} (ht : 0 < t)
    (he : μ+t ≤ ∑ k ∈ Finset.range H, ∫ w, X k w ∂P) :
    P.real {w | (∑ k ∈ Finset.range H, X k w) < μ} ≤
      Real.exp (-(t^2)/(2*(H:ℝ)^3)) := by
  let Y := fun k w => -(X k w - ∫ z, X k z ∂P)
  have hy : iIndepFun Y P := hi.comp (fun k y => -(y - ∫ z, X k z ∂P))
    (fun _ => by fun_prop)
  have hmgf (k : ℕ) (hk : k ∈ Finset.range H) : HasSubgaussianMGF (Y k) ((H:ℝ≥0)^2) P := by
    have ha := (hasSubgaussianMGF_of_mem_Icc (μ := P) (hm k).aemeasurable
      (ae_of_all _ (hb k (Finset.mem_range.mp hk)))).neg
    have hnorm : ‖(2:ℝ)*H-0‖₊ / 2 = (H:ℝ≥0) := by
      apply NNReal.eq
      simp
    rw [hnorm] at ha
    exact ha
  have hsub : {w | (∑ k ∈ Finset.range H, X k w) < μ} ⊆
      {w | t ≤ ∑ k ∈ Finset.range H, Y k w} := by
    intro w hw
    unfold Y
    simp only [mem_setOf_eq,Finset.sum_neg_distrib,Finset.sum_sub_distrib] at hw ⊢
    linarith
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hy
    (c := fun _ => (H:ℝ≥0)^2) (s := Finset.range H) hmgf ht.le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  push_cast at h
  rwa [show (H:ℝ)^3 = H * (H:ℝ)^2 by ring]

end KacChapterSeven
