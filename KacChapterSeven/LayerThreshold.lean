import KacChapterSeven.FilterLoss

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

structure LayerThreshold (m b : Path) (L A B Λ κ : ℝ) (n H : ℕ) : Prop where
  degree : 3 ≤ n
  floor : (10:ℝ)^9 ≤ H
  depth : 32*Real.log (Real.log n) ≤ H
  price : 8*Real.log (8*rowConstant L A) ≤ H
  slow : 2048*(L+1)^2 ≤ H
  early : 64*Real.log (256*B) ≤ H
  filter : FilterLoss n H B κ
  joint : LayerJoint m b Λ n H

theorem layer_threshold {m b : Path} {L Λ B κ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hΛ : 0 < Λ) (hb : 0 < B) (hk : 0 < κ) (A : ℝ) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop, ∃ H : ℕ,
      (H:ℝ) ≤ D*Real.log (Real.log n) ∧ LayerThreshold m b L A B Λ κ n H := by
  obtain ⟨δ,hδ,H₀,_,hj⟩ := layer_joint hp hL hΛ
  let D := 8192*(L+1)
  have hd : 0 < D := by unfold D; positivity
  let T := fun n : ℕ => Real.log n
  let H := fun n => ⌈D*Real.log (T n)⌉₊
  have ht : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_log_atTop.comp ht
  have hu : Tendsto (fun n => D*Real.log (T n)) atTop atTop := ht'.const_mul_atTop hd
  have hH : Tendsto H atTop atTop := tendsto_nat_ceil_atTop.comp hu
  have hw : Tendsto (fun n => (H n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hH
  have hv₁ : Tendsto (fun n => 1/(T n)^6) atTop (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)).comp ht).inv_tendsto_atTop
  have hv : Tendsto (fun n => 1/(T n)^6+2/Real.log (T n)) atTop (𝓝 0) := by
    simpa using hv₁.add (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop ht')
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 3),
    ht'.eventually (eventually_ge_atTop 1),hw.eventually (eventually_ge_atTop H₀),
    hw.eventually (eventually_ge_atTop ((10:ℝ)^9)),
    hw.eventually (eventually_ge_atTop (8*Real.log (8*rowConstant L A))),
    hw.eventually (eventually_ge_atTop (2048*(L+1)^2)),
    hw.eventually (eventually_ge_atTop (64*Real.log (256*B))),
    hH.eventually (filter_loss hb hk),hv.eventually (ge_mem_nhds hδ)]
    with n hn ht₁ ht₂ h₀ h₁ h₂ h₃ h₄ h₅ h₆
  change 1 ≤ Real.log (T n) at ht₂
  have hl : D * Real.log (T n) ≤ H n := Nat.le_ceil _
  have hu' : (H n:ℝ) < D*Real.log (T n)+1 := Nat.ceil_lt_add_one (by positivity)
  have hlow : 32*Real.log (T n) ≤ H n := by
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) (by linarith)
  have hf : 2*jetFloor L (1/256) (T n) ≤ H n := by
    unfold jetFloor
    unfold D at hl
    linarith only [hl]
  exact ⟨H n,show (H n:ℝ) ≤ (D+1)*Real.log (T n) by linarith,
    hn,h₁,hlow,h₂,h₃,h₄,h₅ n hn,hj n _ ht₁ h₆ h₀ hf⟩

end KacChapterSeven
