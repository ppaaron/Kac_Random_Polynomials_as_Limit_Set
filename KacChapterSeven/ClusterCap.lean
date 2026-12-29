import KacChapterSeven.ClusterGap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def clusterCap (m b : Path) (k K : ℕ) :=
  √(K:ℝ) * sd m b (k+3) * logStep K

theorem gap_exp_budget {L t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∀ T : ℝ, width k^2 ≤ T → T ≤ (20*L)*width k ^ 2 →
      100*T^2 ≤ Real.exp (width k) ∧ 28*L*width k ≤ t*T := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun _ => by simp [width]) tendsto_natCast_atTop_atTop
  filter_upwards [hw.eventually (eventually_ge_atTop (120*100*(20*L)^2)),
    hw.eventually (eventually_ge_atTop (28*L/t))] with k hk hl
  intro T hlo hhi
  have hn := (sq_nonneg _).trans hlo
  constructor
  · have h0 := pow_le_pow_left₀ hn hhi 2
    have h1 := mul_le_mul_of_nonneg_right hk (pow_nonneg (width_pos k).le 4)
    have h2 := Real.pow_div_factorial_le_exp (width k) (width_pos k).le 5
    norm_num [Nat.factorial] at h2
    linarith only [h0,h1,h2]
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hl) (width_pos k).le,
      mul_le_mul_of_nonneg_left hlo ht.le]

theorem cap_window {m b : Path} {L t : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 0 < t) :
    ∀ᶠ K : ℕ in atTop, ∃ k : ℕ, 0 < clusterCap m b k K ∧
      firstMassScale m k * (100*logStep K^2) ≤ K ∧
      (K:ℝ)*logStep K^2 ≤ firstMassScale m (k+3) ∧
      clusterCap m b k K ≤ |b (firstLayer k)| * Real.exp (t*logStep K) := by
  have hl : 0 ≤ L := by linarith
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (gap_exp_budget (L := L) ht)
  filter_upwards [cluster_window hp hL k₀,logStep_growth.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with K hK hT hK'
  obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := hK
  obtain ⟨he,hf⟩ := hk₀ k hk _ h₃ h₄
  obtain ⟨hs,hu,hr⟩ := cluster_window_size hp hL k h₁ h₂ he
  have hpos (j : ℕ) : 0 < sd m b j := zero_lt_one.trans_le (sd_large (all_scales hp hl) _ _)
  have hT' := zero_lt_one.trans_le hT
  have hsd := hpos (k+3)
  have hb : b (firstLayer k) = Real.exp L * sd m b k * √(firstMassScale m k) := by
    simpa only [firstMassScale,sd,Nat.add_zero,pow_zero,one_mul] using
      (hp.2 k).2.2.1 0 (Nat.succ_pos _)
  refine ⟨k,by unfold clusterCap; positivity,hs,hu,?_⟩
  rw [hb]
  have hw := width_pos k
  have hG : 0 < firstMassScale m k := zero_lt_two.trans_le (all_scales hp hl _)
  have hz := hpos k
  rw [abs_of_pos (by positivity)]
  have hlog : logStep K ≤ Real.exp (width k) := by nlinarith only [he,hT]
  apply (mul_le_mul (mul_le_mul hr (cluster_sd_growth hp hL k) hsd.le (by positivity)) hlog
    hT'.le (by positivity)).trans
  calc
    _ = sd m b k * √(firstMassScale m k) *
        Real.exp (15*L*width k + 12*L*width k + width k) := by
      simp only [Real.exp_add]
      ring
    _ ≤ sd m b k * √(firstMassScale m k) * Real.exp (L+t*logStep K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [hl,hf,mul_le_mul_of_nonneg_right hL hw.le,hw]
    _ = _ := by rw [Real.exp_add]; ring

end KacChapterSeven
