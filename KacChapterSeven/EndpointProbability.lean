import KacChapterSeven.ClusterCap
import KacChapterSeven.SectionRemainder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem evaluation_window {u T s a : ℝ} {K : ℕ} (hT : 1 ≤ T)
    (hs : s ≤ 20*T/K) (ha : 2 ≤ a) (hh : a*(100*T^2) ≤ K)
    (hu' : u ≤ 1) :
    ∃ M : ℕ, M ≤ K+1 ∧ (M:ℝ)*s ≤ 1/2 ∧ a*(u*T) ≤ M := by
  let M := ⌈a*T⌉₊
  have hp : 0 < a := by linarith
  have ht : 0 < T := by linarith
  have hM : (M:ℝ) ≤ 2*a*T := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ a*T by positivity)
    have h₁ := mul_le_mul ha hT (by norm_num) hp.le
    unfold M
    linarith only [h₁,he]
  have hk : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) hh
  refine ⟨M,?_,?_,?_⟩
  · have he : (M:ℝ) ≤ (K:ℝ) := by
      linarith only [hh,hM,mul_le_mul_of_nonneg_left (show T ≤ T^2 by nlinarith) hp.le,
        mul_pos hp ht]
    exact (Nat.cast_le.mp he).trans (Nat.le_succ _)
  · apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg M)).trans
    apply (mul_le_mul_of_nonneg_right hM (by positivity)).trans
    rw [← mul_div_assoc,div_le_iff₀ hk]
    linarith only [hh,mul_pos hp (sq_pos_of_pos ht)]
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hu') hp.le).trans (Nat.le_ceil _)

theorem cap_crossing {m b : Path} {L σ : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hσ : |σ| = 1) {K k : ℕ} (hK : 1 ≤ (K:ℝ)) (ht : 0 < logStep K)
    (hh : 0 < clusterCap m b k K)
    (hu : (K:ℝ)*logStep K^2 ≤ firstMassScale m (k+3)) :
    (iidCoefficientMeasure (inwardLaw m b)).real
      (prefixExceeded (2*K+1) (clusterCap m b k K) σ) ≤ 9 / logStep K ^ 2 := by
  apply (prefix_crossing_bound hp hL hh hσ _ (k+3)).trans
  have hk := zero_lt_one.trans_le hK
  have hm : 0 < m (firstLayer (k+3)) := zero_lt_two.trans_le (all_scales hp (by linarith) _)
  have hs : 0 < sd m b (k+3) := zero_lt_one.trans_le (sd_large (all_scales hp (by linarith)) _ _)
  push_cast
  rw [show (9:ℝ) / logStep K ^ 2 = 6/logStep K^2 + 3/logStep K^2 by ring]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ hm (by positivity)]
    unfold firstMassScale at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hK (sq_nonneg (logStep K))]
  · rw [clusterCap,mul_pow,mul_pow,Real.sq_sqrt hk.le]
    field_simp
    linarith

theorem scale_probability {m b : Path} {L σ c δ t : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hσ : |σ| = 1) (hc : c ∈ Ioc (0:ℝ) 20) (ht : 0 < t) (ht' : t ≤ 1)
    (hct : 3*t ≤ c) (hdt : 3*t ≤ δ) :
    ∀ᶠ v : ℕ in atTop,
      let K := (2:ℕ)^v
      ∃ E : Set Path, (iidCoefficientMeasure (inwardLaw m b)).real E ≤
          9/logStep K^2 + 2 * Real.exp (-(t*logStep K)) ∧
        ∀ x ∉ E, x 0 ≠ 0 → ∀ n : ℕ, K ≤ n → n ≤ 2*K →
          EndpointValue (signedKacCoefficients σ x) n (stripWidth K c) (δ*logStep K) := by
  let ν := inwardLaw m b
  letI : IsProbabilityMeasure ν := (inward_heavy hp hL).1
  filter_upwards [degree_growth.eventually (cap_window hp hL ht),strip_admissible hc,
    (logStep_growth.comp degree_growth).eventually (eventually_ge_atTop 1),
    (logStep_growth.comp degree_growth).eventually (eventually_ge_atTop (12/t))]
      with v hv hs hT hT'
  let K := (2:ℕ)^v
  change 1 ≤ logStep K at hT
  change 12/t ≤ logStep K at hT'
  have hh : 12 ≤ Real.exp (t*logStep K) := by
    linarith only [(div_le_iff₀ ht).mp hT',Real.add_one_le_exp (t*logStep K)]
  obtain ⟨k,hH,hl,hu,ha⟩ := hv
  let H := clusterCap m b k K
  let r := H*Real.exp (-2*(t*logStep K))/4
  have hk : 1 ≤ (K:ℝ) := by unfold K; push_cast; exact one_le_pow₀ (by norm_num)
  have hTpos := zero_lt_one.trans_le hT
  have hm := all_scales hp (by linarith) (firstLayer k)
  have hwidth : stripWidth K c ≤ 20*logStep K/K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 hTpos.le) (by positivity)
  obtain ⟨M,hM,hm',hm''⟩ := evaluation_window hT hwidth hm hl ht'
  have hr : 0 < r := by
    change 0 < H at hH
    unfold r
    positivity
  have hr' : 4*r ≤ |b (firstLayer k)| * Real.exp (-(t*logStep K)) := by
    unfold r
    change H ≤ |b (firstLayer k)| * Real.exp (t*logStep K) at ha
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  have hval := evaluation_mark_bound hp hL (firstLayer k) hσ hr hs.1.le hs.2 hM hm' hm'' hr'
  let E := prefixExceeded (2*K+1) H σ
  let D := {x : Path | |kacEval (signedKacCoefficients σ x) K (1-stripWidth K c)| ≤ r}
  refine ⟨E ∪ D,(measureReal_union_le _ _).trans (add_le_add
    (cap_crossing hp hL hσ hk hTpos hH hu) hval),?_⟩
  intro x hx h0 n hn hn'
  apply propagate_endpoint_value (zero_lt_one.trans_le hk) hn hH hct hdt hh ⟨hs.1.le,hs.2⟩
  · simpa only [signedKacCoefficients,pow_zero,one_mul] using h0
  · intro j hj
    exact le_of_not_gt fun ht => hx (Or.inl ⟨j,hj.trans (Nat.succ_le_succ hn'),ht.le⟩)
  · exact lt_of_not_ge fun h => hx (Or.inr h)

end KacChapterSeven
