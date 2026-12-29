import KacChapterSeven.EndpointTiming
import KacChapterSeven.GridCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem endpoint_height_limit {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun n : ℕ => (endpointHeight ρ n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hr))

theorem endpoint_loss_limit {ρ B : ℝ} (hr : 0 < ρ) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, 8*(B*Real.log n)*Real.log (Real.exp 1+endpointHeight ρ n) ≤
      removalFraction*endpointHeight ρ n*endpointHeight ρ n := by
  have he := endpoint_height_limit hr
  have h : Tendsto (fun n : ℕ => Real.exp 1+(endpointHeight ρ n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (Real.exp_pos _).le) he
  let δ := ρ*removalFraction/(16*B)
  have hd : 0 < δ := by unfold δ removalFraction; positivity
  filter_upwards [he.eventually (eventually_ge_atTop (Real.exp 1)),
    h.eventually (Real.isLittleO_log_id_atTop.bound hd),eventually_ge_atTop 3] with n hn hl hd'
  let H : ℝ := endpointHeight ρ n
  have hh : 0 ≤ H := Nat.cast_nonneg _
  have ht := (row_depth hd').1
  change Real.exp 1 ≤ H at hn
  change ‖Real.log (Real.exp 1+H)‖ ≤ δ*‖Real.exp 1+H‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ Real.exp 1+H)] at hl
  have h₁ := (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left
    (show Real.exp 1+H ≤ 2*H by linarith) hd.le))
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*(B*Real.log n))).trans
  have h₂ : ρ*Real.log n ≤ H := Nat.le_ceil _
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ removalFraction*H by
    unfold removalFraction; positivity)
  apply le_trans _ (h₃.trans_eq (by ring))
  unfold δ
  exact le_of_eq (by field_simp; ring)

theorem endpoint_limits {ρ L B : ℝ} (hr : 0 < ρ) (hL : 30 ≤ L) (hb : 0 < B) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, EndpointParameters L A B (endpointTime ρ n) n (endpointHeight ρ n) ∧
      Real.log (Real.log n) ≤ (endpointTime ρ n)⁻¹ ∧
      2*jetFloor L (1/256) (Real.log n) ≤ endpointHeight ρ n := by
  have he := endpoint_height_limit hr
  filter_upwards [endpoint_timing hr,endpoint_loss_limit hr hb,eventually_ge_atTop 3,
    he.eventually (eventually_ge_atTop ((10:ℝ)^9)),
    he.eventually (eventually_ge_atTop (2048*(L+1)^2)),
    he.eventually (eventually_ge_atTop (64*Real.log (256*B))),
    he.eventually (eventually_ge_atTop (8*Real.log (8*rowConstant L A))),
    log_depth_bound (by positivity : 0 < 1024*(L+1)) hr] with n ht hl hn h₀ h₁ h₂ h₃ h₄
  have h := Nat.le_ceil (ρ*Real.log n)
  change ρ*Real.log n ≤ endpointHeight ρ n at h
  refine ⟨⟨hn,ht.1,ht.2.1,ht.2.2.1,h₀,h₁,h₂,?_,h₃,hl⟩,ht.2.2.2,?_⟩
  · linarith only [h,h₄.2.2,mul_nonneg (show 0 ≤ L by linarith)
      (show 0 ≤ Real.log (Real.log n) by linarith only [h₄.2.1]),h₄.2.1]
  · unfold jetFloor
    linarith only [h,h₄.2.2]

end KacChapterSeven
