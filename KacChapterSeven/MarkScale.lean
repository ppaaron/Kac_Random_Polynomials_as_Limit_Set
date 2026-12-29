import KacChapterSeven.RestoredError

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clockExponent := fraction * (1-1/8000)

def ClockWeight (K : ℕ) (w : ℝ) :=
  (K:ℝ)^(-clockExponent)/2 ≤ w ∧ w ≤ (K:ℝ)^(-clockExponent)

theorem clockExponent_bounds : 0.9998 < clockExponent ∧ clockExponent < fraction := by
  norm_num [clockExponent,fraction]

theorem ClockWeight.pos {K : ℕ} {w : ℝ} (h : ClockWeight K w) (hK : 0 < K) : 0 < w :=
  lt_of_lt_of_le (by positivity) h.1

theorem nat_power_large {q : ℝ} (h : 0 < q) (C : ℝ) :
    ∀ᶠ K : ℕ in atTop, C ≤ (K:ℝ)^q :=
  ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop C)

theorem nat_power_small {q : ℝ} (h : q < 0) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ K : ℕ in atTop, (K:ℝ)^q ≤ C :=
  ((tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (ge_mem_nhds hc) |>.mono
      (fun K hK => by simpa using hK)

theorem clockWeight_hits :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, n < 2*K →
      clocks.real {x | (K:ℝ)^(1/4:ℝ) ≤ hitMass n w x} ≤ 0.00000001 := by
  filter_upwards [nat_power_small (show 1-clockExponent-1/4 < 0 by
      linarith only [clockExponent_bounds.1]) (by norm_num : (0:ℝ)<0.000000005),
    eventually_gt_atTop 0] with K h hk w hw n hn
  have hp : (0:ℝ) < K := by positivity
  have hl : (n:ℝ)+1 ≤ 2*K := by exact_mod_cast (show n+1 ≤ 2*K by omega)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (1/4))
  apply (hitMass_bound (hw.pos hk).le n _).trans
  apply (mul_le_mul hl hw.2 (hw.pos hk).le (by positivity)).trans
  rw [Real.rpow_sub hp,Real.rpow_sub hp,Real.rpow_one,div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)] at h
  rw [Real.rpow_neg hp.le]
  field_simp
  linarith only [h]

theorem mark_power_lower {K A w p γ u : ℝ} (hK : 0 < K) (ha : 0 < A)
    (hw : K^(-γ) ≤ w*A) (hp : 0 < p) (hp' : p ≤ K^(-u)) (d : ℕ) :
    K^(u*((d:ℝ)+1/2)-γ*((d:ℝ)+1)) ≤
      Real.sqrt p * ((w/(p*A))^(d+1)) * A^(2*(d+1)) := by
  have he : K^(u*((d:ℝ)+1/2)) ≤ p^(-((d:ℝ)+1/2)) := by
    apply le_trans _ (Real.rpow_le_rpow_of_nonpos hp hp' (by linarith [(Nat.cast_nonneg (α:=ℝ) d)]))
    rw [←Real.rpow_mul hK.le,neg_mul_neg]
  have hf : K^(-(γ*((d:ℝ)+1))) ≤ (w*A)^(d+1) := by
    rw [←neg_mul,←Nat.cast_succ,Real.rpow_mul_natCast hK.le]
    exact pow_le_pow_left₀ (by positivity) hw _
  rw [sub_eq_add_neg,Real.rpow_add hK]
  apply (mul_le_mul he hf (by positivity) (by positivity)).trans_eq
  rw [show -((d:ℝ)+1/2) = 1/2-↑(d+1) by push_cast; ring,Real.rpow_sub hp,Real.rpow_natCast,
    ←Real.sqrt_eq_rpow,Nat.mul_comm 2,pow_mul,mul_pow,div_pow,mul_pow]
  field_simp

end KacChapterSeven
