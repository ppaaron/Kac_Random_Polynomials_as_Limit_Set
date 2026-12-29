import KacChapterSeven.TrialBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def powerCount (q : ℝ) (K : ℕ) := ⌊(K:ℝ)^q⌋₊

theorem powerCount_growth {q : ℝ} (hq : 0 < q) : Tendsto (powerCount q) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)

theorem powerCount_le (q : ℝ) (K : ℕ) : (powerCount q K:ℝ) ≤ (K:ℝ)^q :=
  Nat.floor_le (by positivity)

theorem powerCount_lo {q : ℝ} (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, (K:ℝ)^q/2 ≤ powerCount q K := by
  filter_upwards [(powerCount_growth hq).eventually (eventually_ge_atTop 1)] with K hK
  have h : (1:ℝ) ≤ powerCount q K := by exact_mod_cast hK
  have hh : (K:ℝ)^q < (powerCount q K:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h,hh]

theorem powerCount_fit {q r : ℝ} (h : q+r < 1) :
    ∀ᶠ K in atTop, 2*powerCount q K*powerCount r K ≤ K := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with K hK hn
  have hv : 2 ≤ (K:ℝ)^(1-(q+r)) := hK
  have hh : (2:ℝ)*powerCount q K*powerCount r K ≤ K := by
    rw [mul_assoc]
    apply (mul_le_mul hv (mul_le_mul (powerCount_le q K) (powerCount_le r K)
      (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add (by positivity),←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
  exact_mod_cast hh

theorem powerCount_miss_limit {q r : ℝ} (hq : 0 < q) (hr : r ≤ q) :
    Tendsto (fun K : ℕ => (powerCount r K:ℝ) * (powerCount q K:ℝ)^(-2:ℝ)) atTop (𝓝 0) := by
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (powerCount_growth hq)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (tendsto_inv_atTop_zero.comp hg)
    (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [eventually_ge_atTop 1,(powerCount_growth hq).eventually (eventually_gt_atTop 0)]
    with K hk hm
  have hh : powerCount r K ≤ powerCount q K :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1:ℝ) ≤ K) hr)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh) (by positivity)).trans_eq
  change (powerCount q K:ℝ) * _ = (powerCount q K:ℝ)⁻¹
  rw [Real.rpow_neg (by positivity),Real.rpow_two]
  field_simp

end KacChapterSeven
