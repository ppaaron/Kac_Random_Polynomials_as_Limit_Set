import KacChapterSeven.RestoredFlip

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gridSize (u v : ℝ) (K : ℕ) := ⌊500*(v-u)*Real.log K⌋₊

def gridP (u : ℝ) (K i : ℕ) := (K:ℝ)^(-u)/gridStretch^i

def gridY (u : ℝ) (K i : ℕ) := markPoint (gridP u K i)

theorem grid_step (u : ℝ) (K i : ℕ) : gridP u K (i+1) = gridP u K i/gridStretch := by
  rw [gridP,gridP,pow_succ]
  rw [div_eq_mul_inv, mul_inv, ←mul_assoc, ←div_eq_mul_inv, ←div_eq_mul_inv]

theorem grid_bounds {u v : ℝ} {K i : ℕ} (huv : u ≤ v) (hk : 0 < K) (hi : i ≤ gridSize u v K) :
    (K:ℝ)^(-v) ≤ gridP u K i ∧ gridP u K i ≤ (K:ℝ)^(-u) := by
  have hs := zero_lt_one.trans stretch_gt
  have hK : (0:ℝ) < K := by positivity
  refine ⟨?_,div_le_self (by positivity) (one_le_pow₀ stretch_gt.le)⟩
  have hv : 0 ≤ 500*(v-u)*Real.log K := by
    have := Real.log_natCast_nonneg K
    have : 0 ≤ v-u := sub_nonneg.mpr huv
    positivity
  have h₁ : (i:ℝ) ≤ 500*(v-u)*Real.log K :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le hv)
  have h₂ : gridStretch^i ≤ (K:ℝ)^(v-u) := by
    rw [Real.rpow_def_of_pos hK,←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_pow,Real.log_exp]
    linarith only [mul_le_mul_of_nonneg_left stretch_log (Nat.cast_nonneg (α:=ℝ) i),h₁]
  rw [gridP,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K:ℝ)^(-v))).trans_eq
  rw [←Real.rpow_add hK,show -v+(v-u) = -u by ring]

theorem grid_range {u : ℝ} (hu : 0 < u) {K : ℕ} (hk : 1 < K) (i : ℕ) :
    0 < gridP u K i ∧ gridP u K i < 1 ∧
    0 < gridY u K i ∧ gridY u K i < 1 ∧ gridY u K i < gridY u K (i+1) := by
  have hs := zero_lt_one.trans stretch_gt
  have hK : (1:ℝ) < K := by exact_mod_cast hk
  have hp : 0 < gridP u K i := by unfold gridP; positivity
  have hl : gridP u K i < 1 := (div_le_self (by positivity : 0 ≤ (K:ℝ)^(-u))
    (one_le_pow₀ (n:=i) stretch_gt.le)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hK (neg_neg_of_pos hu))
  obtain ⟨h₀,h₁,_⟩ := markPoint_bounds hp hl
  refine ⟨hp,hl,h₀,h₁.trans_lt (sub_lt_self _ hp),?_⟩
  unfold gridY markPoint
  rw [grid_step]
  exact pow_lt_pow_left₀ (sub_lt_sub_left (div_lt_self hp stretch_gt) _) (sub_nonneg.mpr hl.le)
    (by decide)

theorem grid_above {q u : ℝ} (hq : 0 < q) (hu : q < u) :
    ∀ᶠ K in atTop, Real.tanh (shortEnd q K) ≤ gridY u K 0 := by
  let r := (q+u)/2
  have hr : q < r := by unfold r; linarith
  have hr' : r < u := by unfold r; linarith
  filter_upwards [(shortLength_limit hq).eventually (ge_mem_nhds hr),
    nat_power_large (sub_pos.mpr hr') 4000,eventually_gt_atTop 1,
    (shortLength_growth hq).eventually (eventually_ge_atTop 0)] with K h hl hk ha
  have hK : (0:ℝ) < K := by positivity
  have h₁ : shortLength q K ≤ r*Real.log K :=
    (div_le_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp h
  have he : 4000*gridP u K 0 ≤ Real.exp (-2*shortEnd q K) := by
    rw [gridP,pow_zero,div_one]
    apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (K:ℝ)^(-u))).trans
    rw [←Real.rpow_add hK,Real.rpow_def_of_pos hK]
    exact Real.exp_le_exp.mpr (by unfold shortEnd; linarith only [h₁])
  have ht : 0 ≤ shortEnd q K := div_nonneg ha (by norm_num)
  have h₂ := abs_tanh_le_one_sub_exp (abs_of_nonneg ht).le
  obtain ⟨h₃,h₄,_⟩ := grid_range (hq.trans hu) hk 0
  exact (le_abs_self _).trans (h₂.trans ((sub_le_sub_left he _).trans (markPoint_bounds h₃ h₄).2.2))

end KacChapterSeven
