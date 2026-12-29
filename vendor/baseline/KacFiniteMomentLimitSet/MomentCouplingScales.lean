import KacFiniteMomentLimitSet.PowerScaleErrors

set_option autoImplicit false

/-! A block length for the uniform quantile-coupling route: its length
dominates the squared truncation bound and remains smaller than the
effective coefficient scale. -/

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def momentCouplingLength (m : ℕ) (p : ℝ) : ℕ :=
  ⌈(m : ℝ) ^ (1 - tailExponent p / 2)⌉₊

theorem momentCouplingLength_pos {m : ℕ} (hm : 0 < m) (p : ℝ) : 0 < momentCouplingLength m p :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)

theorem momentCouplingLength_lower (m : ℕ) (p : ℝ) :
    (m : ℝ) ^ (1 - tailExponent p / 2) ≤ (momentCouplingLength m p : ℝ) := Nat.le_ceil _

theorem momentCouplingLength_upper {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p) (hp₁ : p < 3) :
    (momentCouplingLength m p : ℝ) ≤ 2 * (m : ℝ) ^ (1 - tailExponent p / 2) := by
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have he : 0 ≤ 1 - tailExponent p / 2 := by linarith [tailExponent_lt_one_fifth hp hp₁]
  have hOne : 1 ≤ (m : ℝ) ^ (1 - tailExponent p / 2) := Real.one_le_rpow hm₁ he
  have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg m) (1 - tailExponent p / 2))
  change (momentCouplingLength m p : ℝ) < _ at hCeil
  linarith

theorem eventually_momentCouplingLength_admissible {p : ℝ} (hp : 2 < p) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      4 * (m : ℝ) ^ (2 / (p + 2)) ≤ Real.sqrt (momentCouplingLength m p : ℝ) := by
  have hγ := tailExponent_pos hp
  have hGrowth := (tendsto_rpow_atTop (show 0 < tailExponent p / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrowth.eventually (eventually_ge_atTop (16 : ℝ))] with m hm hFac
  change (16 : ℝ) ≤ (m : ℝ) ^ (tailExponent p / 2) at hFac
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hExponent : 2 / (p + 2) + 2 / (p + 2) = 1 - tailExponent p := by
    linarith only [(tailExponent_identities hp).2.1]
  have hFactor : 16 * (m : ℝ) ^ (1 - tailExponent p) ≤ (m : ℝ) ^ (1 - tailExponent p / 2) := by
    have h := mul_le_mul_of_nonneg_right hFac (Real.rpow_nonneg hm₀.le (1 - tailExponent p))
    refine h.trans_eq ?_
    rw [← Real.rpow_add hm₀]
    congr 1
    ring
  have hSquare : (4 * (m : ℝ) ^ (2 / (p + 2))) ^ 2 ≤ (momentCouplingLength m p : ℝ) := by
    calc
      _ = 16 * ((m : ℝ) ^ (2 / (p + 2)) * (m : ℝ) ^ (2 / (p + 2))) := by ring
      _ = 16 * (m : ℝ) ^ (1 - tailExponent p) := by rw [← Real.rpow_add hm₀, hExponent]
      _ ≤ (m : ℝ) ^ (1 - tailExponent p / 2) := hFactor
      _ ≤ _ := momentCouplingLength_lower m p
  exact ⟨hm, (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hSquare⟩

theorem momentCouplingLength_relative_bound {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p) (hp₁ : p < 3) :
    (momentCouplingLength m p : ℝ) / (m : ℝ) ≤ 2 * (m : ℝ) ^ (-tailExponent p / 2) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ ≤ (2 * (m : ℝ) ^ (1 - tailExponent p / 2)) / (m : ℝ) :=
      div_le_div_of_nonneg_right (momentCouplingLength_upper hm hp hp₁) hm₀.le
    _ = 2 * ((m : ℝ) ^ (1 - tailExponent p / 2) / (m : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_sub hm₀]; congr 2; ring

theorem momentCouplingLength_negative_power_bound {m : ℕ} (hm : 0 < m) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (momentCouplingLength m p : ℝ) ^ (-s) ≤ (m : ℝ) ^ (-s * (1 - tailExponent p / 2)) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm₀ (1 - tailExponent p / 2))
    (momentCouplingLength_lower m p) (neg_nonpos.mpr hs)
  refine h.trans_eq ?_
  rw [← Real.rpow_mul hm₀.le]
  congr 1
  ring

end KacFiniteMomentLimitSet
