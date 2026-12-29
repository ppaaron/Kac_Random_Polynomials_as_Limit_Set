import KacFiniteMomentLimitSet.MomentCouplingScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem sparseBlockScale_uniform_eventually {κ : ℝ} (hκ : 0 < κ)
    {P : ℕ → Prop} (hP : ∀ᶠ m : ℕ in atTop, P m) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) → P (sparseBlockScale T q) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hP
  have hα : 0 < (1 + κ) / 2 := by linarith only [hκ]
  have hGrowth := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (Real.log ((M + 1 : ℕ) : ℝ)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrowth] with T hT hLarge
  intro q hq hqSmall
  have hLog := sparseBlockScale_log_power_lower (zero_lt_one.trans_le hT) hq hqSmall
  rw [show 1 - (1 - κ) / 2 = (1 + κ) / 2 by ring] at hLog
  have hCast : ((M + 1 : ℕ) : ℝ) ≤ (sparseBlockScale T q : ℝ) :=
    (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr (sparseBlockScale_pos T q))).mp (hLarge.trans hLog)
  apply hM
  have hNat : M + 1 ≤ sparseBlockScale T q := by exact_mod_cast hCast
  omega

theorem sparseBlockScale_uniform_coupling_admissible {p κ : ℝ} (hp : 2 < p)
    (hκ : 0 < κ) (B₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ T ^ ((1 - κ) / 2) →
      B₀ ≤ (sparseBlockScale T q : ℝ) ^ (2 / (p + 2)) ∧
      4 * (sparseBlockScale T q : ℝ) ^ (2 / (p + 2)) ≤
        Real.sqrt (momentCouplingLength (sparseBlockScale T q) p : ℝ) := by
  have hα : 0 < 2 / (p + 2) := div_pos (by norm_num) (by linarith only [hp])
  have hGrowth := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B₀)
  apply sparseBlockScale_uniform_eventually hκ (P := fun m =>
    B₀ ≤ (m : ℝ) ^ (2 / (p + 2)) ∧
    4 * (m : ℝ) ^ (2 / (p + 2)) ≤ Real.sqrt (momentCouplingLength m p : ℝ))
  filter_upwards [hGrowth, eventually_momentCouplingLength_admissible hp] with m hLarge hAdmissible
  exact ⟨hLarge, hAdmissible.2⟩

end KacFiniteMomentLimitSet
