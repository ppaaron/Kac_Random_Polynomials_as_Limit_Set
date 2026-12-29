import KacSecondMomentLimitSet.UnitAnnulusRows
import KacFiniteMomentLimitSet.GaussianCoreTailScales

set_option autoImplicit false

open Filter Finset KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussianCoreRight_exp_twice {T : ℝ} (hT : 0 < T) :
    Real.exp (2 * gaussianCoreRight T) = Real.exp T / T ^ 2 := by
  have hE : Real.exp (2 * Real.log T) = T ^ 2 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hT] using Real.exp_nat_mul (Real.log T) 2
  rw [show 2 * gaussianCoreRight T = T - 2 * Real.log T by unfold gaussianCoreRight; ring,
    Real.exp_sub, hE]

set_option maxHeartbeats 3000000 in
theorem core_unit_annulus_rows_admissible {ρ t₀ : ℝ} (hρ : 0 < ρ) (ht₀ : 0 < t₀) :
    ∀ᶠ T : ℝ in atTop, 2 ≤ 3 * Real.log T ∧
      ∀ (N n : ℕ) (a : ℝ) (σ : Bool), Real.exp T ≤ (n : ℝ) → 3 * Real.log T ≤ a →
        a + (N : ℝ) ≤ gaussianCoreRight T →
        ∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)),
          2 / (2 : ℝ) ^ s.2 ≤ t₀ ∧ T ^ 3 ≤ (2 : ℝ) ^ s.2 ∧
            ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 2) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 5),
    eventually_ge_atTop (2 / t₀), eventually_ge_atTop (524288 * (ρ / 16 + 1))]
    with T hT hTexp hTsmall hTlarge
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hLog : 5 ≤ Real.log T := by
    have hh := Real.log_le_log (Real.exp_pos (5 : ℝ)) hTexp
    rwa [Real.log_exp] at hh
  have hStart : 2 ≤ 3 * Real.log T := by linarith only [hLog]
  refine ⟨hStart, ?_⟩
  intro N n a σ hn ha hRight s hs
  have haTwo : 2 ≤ a := hStart.trans ha
  obtain ⟨i, _hi, hLower, hUpper⟩ := unitAnnulusRows_geometry haTwo σ (univ : Finset (Fin N)) hs
  let u := a + (i.val : ℝ)
  have huLow : 3 * Real.log T ≤ u := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have huHigh : u ≤ gaussianCoreRight T := by
    have hh : (i.val : ℝ) ≤ N := Nat.cast_le.mpr i.isLt.le
    exact (add_le_add le_rfl hh).trans hRight
  have hPower : T ^ 3 ≤ (2 : ℝ) ^ s.2 := by
    calc
      _ = Real.exp (3 * Real.log T) := by
        simpa only [Nat.cast_ofNat, Real.exp_log hTpos] using (Real.exp_nat_mul (Real.log T) 3).symm
      _ ≤ Real.exp (2 * u - 5) := Real.exp_le_exp.mpr (by linarith only [huLow, hLog])
      _ ≤ _ := hLower
  have hTcube : T ≤ T ^ 3 := by nlinarith only [hT, sq_nonneg (T - 1)]
  have hSmall : 2 / (2 : ℝ) ^ s.2 ≤ t₀ := by
    have hTwo : 2 ≤ t₀ * T := by
      have hh := (div_le_iff₀ ht₀).mp hTsmall
      linarith only [hh]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ s.2)).mpr
    have hh := mul_le_mul_of_nonneg_left (hTcube.trans hPower) ht₀.le
    linarith only [hTwo, hh]
  have hMax : (2 : ℝ) ^ s.2 ≤ 32768 * (Real.exp T / T ^ 2) := by
    apply hUpper.trans
    rw [← gaussianCoreRight_exp_twice hTpos]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [huHigh])) (by norm_num)
  let L := ρ / 16 + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hCeil : (⌈(ρ / 2) * T / 8⌉₊ : ℝ) ≤ L * T := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ (ρ / 2) * T / 8 by positivity)
    change (⌈(ρ / 2) * T / 8⌉₊ : ℝ) ≤ (ρ / 16 + 1) * T
    linarith only [hh, hT]
  have hFactor : 524288 * L / T ≤ 1 := (div_le_one hTpos).mpr hTlarge
  have hProduct : 16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 2) * T / 8⌉₊ : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 16 * (32768 * (Real.exp T / T ^ 2)) * (L * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMax (by norm_num)) hCeil (by positivity) (by positivity)
      _ = (524288 * L / T) * Real.exp T := by field_simp [hTpos.ne'] <;> ring
      _ ≤ Real.exp T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hFactor (Real.exp_pos _).le
      _ ≤ _ := hn
  exact ⟨hSmall, hPower, (Nat.ceil_le.mpr hProduct).trans (Nat.le_succ n)⟩

end KacSecondMomentLimitSet
