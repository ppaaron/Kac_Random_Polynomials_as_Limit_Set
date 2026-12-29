import KacFiniteMomentLimitSet.SignedDyadicWindowSelection
import KacLimitSet2611.KacOriginJetGeometry

set_option autoImplicit false

open Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem kacOriginJetSupport_subset_fixed_dyadic_window {t h : ℝ} (ht : 0 < t)
    (hh : 0 ≤ h) (u : ℕ) (hLo : 1 ≤ t * (2 : ℝ) ^ u) (hHi : t * (2 : ℝ) ^ u ≤ 2) :
    kacOriginJetSupport t (1 / 32) (1 / 4) h ⊆
      Finset.Ico ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ u * h⌉₊ ⌈16 * (2 : ℝ) ^ u * h⌉₊ := by
  have hlower : (1 / 64 : ℝ) * (2 : ℝ) ^ u * h ≤ (1 / 32 : ℝ) * h / t := by
    apply (le_div_iff₀ ht).mpr
    have h := mul_le_mul_of_nonneg_right hHi hh
    nlinarith only [h]
  have hupper : (1 / 4 : ℝ) * h / t ≤ 16 * (2 : ℝ) ^ u * h := by
    apply (div_le_iff₀ ht).mpr
    have h := mul_le_mul_of_nonneg_right hLo hh
    nlinarith only [h, hh]
  intro i hi
  obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_Ico.mpr ⟨(Nat.ceil_mono hlower).trans hil, hiu.trans_le (Nat.ceil_mono hupper)⟩

theorem fixed_dyadic_window_lower_positive {h : ℝ} (hh : 0 < h) (u : ℕ) :
    1 ≤ ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ u * h⌉₊ := by
  have hpos : 0 < (1 / 64 : ℝ) * (2 : ℝ) ^ u * h := by positivity
  have hceil : 0 < ⌈(1 / 64 : ℝ) * (2 : ℝ) ^ u * h⌉₊ := Nat.ceil_pos.mpr hpos
  omega

theorem fixed_dyadic_window_upper_positive {h : ℝ} (hh : 0 < h) (u : ℕ) :
    1 ≤ ⌈16 * (2 : ℝ) ^ u * h⌉₊ := by
  have hpos : 0 < 16 * (2 : ℝ) ^ u * h := by positivity
  have hceil : 0 < ⌈16 * (2 : ℝ) ^ u * h⌉₊ := Nat.ceil_pos.mpr hpos
  omega

end KacFiniteMomentLimitSet
