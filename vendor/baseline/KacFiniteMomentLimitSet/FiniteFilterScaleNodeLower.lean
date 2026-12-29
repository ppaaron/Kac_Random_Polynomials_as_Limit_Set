import KacFiniteMomentLimitSet.RootSeparatedNodeGroups
import KacFiniteMomentLimitSet.FilteredLogJetScaleLower
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds
import KacLimitSet2611.KacOriginJetGeometry

set_option autoImplicit false

open Finset Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem finite_filter_log_scale_peak_lower
    {t h a b : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8)
    (hh : 0 < h) (hb : 0 < b) {q : ℕ} (hq : 0 < q)
    (E : Finset ℕ) (hqLo : a * h ≤ (q : ℝ))
    (hqHi : (q : ℝ) + 4 * (E.card : ℝ) + 3 < b * h) :
    let ℓ := ⌊t⁻¹⌋₊
    let R := b * h / t
    let H := 4 * (E.card : ℝ) + 3
    Real.sqrt (ℓ : ℝ) *
      ((filterAmplitudeScale E R * ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R)) ^ E.card) *
        kacLogDerivativePeak q * Real.exp (-(H ^ 2 / (q : ℝ)))) ≤
      t ^ q * filteredLogDerivativeScale (finiteExponentFilter E) (kacOriginJetSupport t a b h) t q := by
  dsimp only
  let ℓ := ⌊t⁻¹⌋₊
  let base := ⌈(q : ℝ) / t⌉₊
  let R := b * h / t
  let H := 4 * (E.card : ℝ) + 3
  have hScales := kacOriginJet_lattice_scales ht htSmall
  have hStepLo : 1 / 2 ≤ t * (ℓ : ℝ) := hScales.2.1.1
  have hStepHi : t * (ℓ : ℝ) ≤ 1 := hScales.2.1.2
  have hℓ : 0 < ℓ := by
    have hPos : 0 < t * (ℓ : ℝ) := lt_of_lt_of_le (by norm_num) hStepLo
    exact Nat.cast_pos.mp (pos_of_mul_pos_right hPos ht.le)
  obtain ⟨v, hv, hBounds, _, hDist⟩ := exists_root_separated_lattice_node_groups E 1 base ℓ hℓ
  let u (r : Fin ℓ) := v (r, (0 : Fin 1))
  have hu : Function.Injective u := fun i j hij => congrArg (fun p : Fin ℓ × Fin 1 => p.1) (hv hij)
  have hBaseLo : (q : ℝ) ≤ t * (base : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ ht).mp (Nat.le_ceil ((q : ℝ) / t))
  have hBaseHi : t * (base : ℝ) < (q : ℝ) + t := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg q) ht.le)) ht
    rw [mul_add, mul_one, mul_div_cancel₀ _ ht.ne'] at h
    exact h
  have hNode (r : Fin ℓ) : (q : ℝ) ≤ t * (u r : ℝ) ∧ t * (u r : ℝ) ≤ (q : ℝ) + H := by
    have hLo : (base : ℝ) ≤ (u r : ℝ) := Nat.cast_le.mpr (hBounds (r, 0)).1
    have hHi : (u r : ℝ) < (base : ℝ) + (ℓ : ℝ) * (1 + 4 * (E.card : ℝ)) := by
      exact_mod_cast (hBounds (r, 0)).2
    have hLoMul := mul_le_mul_of_nonneg_left hLo ht.le
    have hHiMul := mul_lt_mul_of_pos_left hHi ht
    have hSpan := mul_le_mul_of_nonneg_right hStepHi (show 0 ≤ 1 + 4 * (E.card : ℝ) by positivity)
    dsimp only [H]
    constructor <;> nlinarith only [hLoMul, hHiMul, hBaseLo, hBaseHi, hSpan, htSmall]
  have hMem (r : Fin ℓ) : u r ∈ kacOriginJetSupport t a b h := by
    apply (mem_kacOriginJetSupport ht _).mpr
    exact ⟨hqLo.trans (hNode r).1, ((hNode r).2).trans_lt (by simpa only [H, add_assoc] using hqHi)⟩
  have hR : 0 < R := div_pos (mul_pos hb hh) ht
  have hCol (r : Fin ℓ) : filterAmplitudeScale E R *
      ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R)) ^ E.card ≤ |(finiteExponentFilter E).eval (u r : ℝ)| := by
    apply finiteExponentFilter_abs_ge_scale E hR.le (Nat.cast_pos.mpr hℓ)
    · apply (le_div_iff₀ ht).mpr
      have h := ((mem_kacOriginJetSupport ht _).mp (hMem r)).2.le
      simpa only [mul_comm] using h
    · exact hDist (r, 0)
  have hCP : 0 < filterAmplitudeScale E R * ((ℓ : ℝ) / ((ℓ : ℝ) + 2 * R)) ^ E.card := by
    have hA := filterAmplitudeScale_pos E hR
    have hℓReal : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    positivity
  exact filtered_log_scale_lower_from_nodes hq ht (show 0 ≤ H by dsimp only [H]; positivity) hCP
    (finiteExponentFilter E) (kacOriginJetSupport t a b h) u hu hMem hNode hCol

end KacFiniteMomentLimitSet
