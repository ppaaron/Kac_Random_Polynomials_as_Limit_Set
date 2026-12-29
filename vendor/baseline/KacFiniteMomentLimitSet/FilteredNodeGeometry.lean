import KacFiniteMomentLimitSet.RootHoleFreeGroups
import KacLimitSet2611.KacOriginJetGeometry

set_option autoImplicit false

open Finset KacLimitSet2611

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem filtered_node_groups_in_log_support
    {t h a a₁ b : ℝ} (ht : 0 < t) (htSmall : t ≤ 1 / 8) (hh : 1 ≤ h)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hb : 0 < b)
    (E J : Finset ℕ) (d : ℕ)
    (hGeom : a₁ * h + (d : ℝ) + 4 * (E.card : ℝ) + 3 < b * h)
    (hHoles : 2 * J.card + 8 ≤ ⌊t⁻¹⌋₊) :
    let q := ⌈a₁ * h⌉₊
    let ℓ := ⌊t⁻¹⌋₊
    let F := kacOriginJetSupport t a b h
    1 / 2 ≤ t * (ℓ : ℝ) ∧ t * (ℓ : ℝ) ≤ 1 ∧
      ∃ m : ℕ, 0 < m ∧ 1 / 8 ≤ t * (m : ℝ) ∧
        ∃ v : Fin (2 * m) × Fin d → ℕ, Function.Injective v ∧
          (∀ p, v p ∈ F \ J) ∧
          (∀ p, ∀ j ∈ E, (ℓ : ℝ) ≤ |(v p : ℝ) - (j : ℝ)|) ∧
          (∀ r i j, (t * (ℓ : ℝ)) * |(i.val : ℝ) - (j.val : ℝ)| ≤
            |t * (v (r, i) : ℝ) - t * (v (r, j) : ℝ)|) ∧
          (∀ p, (q : ℝ) ≤ t * (v p : ℝ) ∧
            t * (v p : ℝ) ≤ (q : ℝ) + ((d : ℝ) + 4 * (E.card : ℝ) + 2) ∧ t * (v p : ℝ) ≤ b * h) ∧
          ∀ i : Fin d, ((q + i.val : ℕ) : ℝ) ≤ b * h := by
  dsimp only
  let q := ⌈a₁ * h⌉₊
  let ℓ := ⌊t⁻¹⌋₊
  let base := ⌈(q : ℝ) / t⌉₊
  have hScales := kacOriginJet_lattice_scales ht htSmall
  have hStepLo : 1 / 2 ≤ t * (ℓ : ℝ) := hScales.2.1.1
  have hStepHi : t * (ℓ : ℝ) ≤ 1 := hScales.2.1.2
  have hqLower : a₁ * h ≤ (q : ℝ) := Nat.le_ceil _
  have hqUpper : (q : ℝ) < a₁ * h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hBaseLower : (q : ℝ) ≤ t * (base : ℝ) := by
    have h := (div_le_iff₀ ht).mp (Nat.le_ceil ((q : ℝ) / t))
    simpa only [mul_comm] using h
  have hBaseUpper : t * (base : ℝ) ≤ (q : ℝ) + t := by
    have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg q) ht.le)).le ht.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ ht.ne'] at h
    exact h
  obtain ⟨m, hm, _, _, hCount, v, hv, hBounds, hSep, hDist, hFree⟩ :=
    exists_root_and_hole_free_node_groups E J d base ℓ hHoles
  have hMCount : (ℓ : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hCount
  have hM : 1 / 8 ≤ t * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hMCount ht.le
    nlinarith only [hStepLo, h]
  have hNode (p : Fin (2 * m) × Fin d) :
      (q : ℝ) ≤ t * (v p : ℝ) ∧
      t * (v p : ℝ) ≤ (q : ℝ) + ((d : ℝ) + 4 * (E.card : ℝ) + 2) ∧ t * (v p : ℝ) < b * h := by
    have hLow : (base : ℝ) ≤ (v p : ℝ) := Nat.cast_le.mpr (hBounds p).1
    have hHigh : (v p : ℝ) < (base : ℝ) + (ℓ : ℝ) * ((d : ℝ) + 4 * (E.card : ℝ)) := by
      exact_mod_cast (hBounds p).2
    have hLowMul := mul_le_mul_of_nonneg_left hLow ht.le
    have hHighMul := mul_lt_mul_of_pos_left hHigh ht
    have hN : 0 ≤ (d : ℝ) + 4 * (E.card : ℝ) := by positivity
    have hSpan := mul_le_mul_of_nonneg_right hStepHi hN
    constructor
    · exact hBaseLower.trans hLowMul
    · constructor <;> nlinarith only [hHighMul, hBaseUpper, hSpan, hqUpper, hGeom, htSmall]
  refine ⟨hStepLo, hStepHi, m, hm, hM, v, hv, ?_, hDist, (fun r i j => hSep t ht.le r i j),
    (fun p => ⟨(hNode p).1, (hNode p).2.1, (hNode p).2.2.le⟩), ?_⟩
  · intro p
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_kacOriginJetSupport ht _).mpr ⟨?_, (hNode p).2.2⟩, hFree p⟩
    have hA := mul_le_mul_of_nonneg_right ha (zero_lt_one.trans_le hh).le
    exact (hA.trans hqLower).trans (hNode p).1
  · intro i
    have hi : (i.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr i.isLt.le
    push_cast
    nlinarith only [hqUpper, hGeom, hi, Nat.cast_nonneg (α := ℝ) E.card]

end KacFiniteMomentLimitSet
